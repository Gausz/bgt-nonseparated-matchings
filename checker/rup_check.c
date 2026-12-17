/* rup_check.c — independent DRUP proof checker (forward RUP check).
 *
 * Usage: rup_check formula.cnf proof.drup
 *
 * Same method as rup_check.py, in C for speed:
 *  - every lemma must follow by unit propagation from the clauses present;
 *  - the proof must end in the empty clause or a top-level conflict;
 *  - deletions are applied except for clauses satisfied at top level
 *    (possible reasons of top-level literals); deleting clauses can never
 *    make an invalid proof pass, so this is sound.
 * Prints VERIFIED or FAILED. Exit code 0 only on VERIFIED.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef struct { int64_t start; int len; int alive; int next; } Clause;

static int nvars = 0;
static int *arena = NULL; static int64_t arena_n = 0, arena_cap = 0;
static Clause *cls = NULL; static int ncls = 0, cls_cap = 0;
static int **watch = NULL; static int *wn = NULL, *wcap = NULL;
static signed char *val = NULL;            /* 0 unassigned, 1 true, -1 false (per variable) */
static int *trail = NULL; static int trail_n = 0, top_n = 0;
#define HBITS 22
#define HSIZE (1u << HBITS)
static int *htab;

static void die(const char *m) { fprintf(stderr, "%s\n", m); exit(2); }

static void grow_vars(int v) {
    if (v <= nvars) return;
    int old = nvars, nv = v * 2 + 16;
    val = realloc(val, (size_t)(nv + 1));
    trail = realloc(trail, sizeof(int) * (size_t)(nv + 1));
    watch = realloc(watch, sizeof(int *) * (size_t)(2 * nv + 2));
    wn = realloc(wn, sizeof(int) * (size_t)(2 * nv + 2));
    wcap = realloc(wcap, sizeof(int) * (size_t)(2 * nv + 2));
    if (!val || !trail || !watch || !wn || !wcap) die("out of memory");
    for (int i = old + 1; i <= nv; i++) val[i] = 0;
    for (int i = 2 * old + 2; i < 2 * nv + 2; i++) { watch[i] = NULL; wn[i] = 0; wcap[i] = 0; }
    nvars = nv;
}
static inline int lidx(int l) { return l > 0 ? 2 * l : -2 * l + 1; }
static inline int lval(int l) { int v = val[l > 0 ? l : -l]; return l > 0 ? v : -v; }
static void addwatch(int l, int cid) {
    int i = lidx(l);
    if (wn[i] == wcap[i]) { wcap[i] = wcap[i] ? wcap[i] * 2 : 4; watch[i] = realloc(watch[i], sizeof(int) * (size_t)wcap[i]); if (!watch[i]) die("out of memory"); }
    watch[i][wn[i]++] = cid;
}
static int cmpint(const void *a, const void *b) { int x = *(const int *)a, y = *(const int *)b; return (x > y) - (x < y); }
static uint32_t hlits(const int *l, int n) {
    uint64_t s = 0, x = 0, p = 1;
    for (int i = 0; i < n; i++) { uint64_t h = (uint64_t)(int64_t)l[i] * 0x9E3779B97F4A7C15ULL; s += h; x ^= h; p *= (h | 1); }
    return (uint32_t)((s ^ (x >> 7) ^ (p >> 13)) & (HSIZE - 1));
}
static inline void assign(int l) { val[l > 0 ? l : -l] = l > 0 ? 1 : -1; trail[trail_n++] = l; }

/* propagate from trail position `from`; return 1 on conflict */
static int propagate(int from) {
    int head = from;
    while (head < trail_n) {
        int fl = -trail[head++];
        int wi = lidx(fl);
        int *wl = watch[wi];
        int i = 0;
        while (i < wn[wi]) {
            int cid = wl[i];
            Clause *c = &cls[cid];
            if (!c->alive) { wl[i] = wl[--wn[wi]]; continue; }
            int *lits = arena + c->start;
            if (lits[0] == fl) { lits[0] = lits[1]; lits[1] = fl; }
            int other = lits[0];
            if (lval(other) == 1) { i++; continue; }
            int moved = 0;
            for (int k = 2; k < c->len; k++) {
                if (lval(lits[k]) != -1) {
                    lits[1] = lits[k]; lits[k] = fl;
                    addwatch(lits[1], cid);
                    wl = watch[wi];              /* addwatch never touches list wi, but be safe */
                    wl[i] = wl[--wn[wi]];
                    moved = 1; break;
                }
            }
            if (moved) continue;
            if (lval(other) == 0) { assign(other); i++; }
            else return 1;
        }
    }
    return 0;
}
static void undo_to(int n) { while (trail_n > n) { int l = trail[--trail_n]; val[l > 0 ? l : -l] = 0; } }

/* add a clause; returns 1 if the formula becomes refuted at top level */
static int add_clause(int *lits, int n) {
    /* remove duplicate literals */
    qsort(lits, (size_t)n, sizeof(int), cmpint);
    int m = 0; for (int i = 0; i < n; i++) if (m == 0 || lits[i] != lits[m - 1]) lits[m++] = lits[i];
    n = m;
    for (int i = 0; i < n; i++) grow_vars(abs(lits[i]));
    if (ncls == cls_cap) { cls_cap = cls_cap ? cls_cap * 2 : 1 << 16; cls = realloc(cls, sizeof(Clause) * (size_t)cls_cap); if (!cls) die("out of memory"); }
    if (arena_n + n > arena_cap) { arena_cap = (arena_cap + n) * 2 + 1024; arena = realloc(arena, sizeof(int) * (size_t)arena_cap); if (!arena) die("out of memory"); }
    int cid = ncls++;
    Clause *c = &cls[cid];
    c->start = arena_n; c->len = n; c->alive = 1;
    uint32_t h = hlits(lits, n); c->next = htab[h]; htab[h] = cid;
    int *dst = arena + arena_n; memcpy(dst, lits, sizeof(int) * (size_t)n); arena_n += n;
    if (n == 0) return 1;
    /* move non-false literals (at top level) to the front */
    int nf = 0, sat = 0;
    for (int i = 0; i < n; i++) { int v = lval(dst[i]); if (v == 1) sat = 1; if (v != -1) { int t = dst[nf]; dst[nf] = dst[i]; dst[i] = t; nf++; } }
    if (n >= 2) { addwatch(dst[0], cid); addwatch(dst[1], cid); }
    if (sat) return 0;
    if (nf == 0) return 1;                       /* all literals false at top level */
    if (nf == 1) {                               /* unit at top level: extend the top assignment */
        int from = trail_n; assign(dst[0]);
        if (propagate(from)) return 1;
        top_n = trail_n;
    }
    return 0;
}
static int satisfied_at_top(const int *l, int n) { for (int i = 0; i < n; i++) if (lval(l[i]) == 1) return 1; return 0; }
static int same_set(const int *a, int na, int *b_sorted, int nb) {
    if (na != nb) return 0;
    int tmp[4096]; int *t = na <= 4096 ? tmp : malloc(sizeof(int) * (size_t)na);
    memcpy(t, a, sizeof(int) * (size_t)na); qsort(t, (size_t)na, sizeof(int), cmpint);
    int eq = memcmp(t, b_sorted, sizeof(int) * (size_t)na) == 0;
    if (t != tmp) free(t);
    return eq;
}
static void delete_clause(int *lits, int n) {
    qsort(lits, (size_t)n, sizeof(int), cmpint);
    int m = 0; for (int i = 0; i < n; i++) if (m == 0 || lits[i] != lits[m - 1]) lits[m++] = lits[i];
    n = m;
    if (n <= 1 || satisfied_at_top(lits, n)) return;
    uint32_t h = hlits(lits, n);
    for (int cid = htab[h]; cid >= 0; cid = cls[cid].next) {
        Clause *c = &cls[cid];
        if (c->alive && same_set(arena + c->start, c->len, lits, n)) { c->alive = 0; return; }
    }
}

/* fast integer reader */
static FILE *fin; static char buf[1 << 16]; static size_t bpos = 0, blen = 0;
static int gc(void) { if (bpos == blen) { blen = fread(buf, 1, sizeof buf, fin); bpos = 0; if (blen == 0) return EOF; } return buf[bpos++]; }
/* reads next token: returns 0 at EOF, 1 for an integer (in *out), 2 for 'd', 3 for comment/header line skipped */
static int next_tok(int *out) {
    int ch;
    do { ch = gc(); } while (ch == ' ' || ch == '\n' || ch == '\r' || ch == '\t');
    if (ch == EOF) return 0;
    if (ch == 'c' || ch == 'p') { while (ch != '\n' && ch != EOF) ch = gc(); return 3; }
    if (ch == 'd') return 2;
    int neg = 0; if (ch == '-') { neg = 1; ch = gc(); }
    int v = 0; while (ch >= '0' && ch <= '9') { v = v * 10 + (ch - '0'); ch = gc(); }
    *out = neg ? -v : v; return 1;
}

int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: %s formula.cnf proof.drup\n", argv[0]); return 2; }
    htab = malloc(sizeof(int) * HSIZE); if (!htab) die("out of memory");
    for (uint32_t i = 0; i < HSIZE; i++) htab[i] = -1;
    grow_vars(1024);
    int cap = 1 << 16; int *lits = malloc(sizeof(int) * (size_t)cap); int n = 0, t, x;

    fin = fopen(argv[1], "rb"); if (!fin) die("cannot open formula");
    int refuted = 0;
    while ((t = next_tok(&x)) != 0) {
        if (t != 1) continue;
        if (x == 0) { if (!refuted && add_clause(lits, n)) refuted = 1; n = 0; }
        else { if (n == cap) { cap *= 2; lits = realloc(lits, sizeof(int) * (size_t)cap); } lits[n++] = x; }
    }
    fclose(fin); bpos = blen = 0;
    if (!refuted && propagate(0)) refuted = 1;
    top_n = trail_n;
    if (refuted) { printf("VERIFIED: formula refuted by unit propagation alone\n"); return 0; }

    fin = fopen(argv[2], "rb"); if (!fin) die("cannot open proof");
    long long lemmas = 0, lineno = 0; int isdel = 0; n = 0;
    while ((t = next_tok(&x)) != 0) {
        if (t == 3) continue;
        if (t == 2) { isdel = 1; continue; }
        if (x != 0) { if (n == cap) { cap *= 2; lits = realloc(lits, sizeof(int) * (size_t)cap); } lits[n++] = x; continue; }
        lineno++;
        if (isdel) { delete_clause(lits, n); isdel = 0; n = 0; continue; }
        /* RUP check: assign negation of the lemma on top of the top-level trail */
        for (int i = 0; i < n; i++) grow_vars(abs(lits[i]));
        int base = trail_n, conflict = 0;
        for (int i = 0; i < n && !conflict; i++) {
            int v = lval(-lits[i]);
            if (v == -1) conflict = 1;               /* lemma literal already true */
            else if (v == 0) assign(-lits[i]);
        }
        if (!conflict) conflict = propagate(base);
        undo_to(base);
        if (!conflict) { printf("FAILED: lemma %lld (proof clause %lld) is not RUP\n", lemmas + 1, lineno); return 1; }
        lemmas++;
        if (n == 0) { printf("VERIFIED: empty clause derived after %lld lemmas\n", lemmas); return 0; }
        if (add_clause(lits, n)) { printf("VERIFIED: top-level conflict after %lld lemmas\n", lemmas); return 0; }
        n = 0;
    }
    printf("FAILED: proof ends without deriving the empty clause (%lld lemmas)\n", lemmas);
    return 1;
}
