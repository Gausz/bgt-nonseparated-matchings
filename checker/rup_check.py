#!/usr/bin/env python3
"""Independent DRUP proof checker (forward RUP check).

Usage: python3 rup_check.py formula.cnf proof.drup

Checks that every lemma in the proof follows by reverse unit propagation from
the clauses still present (original clauses and earlier lemmas), and that the
empty clause, or a conflict at top level, is derived. Deletion lines are applied except for clauses satisfied by the
top-level assignment (possible reasons of top-level literals), which are kept.
Deleting clauses can never make an invalid proof pass, so this is sound.
Prints VERIFIED or FAILED.
"""
import sys


def read_cnf(path):
    clauses = []
    cur = []
    with open(path) as fh:
        for line in fh:
            if line.startswith(('c', 'p')) or not line.strip():
                continue
            for tok in line.split():
                v = int(tok)
                if v == 0:
                    clauses.append(cur)
                    cur = []
                else:
                    cur.append(v)
    return clauses


class DB:
    def __init__(self):
        self.cls = []          # clause id -> list of literals (watched at 0 and 1)
        self.alive = []
        self.watch = {}        # literal -> list of clause ids watching it
        self.units = []        # ids of unit clauses
        self.index = {}        # sorted tuple -> list of alive ids (for deletion)

    def add(self, lits):
        lits = list(dict.fromkeys(lits))
        cid = len(self.cls)
        self.cls.append(lits)
        self.alive.append(True)
        self.index.setdefault(tuple(sorted(lits)), []).append(cid)
        if len(lits) == 1:
            self.units.append(cid)
        elif len(lits) >= 2:
            self.watch.setdefault(lits[0], []).append(cid)
            self.watch.setdefault(lits[1], []).append(cid)
        return cid

    def delete(self, lits):
        key = tuple(sorted(dict.fromkeys(lits)))
        ids = self.index.get(key)
        if not ids or len(key) == 1:
            return
        cid = ids.pop()
        self.alive[cid] = False

    def has_empty(self):
        return () in self.index and bool(self.index[()])

    def propagate_conflict(self, assumptions):
        """Assign the given literals true; return True if unit propagation conflicts."""
        val = {}
        trail = []

        def enqueue(l):
            v = val.get(abs(l))
            want = l > 0
            if v is None:
                val[abs(l)] = want
                trail.append(l)
                return True
            return v == want

        for l in assumptions:
            if not enqueue(l):
                return True
        for cid in self.units:
            if self.alive[cid] and not enqueue(self.cls[cid][0]):
                return True
        head = 0
        while head < len(trail):
            l = trail[head]
            head += 1
            fl = -l                       # literal that just became false
            wl = self.watch.get(fl)
            if not wl:
                continue
            i = 0
            while i < len(wl):
                cid = wl[i]
                if not self.alive[cid]:
                    wl[i] = wl[-1]; wl.pop()
                    continue
                c = self.cls[cid]
                if c[0] == fl:
                    c[0], c[1] = c[1], c[0]
                other = c[0]
                vo = val.get(abs(other))
                if vo is not None and vo == (other > 0):
                    i += 1
                    continue
                moved = False
                for k in range(2, len(c)):
                    lk = c[k]
                    vk = val.get(abs(lk))
                    if vk is None or vk == (lk > 0):
                        c[1], c[k] = c[k], c[1]
                        self.watch.setdefault(c[1], []).append(cid)
                        wl[i] = wl[-1]; wl.pop()
                        moved = True
                        break
                if moved:
                    continue
                if vo is None:
                    enqueue(other)
                    i += 1
                else:
                    return True
        self.last_val = val
        return False

    def refresh_top(self):
        """Recompute the top-level assignment; return True on conflict."""
        if self.propagate_conflict([]):
            return True
        self.top = self.last_val
        return False

    def satisfied_at_top(self, lits):
        top = self.top
        return any(top.get(abs(l)) == (l > 0) for l in lits)

    def unit_at_top(self, lits):
        top = self.top
        free = 0
        for l in lits:
            v = top.get(abs(l))
            if v is None:
                free += 1
            elif v == (l > 0):
                return False
        return free <= 1


def main(cnf_path, proof_path):
    db = DB()
    for c in read_cnf(cnf_path):
        db.add(c)
    if db.refresh_top():
        print('VERIFIED: formula refuted by unit propagation alone')
        return 0
    lemmas = 0
    with open(proof_path) as fh:
        for lineno, line in enumerate(fh, 1):
            toks = line.split()
            if not toks:
                continue
            if toks[0] == 'd':
                lits = [int(t) for t in toks[1:] if t != '0']
                # A solver may delete a clause that is the reason for a
                # top-level literal (drat-trim ignores such deletions too).
                # We keep every clause satisfied at top level; deleting the
                # others is sound, since deletion only removes information.
                if not db.satisfied_at_top(lits):
                    db.delete(lits)
                continue
            lits = [int(t) for t in toks if t != '0']
            if not db.propagate_conflict([-l for l in lits]):
                print(f'FAILED: lemma on line {lineno} is not RUP')
                return 1
            db.add(lits)
            lemmas += 1
            if not lits:
                print(f'VERIFIED: empty clause derived after {lemmas} lemmas')
                return 0
            if db.unit_at_top(lits) and db.refresh_top():
                print(f'VERIFIED: top-level conflict after {lemmas} lemmas')
                return 0
    if db.propagate_conflict([]):
        print(f'VERIFIED: formula refuted by unit propagation after {lemmas} lemmas')
        return 0
    print('FAILED: proof ends without deriving the empty clause')
    return 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1], sys.argv[2]))
