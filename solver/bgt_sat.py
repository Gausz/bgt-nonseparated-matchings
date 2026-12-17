"""Busqueda SAT para la conjetura 4.1(ii) de Barat-Gyarfas-Toth (emparejamientos monocromaticos no separados).

Uso:
    python3 bgt_sat.py T N [--jobs 8] [--depth 6]
Ejemplo:  python3 bgt_sat.py 5 3

Reformulacion: una t-coloracion del grafo completo ordenado K_m, m=(t-1)(n-1)+2n, es contraejemplo
si y solo si para cada corte p y cada color c, las aristas de color c que cruzan el corte admiten
un recubrimiento por vertices de tamano <= n-1 (teorema de Konig).
El problema se parte en 'cubos' (colores fijados de las primeras aristas) que se resuelven en paralelo.
Resultado en resultados_bgt_T_N.txt. Si aparece un contraejemplo se guarda la coloracion completa.
"""
import argparse, itertools as it, os, sys, time
from multiprocessing import Pool
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

def build(t, n):
    m = (t-1)*(n-1) + 2*n
    pool = IDPool(); cnf = CNF()
    # edge order: longest edges first (they cross the most cuts)
    E = sorted(it.combinations(range(m), 2), key=lambda e: (-(e[1]-e[0]), e[0]))
    x = lambda e, c: pool.id(('x', e, c))
    for e in E:
        cnf.append([x(e, c) for c in range(t)])
        for c1, c2 in it.combinations(range(t), 2): cnf.append([-x(e, c1), -x(e, c2)])
    # colour-permutation symmetry breaking (value precedence along E)
    for k, e in enumerate(E):
        for c in range(1, t):
            cnf.append([-x(e, c)] + [x(E[j], c-1) for j in range(k)])
    for p in range(1, m):
        if min(p, m-p) < n: continue
        for c in range(t):
            y = lambda v: pool.id(('y', p, c, v))
            for u in range(p):
                for v in range(p, m):
                    cnf.append([-x((u, v), c), y(u), y(v)])
            cnf.extend(CardEnc.atmost([y(v) for v in range(m)], bound=n-1, vpool=pool, encoding=EncType.seqcounter).clauses)
    return cnf, E, x, m

def cubes(t, E, x, depth):
    out = []
    def rec(k, used, assum):
        if k == depth:
            out.append(assum); return
        for c in range(min(used+1, t)):
            rec(k+1, max(used, c+1), assum + [x(E[k], c)])
    rec(0, 0, [])
    return out

G = {}
def init(t, n):
    G['cnf'], G['E'], G['x'], G['m'] = build(t, n)
    G['t'] = t

def work(args):
    i, assum = args
    S = Cadical153(bootstrap_with=G['cnf'].clauses)
    t0 = time.time(); r = S.solve(assumptions=assum)
    col = None
    if r:
        model = set(v for v in S.get_model() if v > 0)
        col = {e: c for e in G['E'] for c in range(G['t']) if G['x'](e, c) in model}
    return i, r, time.time()-t0, col

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('t', type=int); ap.add_argument('n', type=int)
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 4)
    ap.add_argument('--depth', type=int, default=6)
    a = ap.parse_args(); T = a.t
    init(a.t, a.n)
    cs = cubes(a.t, G['E'], G['x'], a.depth)
    out = f'resultados_bgt_{a.t}_{a.n}.txt'
    print(f't={a.t} n={a.n} m={G["m"]}: {len(cs)} cubos, {a.jobs} procesos', flush=True)
    t0 = time.time(); done = 0
    with Pool(a.jobs, initializer=init, initargs=(a.t, a.n)) as pool, open(out, 'a') as f:
        f.write(f'=== t={a.t} n={a.n} m={G["m"]} cubos={len(cs)} inicio {time.ctime()}\n'); f.flush()
        for i, r, dt, col in pool.imap_unordered(work, list(enumerate(cs))):
            done += 1
            msg = f'cubo {i}: {"CONTRAEJEMPLO" if r else "imposible"} ({dt:.0f}s)  [{done}/{len(cs)}, {(time.time()-t0)/60:.1f} min]'
            print(msg, flush=True); f.write(msg + '\n'); f.flush()
            if r:
                f.write('COLORACION ' + repr(col) + '\n'); f.flush()
                print('\n!!! CONTRAEJEMPLO ENCONTRADO: guardado en ' + out, flush=True)
                pool.terminate(); break
        else:
            f.write(f'FIN: la conjetura se cumple para t={a.t}, n={a.n} (todos los cubos imposibles). {(time.time()-t0)/60:.1f} min\n')
            print(f'\nFIN: se cumple para t={a.t}, n={a.n}.', flush=True)
