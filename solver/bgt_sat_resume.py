"""Reanuda una busqueda de bgt_sat.py: resuelve solo los cubos indicados, partiendo cada uno en sub-cubos.

Uso (ejemplo para los cubos 20 y 76 del caso t=6, n=3):
    python3 bgt_sat_resume.py 6 3 --only 20,76 --split 3

Los cubos se numeran exactamente igual que en bgt_sat.py (mismo --depth, por defecto 6).
Cada cubo se divide fijando --split aristas mas, de modo que los 8 nucleos trabajan a la vez.
El cubo original es imposible si y solo si todos sus sub-cubos lo son.
Resultado en resultados_bgt_T_N_resto.txt.
"""
import argparse, os, time
from multiprocessing import Pool
import bgt_sat as B


def cubes_with_used(t, E, x, depth):
    out = []
    def rec(k, used, assum):
        if k == depth:
            out.append((assum, used)); return
        for c in range(min(used + 1, t)):
            rec(k + 1, max(used, c + 1), assum + [x(E[k], c)])
    rec(0, 0, [])
    return out


def split(t, E, x, start, k, used, assum):
    out = []
    def rec(j, used, assum):
        if j == start + k:
            out.append(assum); return
        for c in range(min(used + 1, t)):
            rec(j + 1, max(used, c + 1), assum + [x(E[j], c)])
    rec(start, used, assum)
    return out


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('t', type=int); ap.add_argument('n', type=int)
    ap.add_argument('--only', required=True, help='lista de cubos, p. ej. 20,76')
    ap.add_argument('--split', type=int, default=3)
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 4)
    ap.add_argument('--depth', type=int, default=6)
    a = ap.parse_args()
    B.init(a.t, a.n)
    E, x = B.G['E'], B.G['x']
    allc = cubes_with_used(a.t, E, x, a.depth)
    tasks = []
    for i in [int(s) for s in a.only.split(',')]:
        assum, used = allc[i]
        for j, sub in enumerate(split(a.t, E, x, a.depth, a.split, used, assum)):
            tasks.append((f'{i}.{j}', sub))
    out = f'resultados_bgt_{a.t}_{a.n}_resto.txt'
    print(f't={a.t} n={a.n}: cubos {a.only} -> {len(tasks)} sub-cubos, {a.jobs} procesos', flush=True)
    t0 = time.time(); done = 0
    with Pool(a.jobs, initializer=B.init, initargs=(a.t, a.n)) as pool, open(out, 'a') as f:
        f.write(f'=== t={a.t} n={a.n} cubos={a.only} split={a.split} sub-cubos={len(tasks)} inicio {time.ctime()}\n'); f.flush()
        for name, r, dt, col in pool.imap_unordered(B.work, tasks):
            done += 1
            msg = f'subcubo {name}: {"CONTRAEJEMPLO" if r else "imposible"} ({dt:.0f}s)  [{done}/{len(tasks)}, {(time.time()-t0)/60:.1f} min]'
            print(msg, flush=True); f.write(msg + '\n'); f.flush()
            if r:
                f.write('COLORACION ' + repr(col) + '\n'); f.flush()
                print('\n!!! CONTRAEJEMPLO ENCONTRADO: guardado en ' + out, flush=True)
                pool.terminate(); break
        else:
            f.write(f'FIN: los cubos {a.only} son imposibles (todos sus sub-cubos). {(time.time()-t0)/60:.1f} min\n')
            print(f'\nFIN: los cubos {a.only} son imposibles.', flush=True)
