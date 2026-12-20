# Non-separated monochromatic matchings in ordered complete graphs

Computational verification of Conjecture 4.1(ii) of Barát, Gyárfás and Tóth
(*Monochromatic spanning trees and matchings in ordered complete graphs*,
J. Graph Theory 105 (2024), [arXiv:2210.10135](https://arxiv.org/abs/2210.10135))
for small numbers of colours t and matching sizes n.

Author: Juan Oliver. Computations assisted by Claude (Anthropic).

## The statement

Order the vertices of K_m as 1, …, m and colour its edges with t colours, where
m = (t−1)(n−1) + 2n. Two disjoint edges ab and cd (a < b, c < d, a < c) are
*separated* if b < c. The conjecture says that some colour contains n pairwise
non-separated disjoint edges.

Pairwise non-separated disjoint edges are exactly disjoint edges that all cross one
common cut (Helly's theorem in dimension 1). By König's theorem, a colouring has no
such matching if and only if, for every cut p and every colour c, the colour-c edges
crossing p can be covered by at most n−1 vertices. `solver/bgt_sat.py` encodes this
as a SAT instance.

## Results

| t | n | m | Result | How |
| --- | --- | --- | --- | --- |
| 3 | 3 | 10 | holds | SAT, checked DRUP certificate |
| 4 | 3 | 12 | holds | SAT, checked DRUP certificate |
| 3 | 4 | 14 | holds | SAT, checked DRUP certificate |
| 5 | 3 | 14 | holds | SAT with value-precedence symmetry breaking, checked DRUP certificate |
| 3 | 5 | 18 | holds | cube-and-conquer, 122 cubes all unsatisfiable (`logs/`) |
| 4 | 4 | 17 | holds | cube-and-conquer, 187 cubes all unsatisfiable (`logs/`), 685 min on 8 cores |
| 6 | 3 | 16 | holds | cube-and-conquer, 203 cubes all unsatisfiable; cubes 20 and 76 rerun as 154 sub-cubes after a reboot (`logs/`) |

The bound m cannot be lowered: the Cockayne–Lorimer colourings on m−1 vertices have
no monochromatic n-matching at all. `data/small_cases.csv` also lists an asymmetric
version (a different target n_i per colour, m = max n_i + 1 + Σ(n_i − 1)), which held
in all 10 cases tested.

## Files

- `solver/bgt_sat.py` — builds the encoding and runs cube-and-conquer in parallel
  (PySAT, CaDiCaL 1.5.3). Usage: `python bgt_sat.py T N [--jobs 8] [--depth 6]`.
  The comments and log messages are in Spanish ("cubo … imposible" = cube unsatisfiable).
- `checker/rup_check.py`, `checker/rup_check.c` — two independent DRUP proof checkers
  (same method, Python and C). Usage: `rup_check formula.cnf proof.drup`; prints
  `VERIFIED` or `FAILED`. Compile the C version with `gcc -O2 -o rup_check rup_check.c`.
- `certificates/` — the CNF formulas of the certified cases, the full (3,3) proof, and
  `SHA256SUMS.txt` for all formulas and proofs. The larger proofs (104 MB to 835 MB)
  are in `bgt.drup.zip` (xz-compressed proofs and the note in PDF), attached to the
  [v1.0 release](https://github.com/Gausz/bgt-nonseparated-matchings/releases/tag/v1.0).
- `logs/` — per-cube output of the cube-and-conquer runs.
- `data/small_cases.csv` — the small symmetric and asymmetric cases.

## Checking a certificate

```
gcc -O2 -o rup_check checker/rup_check.c
./rup_check certificates/t3_n3/bgt_t3_n3.cnf certificates/t3_n3/bgt_t3_n3.drup
```

The checkers are not formally verified. For the strongest guarantee, the same files
can be checked with a verified checker such as cake_lpr.
