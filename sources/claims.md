# Claims Specification: Oh-Schmitt-Wang Queens Placement on `(4k+3)`-Boards

Target `QueensPlacement4kPlus3`; frozen compared specification in `Challenge.lean` (16 compared theorems, zero Mathlib imports, pure kernel Lean 4).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Definitions and Conventions

- For every integer `k >= 0`, let `n = 4k + 3`, `m = 2k + 1`, and `N = 4k + 2`. The centred `n x n` board is `B_k = [-(2k+1), 2k+1]^2` (`OnBoard k p`, with coordinate list `boardRange k = [-(2k+1), ..., 2k+1]` and intercept list `interceptRange k = [-(4k+2), ..., 4k+2]`).
- The four line directions (`Dir`) of the queens graph are columns `x = c` (`col`, key `p.1`), rows `y = c` (`row`, key `p.2`), diagonals `x - y = c` (`diag`, slope `+1`, key `p.1 - p.2`), and antidiagonals `x + y = c` (`anti`, slope `-1`, key `p.1 + p.2`).
- For a placement `Q` of squares (`List (Int x Int)`), `lineCount Q d c` counts the elements of `Q` on the line of direction `d` with intercept `c`.
- A placement `Q` is *good* on `B_k` (`IsGood k Q`) if `Q` has no duplicate squares, every square of `Q` lies on `B_k`, no line in any of the four directions holds three or more queens (`lineCount Q d c <= 2`), and every empty square `p` of `B_k` (`p not in Q`) lies on a line holding exactly two queens of `Q` (a *defined* line).
- A queen `q in Q` is *lonely* (`IsLonely Q q`) if `q` is alone on all four of its lines (`lineCount Q d (d.key q) = 1` for every direction `d`).
- For each direction `d`, `definedLines k Q d` counts the intercepts `c in [-(4k+2), 4k+2]` with `lineCount Q d c = 2`, `singleLines k Q d` counts those with `lineCount Q d c = 1`, and `definedSum k Q d` is the sum of the intercepts of the defined lines of direction `d` (denoted `A`, `B`, `G`, `D` for columns, rows, diagonals, and antidiagonals respectively).
- The undefined columns `U_c = freeCols k Q` and undefined rows `U_r = freeRows k Q` are the coordinates of `boardRange k` whose column or row does not hold two queens of `Q`; their Cartesian product `U = U_c x U_r` (`gridPoints Uc Ur`) is the uncovered grid. For a bounding box `[a, b] x [a', b']`, `boxBoundary a b a' b' p` holds when `p.1 in {a, b}` or `p.2 in {a', b'}`.
- `slopeCoeff bV bH bP bM i j` is the integer coefficient `[x^i y^j]` in the homogeneous polynomial `x^bV * y^bH * (x - y)^bP * (x + y)^bM` (defined via binomial coefficients `binom` and iterated linear-form multiplication `mulForm`/`powForm` on `oneTable`). For distinct directions `d2 != d0`, `slot d2 d0 d` assigns `2` to `d2`, `0` to `d0`, and `1` to the other two directions.

## Compared Claims (16 Theorems)

1. **C01 (`slopeCoeff_closed_forms`, supporting — Lemma A closed-form coefficients):** For every integer `k >= 0`, the coefficient of `x^(4k+2) y^(4k+2)` in `x^bV y^bH (x - y)^bP (x + y)^bM` for each of the twelve arrangements of `2k + (2, 1, 1, 0)` equals:
   - `-((-1)^k C(2k, k))` at `(2k+2, 2k+1, 2k+1, 2k)`;
   - `(-1)^k C(2k, k)` at `(2k+2, 2k+1, 2k, 2k+1)`, `(2k+1, 2k+2, 2k+1, 2k)`, and `(2k+1, 2k+2, 2k, 2k+1)`;
   - `(-1)^(k+1) C(2k+1, k)` at `(2k+2, 2k, 2k+1, 2k+1)`, `(2k+1, 2k, 2k+2, 2k+1)`, and `(2k+1, 2k, 2k+1, 2k+2)`;
   - `(-1)^k C(2k+1, k+1)` at `(2k, 2k+2, 2k+1, 2k+1)` and `(2k, 2k+1, 2k+1, 2k+2)`, and `-((-1)^k C(2k+1, k+1))` at `(2k, 2k+1, 2k+2, 2k+1)`;
   - `-2 (-1)^k C(2k, k)` at `(2k+1, 2k+1, 2k+2, 2k)` and `2 (-1)^k C(2k, k)` at `(2k+1, 2k+1, 2k, 2k+2)`.

2. **C02 (`slopeCoeff_arrangement_ne_zero`, supporting — Lemma A non-vanishing):** For every integer `k >= 0` and every pair of distinct directions `d2 != d0`, the coefficient of `x^(4k+2) y^(4k+2)` in the top form with direction counts `2k + slot d2 d0 d` is non-zero.

3. **C03 (`slopeCoeff_balanced`, supporting — balanced degeneracy):** For every integer `k >= 0`, the coefficient of `x^(4k+2) y^(4k+2)` in the balanced top form `x^(2k+1) y^(2k+1) (x - y)^(2k+1) (x + y)^(2k+1)` equals `0`.

4. **C04 (`diag_top_mid`, supporting — Theorem D middle coefficient):** For every integer `k >= 0`, the coefficient of `x^(2k+1) y^(2k+1)` in `(x - y)^(2k+1) (x + y)^(2k+1) = (x^2 - y^2)^(2k+1)` equals `0`.

5. **C05 (`diag_top_odd`, supporting — odd-extension coefficient):** For every integer `k >= 0` and integers `i, j >= 0` with `i + j = k`, the coefficient of `x^(2k + 2 + 2i) y^(2j)` in `(x - y)^(2k+1) (x + y)^(2k+1)` is non-zero.

6. **C06 (`alon_no_cover`, main — Alon Combinatorial Nullstellensatz step):** For every integer `k >= 0`, every pair of distinct directions `d2 != d0`, and every finite family `ls` of lines whose count in each direction `d` is at most `2k + slot d2 d0 d`, there exists a square `p` on the `(4k+3) x (4k+3)` board not lying on any line of `ls`.

7. **C07 (`punctured_grid_no_cover`, main — Theorem D, punctured-grid Nullstellensatz):** For every integer `k >= 0`, every `(2k+2) x (2k+2)` integer grid `Uc x Ur` (`Uc, Ur` duplicate-free of length `2k+2`), every list `G` of `2k+1` diagonal intercepts and list `D` of `2k+1` antidiagonal intercepts, and every point `(x0, y0) in Uc x Ur`: if every point `(x, y) in Uc x Ur` with `(x, y) != (x0, y0)` satisfies `x - y in G` or `x + y in D`, then `x0 - y0 in G` or `x0 + y0 in D` as well.

8. **C08 (`odd_extension_no_cover`, supporting — odd-extension companion):** For every integer `k >= 0` and integer `i >= 0`, any duplicate-free lists `S1, S2` of lengths `|S1| = 2k + 3 + 2i` and `|S2| + 2i = 2k + 1`, and any lists `G, D` of length `2k + 1`, there exists `(x, y) in S1 x S2` with `x - y not in G` and `x + y not in D`.

9. **C09 (`cover_unica`, main — Lemma B first-order grid cover relations):** For every integer `k >= 0`, every `(2k+2) x (2k+2)` integer grid `Uc x Ur` (`Uc, Ur` duplicate-free of length `2k+2`), and any lists `G, D` of length `2k+1` such that every `(x, y) in Uc x Ur` satisfies `x - y in G` or `x + y in D`, we have `(k + 1) * (Sum G + Sum D) = (2k + 1) * Sum Uc` and `(k + 1) * (Sum D - Sum G) = (2k + 1) * Sum Ur`.

10. **C10 (`diagonal_cover_box`, main — Companion (iii) square bounding box and exact boundary matching):** For every integer `k >= 0` and any diagonal cover of a `(2k+2) x (2k+2)` grid `Uc x Ur` by `2k+1` diagonals `G` and `2k+1` antidiagonals `D`, with bounding box `[a, b] x [a', b']` (`a, b in Uc`, `a', b' in Ur`, `a <= x <= b` for all `x in Uc`, `a' <= y <= b'` for all `y in Ur`): the box is square (`b - a = b' - a'`), the corner lines `a - a' in G` and `a + b' in D` belong to the cover, each line of `G` and each line of `D` contains exactly two grid points on the box boundary, and every grid point on the box boundary lies on exactly one line of the cover (counted with multiplicity).

11. **C11 (`diagonal_cover_centre_sums`, main — Companion (iii) centre sums):** Under the same hypotheses as `diagonal_cover_box`, `Sum Uc = (k + 1) * (a + b)`, `Sum Ur = (k + 1) * (a' + b')`, the `2k` interior columns `(Uc.erase a).erase b` satisfy `Sum_{x} (x - a) = k * (b - a)`, and the `2k` interior rows `(Ur.erase a').erase b'` satisfy `Sum_{y} (y - a') = k * (b' - a')`.

12. **C12 (`good_placement_dichotomy`, main — Main Theorem parts (i) and (ii)):** For every integer `k >= 0` and every good placement `Q` on the `(4k+3) x (4k+3)` board, either `|Q| >= 4k + 4`, or else (i) no queen of `Q` is lonely and (ii) in each of the four directions exactly `2k + 1` lines hold two queens of `Q`.

13. **C13 (`good_placement_classification`, main — Size classification into Oh-Schmitt-Wang balanced sub-case):** For every integer `k >= 0` and every good placement `Q` on the `(4k+3) x (4k+3)` board, either `|Q| >= 4k + 4`, or `|Q| = 4k + 2` with every line holding `0` or `2` queens, or `|Q| = 4k + 3` with exactly one line holding a single queen in each of the four directions.

14. **C14 (`uncovered_grid`, main — Companion (iii) uncovered grid `U`):** For every integer `k >= 0` and every good placement `Q` on the `(4k+3) x (4k+3)` board, either `|Q| >= 4k + 4`, or the undefined columns `freeCols k Q` and undefined rows `freeRows k Q` each have length `2k + 2`, there are `2k + 1` defined diagonals and `2k + 1` defined antidiagonals, the uncovered grid `U = freeCols k Q x freeRows k Q` holds at most one queen of `Q`, and every point of `U` lies on a defined diagonal or a defined antidiagonal.

15. **C15 (`nica_relations`, main — Lemma B Nica intercept-sum relations):** For every integer `k >= 0` and every good placement `Q` on the `(4k+3) x (4k+3)` board, either `|Q| >= 4k + 4`, or the defined-line intercept sums `A, B, G, D` satisfy `(2k + 1) A = -(k + 1)(G + D)` and `(2k + 1) B = (k + 1)(G - D)`.

16. **C16 (`size_4k2_centred`, main — Companion (iii) centred box when `|Q| = 4k + 2`):** For every integer `k >= 0` and every good placement `Q` on the `(4k+3) x (4k+3)` board, either `|Q| != 4k + 2`, or all four defined-line intercept sums vanish (`definedSum k Q d = 0` for all `d`), both main diagonals `x - y = 0` and `x + y = 0` hold two queens, `Sum (freeCols k Q) = 0`, `Sum (freeRows k Q) = 0`, and the bounding box `[a, b] x [a', b']` of the uncovered grid is centred and square (`a + b = 0`, `a' + b' = 0`, `a = a'`).

## Scope Boundary (Not Claimed Proved)

- Gardner's conjecture `m_3(4k+3) >= 4k + 4` (Oh, Schmitt, and Wang, Eur. J. Combin. 2025, Section 4.2) remains open for general `k`; the theorems above reduce it for every `k >= 0` to eliminating the single balanced sub-case (`q' = 0`, `2k + 1` defined lines per direction, `|Q| in {4k+2, 4k+3}`).
- Supporting small-board DRAT SAT logs (`n = 7, 11` in `evidence/sources/`) are computational sanity checks outside the all-`k` theorem statement.
