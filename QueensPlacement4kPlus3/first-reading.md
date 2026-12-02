# Phase 1 blind first reading: `QueensPlacement4kPlus3`

Seat: `lean-auditor-blind` (anthropic, claude-opus-5-5). Written after reading only
`inputs/Challenge.lean` and `inputs/claims.md`. `inputs/backtranslation.json`,
`inputs/fidelity-packet.json`, `inputs/Sanity.lean`, `inputs/Verify.lean` and
`inputs/statement-hashes.json` were not opened before this file was hashed.

Every proof in `Challenge.lean` is `sorry`, as a Palomar challenge file should be. The file
has no `import` line (only `module`), so it is pure core Lean.

## Arithmetic and junk-value scan (whole file)

I stripped comments and listed every non-comment line containing `-`. Each binary subtraction
has `Int` operands:

| Site | Operands | Type |
|---|---|---|
| `Dir.key` `.diag` | `p.1 - p.2`, `p : Int × Int` | `Int` |
| `punctured_grid_no_cover` | `x - y` (`x ∈ Uc`, `y ∈ Ur`, both `List Int`), `x0 - y0` (`Int`) | `Int` |
| `odd_extension_no_cover` | `x - y`, `x ∈ S1`, `y ∈ S2 : List Int` | `Int` |
| `cover_unica` | `D.sum - G.sum`, `List Int` sums | `Int` |
| `diagonal_cover_box` | `b - a`, `b' - a'`, `a - a'` (`Int` binders); `p.1 - p.2` (`p : Square`) | `Int` |
| `diagonal_cover_centre_sums` | `x - a`, `y - a'`, `b - a`, `b' - a'` (`Int`) | `Int` |
| `uncovered_grid` | `x - y`, `x ∈ freeCols k Q : List Int` | `Int` |
| `nica_relations` | `definedSum … .diag - definedSum … .anti` (`Int`) | `Int` |

The other minus signs are unary negations of `Int` terms (`-(2 * (k : Int) + 1)`,
`-(4 * (k : Int) + 2)`, `-((-1) ^ k * …)`, `-2 * …`, `-(((k : Int) + 1) * …)`) or the `Int`
literal `(-1)` passed to `powForm`. There is no `Nat` subtraction anywhere. The one place
a natural difference would be natural (`|S2| = 2k + 1 - 2i` in the odd extension) is written
additively, `S2.length + 2 * i = 2 * k + 1`, so it cannot truncate.

Other junk-value checks:
- No division or modulus appears anywhere.
- `binom n r` returns `0` when `r > n`, but every use has `r ≤ n`: `binom (2k) k`,
  `binom (2k+1) k`, `binom (2k+1) (k+1)`.
- `slopeCoeff … i j` is `0` off the total degree, so a coefficient claim `= 0` taken off-degree
  would be trivially true. Every theorem evaluates on-degree:
  - C01–C03: `bV + bH + bP + bM = 8k + 4 = (4k+2) + (4k+2)`.
  - C04: `(2k+1) + (2k+1) = 4k + 2`, matching `i + j`.
  - C05: `2(k+1+i) + 2j = 4k + 2` because `i + j = k`.
- `List.sum []` is `0`. That gives correct values for empty `definedSum` filters and for the
  empty interior lists in C11 at `k = 0`.
- Every queen of a good placement is on the board, so each line holding 1 or 2 queens has its
  intercept in `interceptRange k = [-(4k+2), 4k+2]`. Restricting `definedLines`,
  `singleLines` and `definedSum` to that range therefore loses no line.

## Definitions (my reading against `claims.md`)

| Definition | My reading | Matches claims.md |
|---|---|---|
| `Square` | `Int × Int`, centred coordinates | yes |
| `Dir` | 4 constructors `col`, `row`, `diag`, `anti`; `DecidableEq` derived, which gives the `BEq` used in `l.1 == d` | yes |
| `Dir.key` | `col ↦ p.1`, `row ↦ p.2`, `diag ↦ p.1 - p.2`, `anti ↦ p.1 + p.2`. The line of direction `d` with intercept `c` is `{p : d.key p = c}` | yes |
| `OnBoard k p` | `-(2k+1) ≤ p.1 ≤ 2k+1 ∧ -(2k+1) ≤ p.2 ≤ 2k+1` (inclusive, `Int`) | yes (`B_k`) |
| `lineCount Q d c` | `Q.countP (d.key · == c)`, counted with list multiplicity (`IsGood` forces `Nodup`) | yes |
| `IsGood k Q` | `Nodup` ∧ every queen on the board ∧ `∀ d c, lineCount ≤ 2` (all `Int` intercepts) ∧ every board square not in `Q` has some `d` with `lineCount Q d (d.key p) = 2` | yes, all four clauses |
| `IsLonely Q q` | `q ∈ Q ∧ ∀ d, lineCount Q d (d.key q) = 1` | yes |
| `intRange lo n` | `[lo, …, lo + n - 1]` (structural recursion on `n`) | yes |
| `boardRange k` | `intRange (-(2k+1)) (4k+3)` = `[-(2k+1), 2k+1]` | yes |
| `interceptRange k` | `intRange (-(4k+2)) (8k+5)` = `[-(4k+2), 4k+2]` | yes |
| `definedLines k Q d` | number of `c ∈ interceptRange k` with `lineCount Q d c = 2` | yes |
| `singleLines k Q d` | number of `c ∈ interceptRange k` with `lineCount Q d c = 1` | yes |
| `definedSum k Q d` | sum of those `c` with `lineCount = 2` (`A`, `B`, `G`, `D`) | yes |
| `freeCols k Q` / `freeRows k Q` | `boardRange k` filtered by `lineCount ≠ 2` for `col` / `row` (duplicate-free, increasing) | yes (`U_c`, `U_r`) |
| `gridPoints Uc Ur` | `Uc.flatMap (x ↦ Ur.map (y ↦ (x, y)))`, the Cartesian product as a list (duplicate-free when `Uc`, `Ur` are) | yes |
| `boxBoundary a b a' b' p` | `p.1 == a ‖ p.1 == b ‖ p.2 == a' ‖ p.2 == b'` | yes |
| `binom` | Pascal's rule: `binom _ 0 = 1`, `binom 0 (r+1) = 0`, `binom (n+1) (r+1) = binom n r + binom n (r+1)` | yes |
| `mulForm α β f` | coefficients of `(αx + βy)·f`: `(i, j) ↦ α f(i-1, j) + β f(i, j-1)`, with out-of-range terms dropped by the four match arms | yes |
| `oneTable` | `1` at `(0, 0)`, else `0` | yes |
| `powForm α β e f` | `(αx + βy)^e · f` by iterating `mulForm` | yes |
| `slopeCoeff bV bH bP bM i j` | `[x^i y^j]` of `x^bV y^bH (x - y)^bP (x + y)^bM`, nested as `(1,0)^bV`, `(0,1)^bH`, `(1,-1)^bP`, `(1,1)^bM` | yes |
| `slot d2 d0 d` | `2` if `d = d2`, else `0` if `d = d0`, else `1` (`d2 ≠ d0` is assumed wherever it is used) | yes |

I ported `binom`, `mulForm`, `oneTable`, `powForm` and `slopeCoeff` to Python
(`scripts/check_coeffs.py`). The port agrees with sympy's expansion on all 1,792 on-degree
coefficients for `bV, bH, bP, bM ∈ {0..3}`, and `binom` agrees with sympy for `n < 12`.

## Theorems

**C01 `slopeCoeff_closed_forms` (auxiliary).** `∀ k : Nat`, a conjunction of 12 equations at
`(i, j) = (4k+2, 4k+2)`. I matched each conjunct to the claims list (the Lean order differs,
but the map is one-to-one):

| Arrangement `(bV, bH, bP, bM)` | Lean value | claims.md |
|---|---|---|
| `(2k+2, 2k+1, 2k+1, 2k)` | `-((-1)^k C(2k,k))` | `-E` |
| `(2k+2, 2k+1, 2k, 2k+1)` | `(-1)^k C(2k,k)` | `E` |
| `(2k+1, 2k+2, 2k+1, 2k)` | `(-1)^k C(2k,k)` | `E` |
| `(2k+1, 2k+2, 2k, 2k+1)` | `(-1)^k C(2k,k)` | `E` |
| `(2k+2, 2k, 2k+1, 2k+1)` | `(-1)^(k+1) C(2k+1,k)` | `F` |
| `(2k+1, 2k, 2k+2, 2k+1)` | `(-1)^(k+1) C(2k+1,k)` | `F` |
| `(2k+1, 2k, 2k+1, 2k+2)` | `(-1)^(k+1) C(2k+1,k)` | `F` |
| `(2k, 2k+2, 2k+1, 2k+1)` | `(-1)^k C(2k+1,k+1)` | `G` |
| `(2k, 2k+1, 2k+1, 2k+2)` | `(-1)^k C(2k+1,k+1)` | `G` |
| `(2k, 2k+1, 2k+2, 2k+1)` | `-((-1)^k C(2k+1,k+1))` | `-G` |
| `(2k+1, 2k+1, 2k+2, 2k)` | `-2 * ((-1)^k C(2k,k))` | `-2E` |
| `(2k+1, 2k+1, 2k, 2k+2)` | `2 * ((-1)^k C(2k,k))` | `2E` |

These are exactly the 12 distinct permutations of `2k + (2,1,1,0)`. `(-1)^k` is `Int` power
by a `Nat` exponent, and `binom` is cast to `Int`. Numeric check: all 12 values agree with
sympy for `k = 0..6`. Reading: **exact**.

**C02 `slopeCoeff_arrangement_ne_zero` (auxiliary).** `∀ k d2 d0, d2 ≠ d0 →
slopeCoeff (2k + slot col) (2k + slot row) (2k + slot diag) (2k + slot anti) (4k+2) (4k+2) ≠ 0`.
The arguments run in the order `x` (columns), `y` (rows), `x - y` (diagonals) and `x + y`
(antidiagonals), consistent with `slopeCoeff`'s definition. The hypothesis `d2 ≠ d0` is in
the claim. Checked numerically for all 12 ordered pairs, `k = 0..6`. Reading: **exact**.

**C03 `slopeCoeff_balanced` (auxiliary).** `slopeCoeff (2k+1)^4 (4k+2) (4k+2) = 0`,
on-degree. It is a genuine (parity) zero, not a junk zero: it equals `[x^(2k+1) y^(2k+1)]` of
`(x² - y²)^(2k+1)`. Reading: **exact**.

**C04 `diag_top_mid` (auxiliary).** `slopeCoeff 0 0 (2k+1) (2k+1) (2k+1) (2k+1) = 0`, on-degree,
`[x^(2k+1) y^(2k+1)]` of `(x - y)^(2k+1) (x + y)^(2k+1)`. Reading: **exact**.

**C05 `diag_top_odd` (auxiliary).** `∀ k i j : Nat, i + j = k →
slopeCoeff 0 0 (2k+1) (2k+1) (2(k+1+i)) (2j) ≠ 0`. `2(k+1+i) = 2k + 2 + 2i`. It matches the
claim's `i, j ≥ 0`, `i + j = k` and exponents `x^(2k+2+2i) y^(2j)`. Checked for `k = 0..6`
and every split. Reading: **exact**.

**C06 `alon_no_cover` (main).** `∀ k d2 d0, d2 ≠ d0 → ∀ ls : List (Dir × Int),
(∀ d, ls.countP (·.1 == d) ≤ 2k + slot d2 d0 d) → ∃ p, OnBoard k p ∧ ∀ l ∈ ls, l.1.key p ≠ l.2`.
- A line is a `(direction, intercept)` pair with an arbitrary `Int` intercept.
- The per-direction count is an upper bound ("at most"), counted with list multiplicity.
  Duplicates only use up the budget, so every finite set of lines within the bound is covered
  by its own duplicate-free list. There is no loss of generality.
- The conclusion names an on-board square avoiding every line.

Exhaustive check at `k = 0` (all 12 arrangements, intercepts in `interceptRange`) passed.
Reading: **exact**.

**C07 `punctured_grid_no_cover` (main).** Quantifies over `k`, lists `Uc, Ur, G, D` and
`x0, y0 : Int`. Hypotheses: `Uc.Nodup`, `Ur.Nodup`, lengths `2k+2`, `|G| = |D| = 2k+1`,
`x0 ∈ Uc`, `y0 ∈ Ur`, and every grid point `(x, y) ≠ (x0, y0)` (pair inequality) has
`x - y ∈ G ∨ x + y ∈ D`. Conclusion: `x0 - y0 ∈ G ∨ x0 + y0 ∈ D`.
- Every quantifier, the puncture and the membership hypotheses match the claim.
- `G` and `D` are lists of exactly `2k+1` arbitrary intercepts (repeats allowed), which is
  what the claim says. Repeats only weaken the cover, so the statement covers "at most
  `2k+1` lines".

Exhaustive check: `k = 0, 1`, grids in `[-3, 3]`, all multisets `G, D` of intercepts in
`[-6, 6]`. No configuration leaves exactly one grid point uncovered. Reading: **exact**.

**C08 `odd_extension_no_cover` (auxiliary).** `∀ k i, S1 S2 G D` with `S1.Nodup`, `S2.Nodup`,
`|S1| = 2k+3+2i`, `|S2| + 2i = 2k+1`, `|G| = |D| = 2k+1`. Conclusion:
`∃ x ∈ S1, ∃ y ∈ S2, x - y ∉ G ∧ x + y ∉ D`.
- The additive length equation is copied verbatim into the claim.
- It forces `i ≤ k` and `|S2| ≥ 1` (odd), so no degenerate empty-grid case makes the
  conclusion unsatisfiable or trivial.

Exhaustive check for `k = 0, 1`, every admissible `i`, coordinates in `[-3, 3]`, intercepts
in `[-6, 6]`: no cover. Reading: **exact**.

**C09 `cover_unica` (main).** Same grid hypotheses as C07, with a full cover. Conclusion
(`Int`): `(k+1)(ΣG + ΣD) = (2k+1) ΣUc ∧ (k+1)(ΣD - ΣG) = (2k+1) ΣUr`. The sums are list sums,
counted with multiplicity, as in the claim. Checked on every cover found (91 at `k = 0` and
70 at `k = 1` in the search range above; none of them repeats an intercept). Reading:
**exact**.

**C10 `diagonal_cover_box` (main).** C09's hypotheses plus a bounding box:
`a, b ∈ Uc`, `a', b' ∈ Ur`, `∀ x ∈ Uc, a ≤ x ≤ b`, `∀ y ∈ Ur, a' ≤ y ≤ b'`. These force
`a = min Uc`, `b = max Uc`, `a' = min Ur` and `b' = max Ur`. Conclusion:
1. `b - a = b' - a'`.
2. `a - a' ∈ G` and `a + b' ∈ D`. These are the corner lines through `(a, a')` and
   `(a, b')`, exactly as stated in the claim.
3. For each `g ∈ G`, the boundary grid points on `x - y = g` number exactly 2.
4. For each `e ∈ D`, the boundary grid points on `x + y = e` number exactly 2.
5. For each boundary grid point `p`, `G.count (p.1 - p.2) + D.count (p.1 + p.2) = 1`.

`gridPoints` is duplicate-free under the `Nodup` hypotheses, so the filter lengths in
items 3 and 4 count distinct points. Item 5 counts with multiplicity, which the claim says
explicitly ("counted with multiplicity"). Together, items 3–5 imply that no repeated
intercept is usable. Checked on every cover found. Reading: **exact**.

**C11 `diagonal_cover_centre_sums` (main).** C10's hypotheses. Conclusion:
`ΣUc = (k+1)(a+b)`, `ΣUr = (k+1)(a'+b')`, and
`Σ_{x ∈ (Uc.erase a).erase b} (x - a) = k(b - a)`, with the same identity for rows.
The `List.erase` footgun is ruled out by the hypotheses:
- `Uc` is duplicate-free with length `2k+2 ≥ 2` and lies in `[a, b]`. That forces `a < b`.
  With `a = b`, every element would equal `a`, contradicting `Nodup`.
- So the double erase removes two distinct elements, each present once, and leaves the
  `2k` interior columns. The same argument works for rows.

At `k = 0` the interior lists are empty, and both sides are `0`. Checked on every cover found,
including the erase lengths. Reading: **exact**.

**C12 `good_placement_dichotomy` (main).** `IsGood k Q → 4k+4 ≤ |Q| ∨
((∀ q, ¬IsLonely Q q) ∧ ∀ d, definedLines k Q d = 2k+1)`.
- The disjunction is classically the same as `|Q| ≤ 4k+3 → …`, which is the claim's
  "either … or else".
- `∀ q` over all squares is equivalent to "no queen of `Q`", because `IsLonely` contains
  `q ∈ Q`.

Reading: **exact**.

**C13 `good_placement_classification` (main).** `IsGood k Q → 4k+4 ≤ |Q| ∨
(|Q| = 4k+2 ∧ ∀ d c, lineCount Q d c ∈ {0, 2}) ∨ (|Q| = 4k+3 ∧ ∀ d, singleLines k Q d = 1)`.
`∀ c` ranges over all `Int` intercepts, so it covers "every line". "Exactly one line holding a
single queen in each direction" is `singleLines = 1`, which loses nothing because single
lines of an on-board placement lie in the intercept range. Reading: **exact**.

**C14 `uncovered_grid` (main).** `IsGood k Q → 4k+4 ≤ |Q| ∨ (…)`, where the second disjunct is:
- `|freeCols| = |freeRows| = 2k+2`;
- the defined diagonal and antidiagonal intercept lists, written inline as the same filters
  `definedLines` uses, each have length `2k+1`;
- any two queens whose column and row are both free are equal ("at most one queen in `U`");
- every `(x, y) ∈ freeCols × freeRows` has `x - y` in the defined-diagonal list or `x + y` in
  the defined-antidiagonal list.

All four parts are the claim's. Reading: **exact**.

**C15 `nica_relations` (main).** `IsGood k Q → 4k+4 ≤ |Q| ∨
((2k+1)A = -((k+1)(G + D)) ∧ (2k+1)B = (k+1)(G - D))`, with `A, B, G, D = definedSum` for
`col`, `row`, `diag` and `anti`, all in `Int`. Consistency check: `boardRange` sums to 0, so
`ΣfreeCols = -A`. C09 applied to C14's grid then gives exactly these relations. Reading:
**exact**.

**C16 `size_4k2_centred` (main).** `IsGood k Q → |Q| ≠ 4k+2 ∨ (…)`, where the second
disjunct is:
- `∀ d, definedSum = 0`;
- `lineCount diag 0 = 2` and `lineCount anti 0 = 2` (the two main diagonals);
- `ΣfreeCols = 0` and `ΣfreeRows = 0`;
- for every `a, b ∈ freeCols` and `a', b' ∈ freeRows` that bound them:
  `a + b = 0 ∧ a' + b' = 0 ∧ a = a'`.

The `≠ … ∨` form is the implication "if `|Q| = 4k+2` then …". The box clause is universally
quantified, but it is not vacuous: when `|Q| = 4k+2 < 4k+4`, C14 makes `freeCols` and
`freeRows` non-empty, so the extremal `a, b, a', b'` exist. Reading: **exact**.

## Small-case sanity (Lean reading, not the proof)

`scripts/check_covers.py`, exhaustive on the `3 × 3` board (`k = 0`):
- There are 23 good placements, of sizes 4, 5 and 6. None has `≤ 3` queens.
- So C12–C16 hold at `k = 0`, through their first disjunct.
- This is consistent with the claims' scope statement: these theorems constrain a
  hypothetical small good placement, and Gardner's bound itself is not claimed.

The grid statements C07–C11 hold on every configuration enumerated for `k = 0, 1`, as
listed above.

## Phase 1 conclusion

All 23 definitions and all 16 theorem statements in `Challenge.lean` match `claims.md`, with
every quantifier, domain restriction, boundary case, disjunctive form and multiplicity
convention accounted for. There is no `Nat` subtraction and no exploitable junk value. My
blind reading is **exact** for C01–C16, with no blocking reds found in Phase 1.

Honest scope note, not a fidelity defect: C12–C16 are stated as "`|Q| ≥ 4k+4` or
(structure)", so they are informative only for a good placement with at most `4k+3` queens,
and none exists at `k = 0`. They do not prove Gardner's bound, and `claims.md` says so.
