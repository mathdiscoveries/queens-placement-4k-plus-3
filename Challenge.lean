/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Palomar Challenge: Oh-Schmitt-Wang Queens Placement on `(4k+3)`-Boards

Frozen pure core Lean 4.35 statement specification (zero Mathlib imports): the definitions
(the centred `(4k+3) × (4k+3)` board, line counts, good placements, lonely queens, defined
lines, the uncovered grid `U`, and the coefficient tables of products of linear forms) and
all 16 compared theorems proved by `QueensPlacement4kPlus3` (whose definitions in
`QueensPlacement4kPlus3/Defs.lean` are byte-identical copies of those below).

Generated and checked by AI systems.
-/

@[expose] public section

namespace QueensPlacement4kPlus3

/-- A square of the board in centred integer coordinates `(x, y)`. -/
abbrev Square := Int × Int

/-- The four line directions of the queens graph: columns `x = c`, rows `y = c`,
diagonals `x - y = c` (slope `+1`) and antidiagonals `x + y = c` (slope `-1`). -/
inductive Dir where
  | col
  | row
  | diag
  | anti
  deriving DecidableEq

/-- The intercept `c` of the line of direction `d` through `p`. -/
def Dir.key : Dir → Square → Int
  | .col, p => p.1
  | .row, p => p.2
  | .diag, p => p.1 - p.2
  | .anti, p => p.1 + p.2

/-- `p` is a square of the `(4k+3) × (4k+3)` board `[-(2k+1), 2k+1]²`. -/
def OnBoard (k : Nat) (p : Square) : Prop :=
  -(2 * (k : Int) + 1) ≤ p.1 ∧ p.1 ≤ 2 * (k : Int) + 1 ∧
    -(2 * (k : Int) + 1) ≤ p.2 ∧ p.2 ≤ 2 * (k : Int) + 1

/-- Number of queens of `Q` on the line of direction `d` with intercept `c`. -/
def lineCount (Q : List Square) (d : Dir) (c : Int) : Nat :=
  Q.countP (fun p => d.key p == c)

/-- A good placement on the `(4k+3) × (4k+3)` board: distinct queens on the board, no line
(row, column or diagonal) holds three queens, and every empty square lies on a line holding
exactly two queens (a *defined* line). -/
def IsGood (k : Nat) (Q : List Square) : Prop :=
  Q.Nodup ∧ (∀ p ∈ Q, OnBoard k p) ∧ (∀ d c, lineCount Q d c ≤ 2) ∧
    ∀ p, OnBoard k p → p ∉ Q → ∃ d, lineCount Q d (d.key p) = 2

/-- A lonely queen of `Q`: a queen alone on each of its four lines. -/
def IsLonely (Q : List Square) (q : Square) : Prop :=
  q ∈ Q ∧ ∀ d, lineCount Q d (d.key q) = 1

/-- `intRange lo n = [lo, lo + 1, …, lo + n - 1]`. -/
def intRange (lo : Int) : Nat → List Int
  | 0 => []
  | n + 1 => lo :: intRange (lo + 1) n

/-- The column (or row) coordinates of the board: `[-(2k+1), 2k+1]`. -/
def boardRange (k : Nat) : List Int := intRange (-(2 * (k : Int) + 1)) (4 * k + 3)

/-- Every intercept a line through a board square can have: `[-(4k+2), 4k+2]`. -/
def interceptRange (k : Nat) : List Int := intRange (-(4 * (k : Int) + 2)) (8 * k + 5)

/-- Number of lines of direction `d` holding exactly two queens of `Q` (defined lines). -/
def definedLines (k : Nat) (Q : List Square) (d : Dir) : Nat :=
  ((interceptRange k).filter (fun c => lineCount Q d c == 2)).length

/-- Number of lines of direction `d` holding exactly one queen of `Q`. -/
def singleLines (k : Nat) (Q : List Square) (d : Dir) : Nat :=
  ((interceptRange k).filter (fun c => lineCount Q d c == 1)).length

/-- Sum of the intercepts of the defined lines of direction `d` (the sums `A`, `B`, `G`, `D` of
the source for columns, rows, diagonals and antidiagonals). -/
def definedSum (k : Nat) (Q : List Square) (d : Dir) : Int :=
  ((interceptRange k).filter (fun c => lineCount Q d c == 2)).sum

/-- The columns of the board that are not defined lines (the column set `U_c` of the grid `U`). -/
def freeCols (k : Nat) (Q : List Square) : List Int :=
  (boardRange k).filter (fun x => lineCount Q .col x != 2)

/-- The rows of the board that are not defined lines (the row set `U_r` of the grid `U`). -/
def freeRows (k : Nat) (Q : List Square) : List Int :=
  (boardRange k).filter (fun y => lineCount Q .row y != 2)

/-- The points of the grid `Uc × Ur`. -/
def gridPoints (Uc Ur : List Int) : List Square :=
  Uc.flatMap (fun x => Ur.map (fun y => (x, y)))

/-- `p` lies on the boundary of the box `[a, b] × [a', b']` (given `p` lies in the box). -/
def boxBoundary (a b a' b' : Int) (p : Square) : Bool :=
  p.1 == a || p.1 == b || p.2 == a' || p.2 == b'

/-- Binomial coefficients by Pascal's rule. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Coefficient table of `(α x + β y) · f`, where `f i j` is the coefficient of `x^i y^j`. -/
def mulForm (α β : Int) (f : Nat → Nat → Int) : Nat → Nat → Int
  | 0, 0 => 0
  | i + 1, 0 => α * f i 0
  | 0, j + 1 => β * f 0 j
  | i + 1, j + 1 => α * f i (j + 1) + β * f (i + 1) j

/-- Coefficient table of the constant polynomial `1`. -/
def oneTable : Nat → Nat → Int
  | 0, 0 => 1
  | _, _ => 0

/-- Coefficient table of `(α x + β y)^e · f`. -/
def powForm (α β : Int) : Nat → (Nat → Nat → Int) → Nat → Nat → Int
  | 0, f => f
  | e + 1, f => mulForm α β (powForm α β e f)

/-- `slopeCoeff bV bH bP bM i j` is the coefficient of `x^i y^j` in
`x^bV · y^bH · (x - y)^bP · (x + y)^bM`, the top form of a product of `bV` column lines,
`bH` row lines, `bP` diagonals and `bM` antidiagonals. -/
def slopeCoeff (bV bH bP bM i j : Nat) : Int :=
  powForm 1 0 bV (powForm 0 1 bH (powForm 1 (-1) bP (powForm 1 1 bM oneTable))) i j

/-- The slot of direction `d` in the arrangement of `(2, 1, 1, 0)` that puts `2` on `d2` and `0`
on `d0` (and `1` on the two other directions). -/
def slot (d2 d0 d : Dir) : Nat := if d = d2 then 2 else if d = d0 then 0 else 1

/-! ### Theorems -/

/-- **Closed-form coefficients.** The coefficient of `x^(4k+2) y^(4k+2)` in the top form
`x^bV y^bH (x - y)^bP (x + y)^bM` for each of the twelve arrangements of `2k + (2, 1, 1, 0)`, in
terms of `E = (-1)^k C(2k, k)`, `F = (-1)^(k+1) C(2k+1, k)` and `G = (-1)^k C(2k+1, k+1)`. -/
theorem slopeCoeff_closed_forms (k : Nat) :
    slopeCoeff (2 * k + 2) (2 * k + 1) (2 * k + 1) (2 * k) (4 * k + 2) (4 * k + 2) =
        -((-1) ^ k * (binom (2 * k) k : Int)) ∧
      slopeCoeff (2 * k + 2) (2 * k + 1) (2 * k) (2 * k + 1) (4 * k + 2) (4 * k + 2) =
        (-1) ^ k * (binom (2 * k) k : Int) ∧
      slopeCoeff (2 * k + 2) (2 * k) (2 * k + 1) (2 * k + 1) (4 * k + 2) (4 * k + 2) =
        (-1) ^ (k + 1) * (binom (2 * k + 1) k : Int) ∧
      slopeCoeff (2 * k + 1) (2 * k + 2) (2 * k + 1) (2 * k) (4 * k + 2) (4 * k + 2) =
        (-1) ^ k * (binom (2 * k) k : Int) ∧
      slopeCoeff (2 * k + 1) (2 * k + 2) (2 * k) (2 * k + 1) (4 * k + 2) (4 * k + 2) =
        (-1) ^ k * (binom (2 * k) k : Int) ∧
      slopeCoeff (2 * k) (2 * k + 2) (2 * k + 1) (2 * k + 1) (4 * k + 2) (4 * k + 2) =
        (-1) ^ k * (binom (2 * k + 1) (k + 1) : Int) ∧
      slopeCoeff (2 * k + 1) (2 * k + 1) (2 * k + 2) (2 * k) (4 * k + 2) (4 * k + 2) =
        -2 * ((-1) ^ k * (binom (2 * k) k : Int)) ∧
      slopeCoeff (2 * k + 1) (2 * k) (2 * k + 2) (2 * k + 1) (4 * k + 2) (4 * k + 2) =
        (-1) ^ (k + 1) * (binom (2 * k + 1) k : Int) ∧
      slopeCoeff (2 * k) (2 * k + 1) (2 * k + 2) (2 * k + 1) (4 * k + 2) (4 * k + 2) =
        -((-1) ^ k * (binom (2 * k + 1) (k + 1) : Int)) ∧
      slopeCoeff (2 * k + 1) (2 * k + 1) (2 * k) (2 * k + 2) (4 * k + 2) (4 * k + 2) =
        2 * ((-1) ^ k * (binom (2 * k) k : Int)) ∧
      slopeCoeff (2 * k + 1) (2 * k) (2 * k + 1) (2 * k + 2) (4 * k + 2) (4 * k + 2) =
        (-1) ^ (k + 1) * (binom (2 * k + 1) k : Int) ∧
      slopeCoeff (2 * k) (2 * k + 1) (2 * k + 1) (2 * k + 2) (4 * k + 2) (4 * k + 2) =
        (-1) ^ k * (binom (2 * k + 1) (k + 1) : Int) := by
  sorry

/-- **The arrangement coefficients are non-zero.** For every arrangement `(2, 1, 1, 0)` of the
four directions, the coefficient of `x^(4k+2) y^(4k+2)` is non-zero. -/
theorem slopeCoeff_arrangement_ne_zero (k : Nat) (d2 d0 : Dir) (h : d2 ≠ d0) :
    slopeCoeff (2 * k + slot d2 d0 .col) (2 * k + slot d2 d0 .row) (2 * k + slot d2 d0 .diag)
      (2 * k + slot d2 d0 .anti) (4 * k + 2) (4 * k + 2) ≠ 0 := by
  sorry

/-- **The balanced count is degenerate.** With `2k + 1` lines in each direction the coefficient
of `x^(4k+2) y^(4k+2)` vanishes, so the Alon step alone cannot treat that case. -/
theorem slopeCoeff_balanced (k : Nat) :
    slopeCoeff (2 * k + 1) (2 * k + 1) (2 * k + 1) (2 * k + 1) (4 * k + 2) (4 * k + 2) = 0 := by
  sorry

/-- The top form of `2k + 1` diagonals and `2k + 1` antidiagonals, `(x² - y²)^(2k+1)`, has no
`x^(2k+1) y^(2k+1)` term. -/
theorem diag_top_mid (k : Nat) :
    slopeCoeff 0 0 (2 * k + 1) (2 * k + 1) (2 * k + 1) (2 * k + 1) = 0 := by
  sorry

/-- The coefficient of `x^(2k+2+2i) y^(2j)` in `(x - y)^(2k+1) (x + y)^(2k+1)`, `i + j = k`, is
non-zero. -/
theorem diag_top_odd (k i j : Nat) (h : i + j = k) :
    slopeCoeff 0 0 (2 * k + 1) (2 * k + 1) (2 * (k + 1 + i)) (2 * j) ≠ 0 := by
  sorry

/-- **Alon step.** No family of lines whose direction counts are dominated by the arrangement
`2k + (2, 1, 1, 0)` with `2` on `d2` and `0` on `d0` covers the `(4k+3) × (4k+3)` board. -/
theorem alon_no_cover (k : Nat) (d2 d0 : Dir) (h : d2 ≠ d0) (ls : List (Dir × Int))
    (hcnt : ∀ d, ls.countP (fun l => l.1 == d) ≤ 2 * k + slot d2 d0 d) :
    ∃ p : Square, OnBoard k p ∧ ∀ l ∈ ls, l.1.key p ≠ l.2 := by
  sorry

/-- **Theorem D (punctured grid).** If `2k + 1` diagonals and `2k + 1` antidiagonals cover every
point but `(x0, y0)` of a `(2k+2) × (2k+2)` grid, they cover `(x0, y0)` as well. -/
theorem punctured_grid_no_cover (k : Nat) (Uc Ur G D : List Int) (x0 y0 : Int)
    (hUc : Uc.Nodup) (hUr : Ur.Nodup) (hc : Uc.length = 2 * k + 2)
    (hr : Ur.length = 2 * k + 2) (hG : G.length = 2 * k + 1) (hD : D.length = 2 * k + 1)
    (hx0 : x0 ∈ Uc) (hy0 : y0 ∈ Ur)
    (hcov : ∀ x ∈ Uc, ∀ y ∈ Ur, (x, y) ≠ (x0, y0) → x - y ∈ G ∨ x + y ∈ D) :
    x0 - y0 ∈ G ∨ x0 + y0 ∈ D := by
  sorry

/-- **Odd extension.** `2k + 1` diagonals and `2k + 1` antidiagonals never cover a grid of
`2k + 3 + 2i` columns and `2k + 1 - 2i` rows. -/
theorem odd_extension_no_cover (k i : Nat) (S1 S2 G D : List Int) (h1 : S1.Nodup)
    (h2 : S2.Nodup) (hl1 : S1.length = 2 * k + 3 + 2 * i) (hl2 : S2.length + 2 * i = 2 * k + 1)
    (hG : G.length = 2 * k + 1) (hD : D.length = 2 * k + 1) :
    ∃ x ∈ S1, ∃ y ∈ S2, x - y ∉ G ∧ x + y ∉ D := by
  sorry

/-- **First-order relations of a diagonal cover.** If `2k + 1` diagonals `x - y = g` (`g ∈ G`)
and `2k + 1` antidiagonals `x + y = e` (`e ∈ D`) cover a `(2k+2) × (2k+2)` grid `Uc × Ur`,
then `(k+1)(ΣG + ΣD) = (2k+1) ΣUc` and `(k+1)(ΣD - ΣG) = (2k+1) ΣUr`. -/
theorem cover_unica (k : Nat) (Uc Ur G D : List Int) (hUc : Uc.Nodup) (hUr : Ur.Nodup)
    (hc : Uc.length = 2 * k + 2) (hr : Ur.length = 2 * k + 2) (hG : G.length = 2 * k + 1)
    (hD : D.length = 2 * k + 1) (hcov : ∀ x ∈ Uc, ∀ y ∈ Ur, x - y ∈ G ∨ x + y ∈ D) :
    ((k : Int) + 1) * (G.sum + D.sum) = (2 * (k : Int) + 1) * Uc.sum ∧
      ((k : Int) + 1) * (D.sum - G.sum) = (2 * (k : Int) + 1) * Ur.sum := by
  sorry

/-- **Companion (iii): the bounding box.** A cover of a `(2k+2) × (2k+2)` grid by `2k + 1`
diagonals and `2k + 1` antidiagonals has a square bounding box `[a, b] × [a', b']`; its corner
lines `x - y = a - a'` and `x + y = a + b'` are lines of the cover; every line of the cover holds
exactly two grid points of the box boundary; and every grid point of the box boundary lies on
exactly one line of the cover. -/
theorem diagonal_cover_box (k : Nat) (Uc Ur G D : List Int) (a b a' b' : Int)
    (hUc : Uc.Nodup) (hUr : Ur.Nodup) (hc : Uc.length = 2 * k + 2) (hr : Ur.length = 2 * k + 2)
    (hG : G.length = 2 * k + 1) (hD : D.length = 2 * k + 1)
    (hcov : ∀ x ∈ Uc, ∀ y ∈ Ur, x - y ∈ G ∨ x + y ∈ D)
    (ha : a ∈ Uc) (hb : b ∈ Uc) (ha' : a' ∈ Ur) (hb' : b' ∈ Ur)
    (hbox : ∀ x ∈ Uc, a ≤ x ∧ x ≤ b) (hbox' : ∀ y ∈ Ur, a' ≤ y ∧ y ≤ b') :
    b - a = b' - a' ∧ a - a' ∈ G ∧ a + b' ∈ D ∧
      (∀ g ∈ G, ((gridPoints Uc Ur).filter
        (fun p => boxBoundary a b a' b' p && p.1 - p.2 == g)).length = 2) ∧
      (∀ e ∈ D, ((gridPoints Uc Ur).filter
        (fun p => boxBoundary a b a' b' p && p.1 + p.2 == e)).length = 2) ∧
      ∀ p ∈ gridPoints Uc Ur, boxBoundary a b a' b' p = true →
        G.count (p.1 - p.2) + D.count (p.1 + p.2) = 1 := by
  sorry

/-- **Companion (iii): centre sums.** For such a cover, `ΣUc = (k+1)(a+b)` and
`ΣUr = (k+1)(a'+b')`; equivalently the `2k` interior columns (rows) of the box sum to `k` times
its side, measured from the corner `a` (`a'`). -/
theorem diagonal_cover_centre_sums (k : Nat) (Uc Ur G D : List Int) (a b a' b' : Int)
    (hUc : Uc.Nodup) (hUr : Ur.Nodup) (hc : Uc.length = 2 * k + 2) (hr : Ur.length = 2 * k + 2)
    (hG : G.length = 2 * k + 1) (hD : D.length = 2 * k + 1)
    (hcov : ∀ x ∈ Uc, ∀ y ∈ Ur, x - y ∈ G ∨ x + y ∈ D)
    (ha : a ∈ Uc) (hb : b ∈ Uc) (ha' : a' ∈ Ur) (hb' : b' ∈ Ur)
    (hbox : ∀ x ∈ Uc, a ≤ x ∧ x ≤ b) (hbox' : ∀ y ∈ Ur, a' ≤ y ∧ y ≤ b') :
    Uc.sum = ((k : Int) + 1) * (a + b) ∧ Ur.sum = ((k : Int) + 1) * (a' + b') ∧
      (((Uc.erase a).erase b).map (fun x => x - a)).sum = (k : Int) * (b - a) ∧
      (((Ur.erase a').erase b').map (fun y => y - a')).sum = (k : Int) * (b' - a') := by
  sorry

/-- **Lonely-queen exclusion and `2k + 1` defined lines.** A good placement of at most `4k + 3`
queens has no lonely queen and exactly `2k + 1` defined lines in each direction. -/
theorem good_placement_dichotomy (k : Nat) (Q : List Square) (hQ : IsGood k Q) :
    4 * k + 4 ≤ Q.length ∨ ((∀ q, ¬ IsLonely Q q) ∧ ∀ d, definedLines k Q d = 2 * k + 1) := by
  sorry

/-- **Size classification.** A good placement of at most `4k + 3` queens has either `4k + 2`
queens, every line holding `0` or `2` of them, or `4k + 3` queens, with exactly one line holding a
single queen in each direction. -/
theorem good_placement_classification (k : Nat) (Q : List Square) (hQ : IsGood k Q) :
    4 * k + 4 ≤ Q.length ∨
      (Q.length = 4 * k + 2 ∧ ∀ d c, lineCount Q d c = 0 ∨ lineCount Q d c = 2) ∨
      (Q.length = 4 * k + 3 ∧ ∀ d, singleLines k Q d = 1) := by
  sorry

/-- **The uncovered grid.** For a good placement of at most `4k + 3` queens, the undefined columns
and rows form a `(2k+2) × (2k+2)` grid `U`; it holds at most one queen; and it is covered by the
`2k + 1` defined diagonals and the `2k + 1` defined antidiagonals. -/
theorem uncovered_grid (k : Nat) (Q : List Square) (hQ : IsGood k Q) :
    4 * k + 4 ≤ Q.length ∨
      ((freeCols k Q).length = 2 * k + 2 ∧ (freeRows k Q).length = 2 * k + 2 ∧
        ((interceptRange k).filter (fun c => lineCount Q .diag c == 2)).length = 2 * k + 1 ∧
        ((interceptRange k).filter (fun c => lineCount Q .anti c == 2)).length = 2 * k + 1 ∧
        (∀ p ∈ Q, ∀ q ∈ Q, p.1 ∈ freeCols k Q → p.2 ∈ freeRows k Q → q.1 ∈ freeCols k Q →
          q.2 ∈ freeRows k Q → p = q) ∧
        ∀ x ∈ freeCols k Q, ∀ y ∈ freeRows k Q,
          x - y ∈ (interceptRange k).filter (fun c => lineCount Q .diag c == 2) ∨
            x + y ∈ (interceptRange k).filter (fun c => lineCount Q .anti c == 2)) := by
  sorry

/-- **Nica's relations.** For a good placement of at most `4k + 3` queens, the sums `A`, `B`,
`G`, `D` of the intercepts of the defined columns, rows, diagonals and antidiagonals satisfy
`(2k+1) A = -(k+1)(G + D)` and `(2k+1) B = (k+1)(G - D)`. -/
theorem nica_relations (k : Nat) (Q : List Square) (hQ : IsGood k Q) :
    4 * k + 4 ≤ Q.length ∨
      ((2 * (k : Int) + 1) * definedSum k Q .col =
          -(((k : Int) + 1) * (definedSum k Q .diag + definedSum k Q .anti)) ∧
        (2 * (k : Int) + 1) * definedSum k Q .row =
          ((k : Int) + 1) * (definedSum k Q .diag - definedSum k Q .anti)) := by
  sorry

/-- **The centred case.** If a good placement has `4k + 2` queens, the four intercept sums vanish,
both main diagonals are defined lines, the undefined columns and rows sum to `0`, and the bounding
box `[a, b] × [a', b']` of the uncovered grid is centred and square: `a + b = 0`, `a' + b' = 0`,
`a = a'`. -/
theorem size_4k2_centred (k : Nat) (Q : List Square) (hQ : IsGood k Q) :
    Q.length ≠ 4 * k + 2 ∨
      ((∀ d, definedSum k Q d = 0) ∧ lineCount Q .diag 0 = 2 ∧ lineCount Q .anti 0 = 2 ∧
        (freeCols k Q).sum = 0 ∧ (freeRows k Q).sum = 0 ∧
        ∀ a b a' b', a ∈ freeCols k Q → b ∈ freeCols k Q → a' ∈ freeRows k Q →
          b' ∈ freeRows k Q → (∀ x ∈ freeCols k Q, a ≤ x ∧ x ≤ b) →
          (∀ y ∈ freeRows k Q, a' ≤ y ∧ y ≤ b') → a + b = 0 ∧ a' + b' = 0 ∧ a = a') := by
  sorry

end QueensPlacement4kPlus3
