/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Definitions for `queens-placement-4k-plus-3`

The proved library's copy of every definition of the frozen statement file `Challenge.lean`
(byte-identical, so the kernel comparator can check that the two agree): the centred
`(4k+3) × (4k+3)` board, line counts, good placements, lonely queens, defined lines, the
uncovered grid `U`, and the coefficient tables of products of linear forms.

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

end QueensPlacement4kPlus3
