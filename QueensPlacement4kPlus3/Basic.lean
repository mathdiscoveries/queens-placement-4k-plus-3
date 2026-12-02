/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QueensPlacement4kPlus3.Placement

/-!
# The proved library of `queens-placement-4k-plus-3`

Every theorem of the statement file `Challenge.lean`, under the same name and with the same
statement: the closed-form Combinatorial Nullstellensatz coefficients (`slopeCoeff_closed_forms`,
`slopeCoeff_arrangement_ne_zero`, `slopeCoeff_balanced`, `diag_top_mid`, `diag_top_odd`), the Alon
step and the grid-cover theorems (`alon_no_cover`, `punctured_grid_no_cover`,
`odd_extension_no_cover`, `cover_unica`, `diagonal_cover_box`, `diagonal_cover_centre_sums`), and
the placement theorems (`good_placement_dichotomy`, `good_placement_classification`,
`uncovered_grid`, `nica_relations`, `size_4k2_centred`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace QueensPlacement4kPlus3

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
        (-1) ^ k * (binom (2 * k + 1) (k + 1) : Int) :=
  ⟨arr_2110 k, arr_2101 k, arr_2011 k, arr_1210 k, arr_1201 k, arr_0211 k, arr_1120 k,
    arr_1021 k, arr_0121 k, arr_1102 k, arr_1012 k, arr_0112 k⟩

/-- **The arrangement coefficients are non-zero.** For every arrangement `(2, 1, 1, 0)` of the
four directions, the coefficient of `x^(4k+2) y^(4k+2)` is non-zero. -/
theorem slopeCoeff_arrangement_ne_zero (k : Nat) (d2 d0 : Dir) (h : d2 ≠ d0) :
    slopeCoeff (2 * k + slot d2 d0 .col) (2 * k + slot d2 d0 .row) (2 * k + slot d2 d0 .diag)
      (2 * k + slot d2 d0 .anti) (4 * k + 2) (4 * k + 2) ≠ 0 :=
  arrangement_ne_zero k d2 d0 h

/-- **The balanced count is degenerate.** With `2k + 1` lines in each direction the coefficient
of `x^(4k+2) y^(4k+2)` vanishes, so the Alon step alone cannot treat that case. -/
theorem slopeCoeff_balanced (k : Nat) :
    slopeCoeff (2 * k + 1) (2 * k + 1) (2 * k + 1) (2 * k + 1) (4 * k + 2) (4 * k + 2) = 0 :=
  slopeCoeff_balanced_eq k

/-- The coefficient of `x^(2k+2+2i) y^(2j)` in `(x - y)^(2k+1) (x + y)^(2k+1)`, `i + j = k`, is
non-zero. -/
theorem diag_top_odd (k i j : Nat) (h : i + j = k) :
    slopeCoeff 0 0 (2 * k + 1) (2 * k + 1) (2 * (k + 1 + i)) (2 * j) ≠ 0 := by
  have hj : j = k - i := by omega
  subst hj
  exact diag_top_odd_ne k i (by omega)

end QueensPlacement4kPlus3
