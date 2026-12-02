/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QueensPlacement4kPlus3.Tables

/-!
# Closed-form coefficients

With `m = 2k + 1` and `N = 4k + 2`, the coefficient of `x^N y^N` in
`x^bV y^bH (x - y)^bP (x + y)^bM`:

* is `0` for the balanced counts `(m, m, m, m)` (`slopeCoeff_balanced_eq`);
* is non-zero for each of the twelve arrangements of `2k + (2, 1, 1, 0)`, with the closed
  forms `±(-1)^k C(2k, k)`, `±2 (-1)^k C(2k, k)`, `(-1)^(k+1) C(2k+1, k)` and
  `±(-1)^k C(2k+1, k+1)` (lemmas `arr_*`).

All values are reduced to `(x² - y²)^(2k)` times a quartic by `arr_reduce`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace QueensPlacement4kPlus3

theorem slopeCoeff_eval (e a b c d i j : Nat) :
    slopeCoeff (e + a) (e + b) (e + c) (e + d) (i + e) (j + e) = small a b c d (sq e) i j := by
  rw [slopeCoeff_eq_small, small_add]
  show small a b c d (powForm 1 0 e (powForm 0 1 e (sq e))) (i + e) (j + e) = _
  rw [small_XY, powX_shift, powY_shift]

theorem arr_reduce (k a b c d : Nat) :
    slopeCoeff (2 * k + a) (2 * k + b) (2 * k + c) (2 * k + d) (4 * k + 2) (4 * k + 2) =
      small a b c d (sq (2 * k)) (2 * k + 2) (2 * k + 2) := by
  have h := slopeCoeff_eval (2 * k) a b c d (2 * k + 2) (2 * k + 2)
  rwa [show 2 * k + 2 + 2 * k = 4 * k + 2 by omega] at h

/-! ### The five middle coefficients of `(x² - y²)^(2k+2)` -/

theorem sqv40 (k : Nat) :
    sq (2 * k + 2) (2 * k + 4) (2 * k) = (-1) ^ k * (binom (2 * k + 2) (k + 2) : Int) := by
  have h := sq_even (2 * k + 2) (k + 2) k
  rw [show 2 * (k + 2) = 2 * k + 4 by omega,
    if_pos (show k + 2 + k = 2 * k + 2 by omega)] at h
  exact h

theorem sqv31 (k : Nat) : sq (2 * k + 2) (2 * k + 3) (2 * k + 1) = 0 := by
  have h := sq_odd_x (2 * k + 2) (k + 1) (2 * k + 1)
  rwa [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] at h

theorem sqv22 (k : Nat) :
    sq (2 * k + 2) (2 * k + 2) (2 * k + 2) =
      (-1) ^ (k + 1) * (binom (2 * k + 2) (k + 1) : Int) := by
  have h := sq_even (2 * k + 2) (k + 1) (k + 1)
  rw [show 2 * (k + 1) = 2 * k + 2 by omega,
    if_pos (show k + 1 + (k + 1) = 2 * k + 2 by omega)] at h
  exact h

theorem sqv13 (k : Nat) : sq (2 * k + 2) (2 * k + 1) (2 * k + 3) = 0 :=
  sq_odd_x (2 * k + 2) k (2 * k + 3)

theorem sqv04 (k : Nat) :
    sq (2 * k + 2) (2 * k) (2 * k + 4) = (-1) ^ (k + 2) * (binom (2 * k + 2) k : Int) := by
  have h := sq_even (2 * k + 2) k (k + 2)
  rw [show 2 * (k + 2) = 2 * k + 4 by omega,
    if_pos (show k + (k + 2) = 2 * k + 2 by omega)] at h
  exact h

/-! ### The twelve arrangements of `2k + (2, 1, 1, 0)` -/

theorem arr_2110 (k : Nat) :
    slopeCoeff (2 * k + 2) (2 * k + 1) (2 * k + 1) (2 * k + 0) (4 * k + 2) (4 * k + 2) =
      -((-1) ^ k * (binom (2 * k) k : Int)) := by
  rcases k with _ | k
  · decide
  · rw [arr_reduce, show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega]
    simp only [small, powForm, mulForm, sqv40, sqv31, sqv22, sqv13, sqv04, Int.pow_succ]
    grind

theorem arr_2101 (k : Nat) :
    slopeCoeff (2 * k + 2) (2 * k + 1) (2 * k + 0) (2 * k + 1) (4 * k + 2) (4 * k + 2) =
      (-1) ^ k * (binom (2 * k) k : Int) := by
  rcases k with _ | k
  · decide
  · rw [arr_reduce, show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega]
    simp only [small, powForm, mulForm, sqv40, sqv31, sqv22, sqv13, sqv04, Int.pow_succ]
    grind

theorem arr_2011 (k : Nat) :
    slopeCoeff (2 * k + 2) (2 * k + 0) (2 * k + 1) (2 * k + 1) (4 * k + 2) (4 * k + 2) =
      (-1) ^ (k + 1) * (binom (2 * k + 1) k : Int) := by
  rcases k with _ | k
  · decide
  · rw [arr_reduce, show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega, binom_pascal_int (2 * k + 2) k]
    simp only [small, powForm, mulForm, sqv40, sqv31, sqv22, sqv13, sqv04, Int.pow_succ]
    grind

theorem arr_1210 (k : Nat) :
    slopeCoeff (2 * k + 1) (2 * k + 2) (2 * k + 1) (2 * k + 0) (4 * k + 2) (4 * k + 2) =
      (-1) ^ k * (binom (2 * k) k : Int) := by
  rcases k with _ | k
  · decide
  · rw [arr_reduce, show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega]
    simp only [small, powForm, mulForm, sqv40, sqv31, sqv22, sqv13, sqv04, Int.pow_succ]
    grind

theorem arr_1201 (k : Nat) :
    slopeCoeff (2 * k + 1) (2 * k + 2) (2 * k + 0) (2 * k + 1) (4 * k + 2) (4 * k + 2) =
      (-1) ^ k * (binom (2 * k) k : Int) := by
  rcases k with _ | k
  · decide
  · rw [arr_reduce, show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega]
    simp only [small, powForm, mulForm, sqv40, sqv31, sqv22, sqv13, sqv04, Int.pow_succ]
    grind

theorem arr_0211 (k : Nat) :
    slopeCoeff (2 * k + 0) (2 * k + 2) (2 * k + 1) (2 * k + 1) (4 * k + 2) (4 * k + 2) =
      (-1) ^ k * (binom (2 * k + 1) (k + 1) : Int) := by
  rcases k with _ | k
  · decide
  · rw [arr_reduce, show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega, binom_pascal_int (2 * k + 2) (k + 1)]
    simp only [small, powForm, mulForm, sqv40, sqv31, sqv22, sqv13, sqv04, Int.pow_succ]
    grind

theorem arr_1120 (k : Nat) :
    slopeCoeff (2 * k + 1) (2 * k + 1) (2 * k + 2) (2 * k + 0) (4 * k + 2) (4 * k + 2) =
      -2 * ((-1) ^ k * (binom (2 * k) k : Int)) := by
  rcases k with _ | k
  · decide
  · rw [arr_reduce, show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega]
    simp only [small, powForm, mulForm, sqv40, sqv31, sqv22, sqv13, sqv04, Int.pow_succ]
    grind

theorem arr_1021 (k : Nat) :
    slopeCoeff (2 * k + 1) (2 * k + 0) (2 * k + 2) (2 * k + 1) (4 * k + 2) (4 * k + 2) =
      (-1) ^ (k + 1) * (binom (2 * k + 1) k : Int) := by
  rcases k with _ | k
  · decide
  · rw [arr_reduce, show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega, binom_pascal_int (2 * k + 2) k]
    simp only [small, powForm, mulForm, sqv40, sqv31, sqv22, sqv13, sqv04, Int.pow_succ]
    grind

theorem arr_0121 (k : Nat) :
    slopeCoeff (2 * k + 0) (2 * k + 1) (2 * k + 2) (2 * k + 1) (4 * k + 2) (4 * k + 2) =
      -((-1) ^ k * (binom (2 * k + 1) (k + 1) : Int)) := by
  rcases k with _ | k
  · decide
  · rw [arr_reduce, show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega, binom_pascal_int (2 * k + 2) (k + 1)]
    simp only [small, powForm, mulForm, sqv40, sqv31, sqv22, sqv13, sqv04, Int.pow_succ]
    grind

theorem arr_1102 (k : Nat) :
    slopeCoeff (2 * k + 1) (2 * k + 1) (2 * k + 0) (2 * k + 2) (4 * k + 2) (4 * k + 2) =
      2 * ((-1) ^ k * (binom (2 * k) k : Int)) := by
  rcases k with _ | k
  · decide
  · rw [arr_reduce, show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega]
    simp only [small, powForm, mulForm, sqv40, sqv31, sqv22, sqv13, sqv04, Int.pow_succ]
    grind

theorem arr_1012 (k : Nat) :
    slopeCoeff (2 * k + 1) (2 * k + 0) (2 * k + 1) (2 * k + 2) (4 * k + 2) (4 * k + 2) =
      (-1) ^ (k + 1) * (binom (2 * k + 1) k : Int) := by
  rcases k with _ | k
  · decide
  · rw [arr_reduce, show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega, binom_pascal_int (2 * k + 2) k]
    simp only [small, powForm, mulForm, sqv40, sqv31, sqv22, sqv13, sqv04, Int.pow_succ]
    grind

theorem arr_0112 (k : Nat) :
    slopeCoeff (2 * k + 0) (2 * k + 1) (2 * k + 1) (2 * k + 2) (4 * k + 2) (4 * k + 2) =
      (-1) ^ k * (binom (2 * k + 1) (k + 1) : Int) := by
  rcases k with _ | k
  · decide
  · rw [arr_reduce, show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 2 = 2 * k + 4 by omega, binom_pascal_int (2 * k + 2) (k + 1)]
    simp only [small, powForm, mulForm, sqv40, sqv31, sqv22, sqv13, sqv04, Int.pow_succ]
    grind

/-! ### Non-vanishing -/

theorem negOnePow_ne_zero : ∀ k : Nat, ((-1 : Int)) ^ k ≠ 0
  | 0 => by decide
  | k + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_ne_zero (negOnePow_ne_zero k) (by decide)

theorem binom_int_ne_zero {n j : Nat} (h : j ≤ n) : (binom n j : Int) ≠ 0 := by
  have := binom_pos n j h
  omega

theorem valE_ne (k : Nat) : (-1) ^ k * (binom (2 * k) k : Int) ≠ 0 :=
  Int.mul_ne_zero (negOnePow_ne_zero k) (binom_int_ne_zero (by omega))

theorem valF_ne (k : Nat) : (-1) ^ (k + 1) * (binom (2 * k + 1) k : Int) ≠ 0 :=
  Int.mul_ne_zero (negOnePow_ne_zero (k + 1)) (binom_int_ne_zero (by omega))

theorem valG_ne (k : Nat) : (-1) ^ k * (binom (2 * k + 1) (k + 1) : Int) ≠ 0 :=
  Int.mul_ne_zero (negOnePow_ne_zero k) (binom_int_ne_zero (by omega))

/-- Every arrangement of `2k + (2, 1, 1, 0)` has a non-zero coefficient at `x^N y^N`. -/
theorem arrangement_ne_zero (k : Nat) (d2 d0 : Dir) (h : d2 ≠ d0) :
    slopeCoeff (2 * k + slot d2 d0 .col) (2 * k + slot d2 d0 .row) (2 * k + slot d2 d0 .diag)
      (2 * k + slot d2 d0 .anti) (4 * k + 2) (4 * k + 2) ≠ 0 := by
  have hE := valE_ne k
  have hF := valF_ne k
  have hG := valG_ne k
  cases d2 <;> cases d0
  all_goals first
    | exact absurd rfl h
    | skip
  · show slopeCoeff (2 * k + 2) (2 * k + 0) (2 * k + 1) (2 * k + 1) _ _ ≠ 0
    rw [arr_2011]; exact hF
  · show slopeCoeff (2 * k + 2) (2 * k + 1) (2 * k + 0) (2 * k + 1) _ _ ≠ 0
    rw [arr_2101]; exact hE
  · show slopeCoeff (2 * k + 2) (2 * k + 1) (2 * k + 1) (2 * k + 0) _ _ ≠ 0
    rw [arr_2110]; omega
  · show slopeCoeff (2 * k + 0) (2 * k + 2) (2 * k + 1) (2 * k + 1) _ _ ≠ 0
    rw [arr_0211]; exact hG
  · show slopeCoeff (2 * k + 1) (2 * k + 2) (2 * k + 0) (2 * k + 1) _ _ ≠ 0
    rw [arr_1201]; exact hE
  · show slopeCoeff (2 * k + 1) (2 * k + 2) (2 * k + 1) (2 * k + 0) _ _ ≠ 0
    rw [arr_1210]; exact hE
  · show slopeCoeff (2 * k + 0) (2 * k + 1) (2 * k + 2) (2 * k + 1) _ _ ≠ 0
    rw [arr_0121]; omega
  · show slopeCoeff (2 * k + 1) (2 * k + 0) (2 * k + 2) (2 * k + 1) _ _ ≠ 0
    rw [arr_1021]; exact hF
  · show slopeCoeff (2 * k + 1) (2 * k + 1) (2 * k + 2) (2 * k + 0) _ _ ≠ 0
    rw [arr_1120]; omega
  · show slopeCoeff (2 * k + 0) (2 * k + 1) (2 * k + 1) (2 * k + 2) _ _ ≠ 0
    rw [arr_0112]; exact hG
  · show slopeCoeff (2 * k + 1) (2 * k + 0) (2 * k + 1) (2 * k + 2) _ _ ≠ 0
    rw [arr_1012]; exact hF
  · show slopeCoeff (2 * k + 1) (2 * k + 1) (2 * k + 0) (2 * k + 2) _ _ ≠ 0
    rw [arr_1102]; omega

/-! ### The balanced count and the odd extension -/

theorem slopeCoeff_balanced_eq (k : Nat) :
    slopeCoeff (2 * k + 1) (2 * k + 1) (2 * k + 1) (2 * k + 1) (4 * k + 2) (4 * k + 2) = 0 := by
  have h := slopeCoeff_eval (2 * k + 1) 0 0 0 0 (2 * k + 1) (2 * k + 1)
  rw [show 2 * k + 1 + (2 * k + 1) = 4 * k + 2 by omega] at h
  simp only [Nat.add_zero] at h
  rw [h]
  exact sq_odd_x (2 * k + 1) k (2 * k + 1)

/-- The top form of `2k + 1` diagonals and `2k + 1` antidiagonals, `(x² - y²)^(2k+1)`, has no
`x^(2k+1) y^(2k+1)` term. -/
theorem diag_top_mid (k : Nat) :
    slopeCoeff 0 0 (2 * k + 1) (2 * k + 1) (2 * k + 1) (2 * k + 1) = 0 :=
  sq_odd_x (2 * k + 1) k (2 * k + 1)

/-- The coefficient of `x^(2k+2+2i) y^(2k-2i)` in `(x² - y²)^(2k+1)` is non-zero for `i ≤ k`. -/
theorem diag_top_odd_ne (k i : Nat) (hi : i ≤ k) :
    slopeCoeff 0 0 (2 * k + 1) (2 * k + 1) (2 * (k + 1 + i)) (2 * (k - i)) ≠ 0 := by
  show sq (2 * k + 1) (2 * (k + 1 + i)) (2 * (k - i)) ≠ 0
  rw [sq_even, if_pos (show k + 1 + i + (k - i) = 2 * k + 1 by omega)]
  exact Int.mul_ne_zero (negOnePow_ne_zero _) (binom_int_ne_zero (by omega))

end QueensPlacement4kPlus3
