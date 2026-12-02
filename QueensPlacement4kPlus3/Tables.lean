/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QueensPlacement4kPlus3.Defs

/-!
# Algebra of coefficient tables

Multiplication by linear forms commutes (`mulForm_comm`), powers add (`powForm_add`), the
shifts `x^e` and `y^e` move coefficients (`powX_shift`, `powY_shift`), and the table of
`(x - y)^t (x + y)^t = (x² - y²)^t` has the closed form `sq_even` / `sq_odd_x` / `sq_odd_y`.
Binomial identities: Pascal, symmetry and absorption.

Generated and checked by AI systems.
-/

@[expose] public section

namespace QueensPlacement4kPlus3

/-! ### Binomial coefficients -/

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_succ_succ (n j : Nat) : binom (n + 1) (j + 1) = binom n j + binom n (j + 1) := rfl

theorem binom_eq_zero_of_lt : ∀ (n j : Nat), n < j → binom n j = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j + 1, h => by
    rw [binom_succ_succ, binom_eq_zero_of_lt n j (by omega),
      binom_eq_zero_of_lt n (j + 1) (by omega)]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by rw [binom_succ_succ, binom_self n, binom_eq_zero_of_lt n (n + 1) (by omega)]

theorem binom_pos : ∀ (n j : Nat), j ≤ n → 0 < binom n j
  | _, 0, _ => by rw [binom_zero_right]; decide
  | 0, _ + 1, h => absurd h (by omega)
  | n + 1, j + 1, h => by
    rw [binom_succ_succ]
    have := binom_pos n j (by omega)
    omega

theorem binom_symm : ∀ (a b : Nat), binom (a + b) a = binom (a + b) b
  | 0, b => by rw [Nat.zero_add, binom_zero_right, binom_self]
  | a + 1, 0 => by rw [Nat.add_zero, binom_zero_right, binom_self]
  | a + 1, b + 1 => by
    have e : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
    rw [e, binom_succ_succ (a + b + 1) a, binom_succ_succ (a + b + 1) b]
    have h1 := binom_symm a (b + 1)
    have h2 := binom_symm (a + 1) b
    rw [show a + (b + 1) = a + b + 1 by omega] at h1
    rw [show a + 1 + b = a + b + 1 by omega] at h2
    rw [h1, h2]
    omega

/-- Absorption: `(j + 1) · C(n + 1, j + 1) = (n + 1) · C(n, j)`. -/
theorem binom_absorb : ∀ (n j : Nat), (j + 1) * binom (n + 1) (j + 1) = (n + 1) * binom n j
  | 0, 0 => rfl
  | 0, j + 1 => by simp [binom]
  | n + 1, 0 => by
    have h := binom_absorb n 0
    simp [binom] at h ⊢
    omega
  | n + 1, j + 1 => by
    have h1 := binom_absorb n j
    have h2 := binom_absorb n (j + 1)
    have hp : binom (n + 1) (j + 1) = binom n j + binom n (j + 1) := binom_succ_succ n j
    rw [binom_succ_succ (n + 1) (j + 1)]
    grind

/-- Pascal's rule cast to `Int`. -/
theorem binom_pascal_int (n j : Nat) :
    ((binom (n + 1) (j + 1) : Nat) : Int) = (binom n j : Int) + (binom n (j + 1) : Int) := by
  rw [binom_succ_succ]
  omega

/-! ### Linear forms acting on tables -/

theorem oneTable_apply (i j : Nat) : oneTable i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  rcases i with _ | i <;> rcases j with _ | j <;> rfl

theorem mulForm_comm (α β γ δ : Int) (f : Nat → Nat → Int) :
    mulForm α β (mulForm γ δ f) = mulForm γ δ (mulForm α β f) := by
  funext i j
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp only [mulForm] <;> grind

theorem powForm_mulForm (α β γ δ : Int) (e : Nat) (f : Nat → Nat → Int) :
    powForm α β e (mulForm γ δ f) = mulForm γ δ (powForm α β e f) := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [powForm]; rw [ih, mulForm_comm]

theorem powForm_comm (α β γ δ : Int) (e e' : Nat) (f : Nat → Nat → Int) :
    powForm α β e (powForm γ δ e' f) = powForm γ δ e' (powForm α β e f) := by
  induction e' with
  | zero => rfl
  | succ e' ih => simp only [powForm]; rw [powForm_mulForm, ih]

theorem powForm_add (α β : Int) (e e' : Nat) (f : Nat → Nat → Int) :
    powForm α β (e + e') f = powForm α β e' (powForm α β e f) := by
  induction e' with
  | zero => rfl
  | succ e' ih =>
    show powForm α β ((e + e') + 1) f = _
    simp only [powForm]
    rw [ih]

theorem mulForm_lin (α β a b : Int) (f g : Nat → Nat → Int) :
    mulForm α β (fun i j => a * f i j + b * g i j) =
      fun i j => a * mulForm α β f i j + b * mulForm α β g i j := by
  funext i j
  rcases i with _ | i <;> rcases j with _ | j <;> simp only [mulForm] <;> grind

theorem powForm_lin (α β a b : Int) (e : Nat) (f g : Nat → Nat → Int) :
    powForm α β e (fun i j => a * f i j + b * g i j) =
      fun i j => a * powForm α β e f i j + b * powForm α β e g i j := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [powForm]
    rw [ih, mulForm_lin]

/-- Multiplying by `x^e` shifts the table by `e` in the first index. -/
theorem powX_shift (e : Nat) (g : Nat → Nat → Int) (i j : Nat) :
    powForm 1 0 e g (i + e) j = g i j := by
  induction e generalizing j with
  | zero => rfl
  | succ e ih =>
    show powForm 1 0 (e + 1) g ((i + e) + 1) j = g i j
    rcases j with _ | j <;> simp only [powForm, mulForm, ih] <;> grind

/-- Multiplying by `y^e` shifts the table by `e` in the second index. -/
theorem powY_shift (e : Nat) (g : Nat → Nat → Int) (i j : Nat) :
    powForm 0 1 e g i (j + e) = g i j := by
  induction e generalizing i with
  | zero => rfl
  | succ e ih =>
    show powForm 0 1 (e + 1) g i ((j + e) + 1) = g i j
    rcases i with _ | i <;> simp only [powForm, mulForm, ih] <;> grind

/-- The table of `x^a y^b (x - y)^c (x + y)^d · f`. -/
def small (a b c d : Nat) (f : Nat → Nat → Int) : Nat → Nat → Int :=
  powForm 1 0 a (powForm 0 1 b (powForm 1 (-1) c (powForm 1 1 d f)))

theorem slopeCoeff_eq_small (a b c d i j : Nat) :
    slopeCoeff a b c d i j = small a b c d oneTable i j := rfl

theorem small_succ_a (a b c d : Nat) (f : Nat → Nat → Int) :
    small (a + 1) b c d f = mulForm 1 0 (small a b c d f) := rfl

theorem small_succ_b (a b c d : Nat) (f : Nat → Nat → Int) :
    small a (b + 1) c d f = mulForm 0 1 (small a b c d f) := by
  simp only [small, powForm, powForm_mulForm]

theorem small_succ_c (a b c d : Nat) (f : Nat → Nat → Int) :
    small a b (c + 1) d f = mulForm 1 (-1) (small a b c d f) := by
  simp only [small, powForm, powForm_mulForm]

theorem small_succ_d (a b c d : Nat) (f : Nat → Nat → Int) :
    small a b c (d + 1) f = mulForm 1 1 (small a b c d f) := by
  simp only [small, powForm, powForm_mulForm]

theorem small_add (e a b c d : Nat) (f : Nat → Nat → Int) :
    small (e + a) (e + b) (e + c) (e + d) f = small a b c d (small e e e e f) := by
  unfold small
  rw [powForm_add 1 0 e a, powForm_add 0 1 e b, powForm_add 1 (-1) e c, powForm_add 1 1 e d]
  rw [powForm_comm 1 0 0 1 e b, powForm_comm 0 1 1 (-1) e c, powForm_comm 1 0 1 (-1) e c,
    powForm_comm 1 (-1) 1 1 e d, powForm_comm 0 1 1 1 e d, powForm_comm 1 0 1 1 e d]

theorem small_XY (a b c d e : Nat) (g : Nat → Nat → Int) :
    small a b c d (powForm 1 0 e (powForm 0 1 e g)) =
      powForm 1 0 e (powForm 0 1 e (small a b c d g)) := by
  unfold small
  rw [powForm_comm 1 1 1 0 d e, powForm_comm 1 1 0 1 d e, powForm_comm 1 (-1) 1 0 c e,
    powForm_comm 1 (-1) 0 1 c e, powForm_comm 0 1 1 0 b e, powForm_comm 0 1 0 1 b e,
    powForm_comm 1 0 1 0 a e, powForm_comm 1 0 0 1 a e]

/-! ### The table of `(x² - y²)^t` -/

/-- The table of `(x - y)^t (x + y)^t = (x² - y²)^t`. -/
def sq (t : Nat) : Nat → Nat → Int := powForm 1 (-1) t (powForm 1 1 t oneTable)

theorem sq_succ_eq (t : Nat) : sq (t + 1) = mulForm 1 (-1) (mulForm 1 1 (sq t)) := by
  unfold sq
  simp only [powForm]
  rw [powForm_mulForm]

theorem sq_ss (t i j : Nat) : sq (t + 1) (i + 2) (j + 2) = sq t i (j + 2) - sq t (i + 2) j := by
  rw [sq_succ_eq]; simp only [mulForm]; grind

theorem sq_s0 (t i : Nat) : sq (t + 1) (i + 2) 0 = sq t i 0 := by
  rw [sq_succ_eq]; simp only [mulForm]; grind

theorem sq_s1 (t i : Nat) : sq (t + 1) (i + 2) 1 = sq t i 1 := by
  rw [sq_succ_eq]; simp only [mulForm]; grind

theorem sq_0s (t j : Nat) : sq (t + 1) 0 (j + 2) = -sq t 0 j := by
  rw [sq_succ_eq]; simp only [mulForm]; grind

theorem sq_1s (t j : Nat) : sq (t + 1) 1 (j + 2) = -sq t 1 j := by
  rw [sq_succ_eq]; simp only [mulForm]; grind

theorem sq_00 (t : Nat) : sq (t + 1) 0 0 = 0 := by
  rw [sq_succ_eq]; simp only [mulForm]

theorem sq_10 (t : Nat) : sq (t + 1) 1 0 = 0 := by
  rw [sq_succ_eq]; simp only [mulForm]; grind

theorem sq_01 (t : Nat) : sq (t + 1) 0 1 = 0 := by
  rw [sq_succ_eq]; simp only [mulForm]; grind

theorem sq_11 (t : Nat) : sq (t + 1) 1 1 = 0 := by
  rw [sq_succ_eq]; simp only [mulForm]; grind

theorem sq_zero (i j : Nat) : sq 0 i j = if i = 0 ∧ j = 0 then 1 else 0 := oneTable_apply i j

/-- Odd powers of `x` do not occur in `(x² - y²)^t`. -/
theorem sq_odd_x : ∀ (t u j : Nat), sq t (2 * u + 1) j = 0
  | 0, u, j => by rw [sq_zero]; split <;> omega
  | t + 1, 0, 0 => sq_10 t
  | t + 1, 0, 1 => sq_11 t
  | t + 1, 0, j + 2 => by
    show sq (t + 1) 1 (j + 2) = 0
    rw [sq_1s, show sq t 1 j = 0 from sq_odd_x t 0 j] <;> rfl
  | t + 1, u + 1, 0 => by
    rw [show 2 * (u + 1) + 1 = (2 * u + 1) + 2 by omega, sq_s0]; exact sq_odd_x t u 0
  | t + 1, u + 1, 1 => by
    rw [show 2 * (u + 1) + 1 = (2 * u + 1) + 2 by omega, sq_s1]; exact sq_odd_x t u 1
  | t + 1, u + 1, j + 2 => by
    rw [show 2 * (u + 1) + 1 = (2 * u + 1) + 2 by omega, sq_ss, sq_odd_x t u (j + 2),
      show sq t (2 * u + 1 + 2) j = 0 from sq_odd_x t (u + 1) j] <;> rfl

/-- Odd powers of `y` do not occur in `(x² - y²)^t`. -/
theorem sq_odd_y : ∀ (t i v : Nat), sq t i (2 * v + 1) = 0
  | 0, i, v => by rw [sq_zero]; split <;> omega
  | t + 1, 0, 0 => sq_01 t
  | t + 1, 1, 0 => sq_11 t
  | t + 1, i + 2, 0 => by
    show sq (t + 1) (i + 2) 1 = 0
    rw [sq_s1, show sq t i 1 = 0 from sq_odd_y t i 0]
  | t + 1, 0, v + 1 => by
    rw [show 2 * (v + 1) + 1 = (2 * v + 1) + 2 by omega, sq_0s, sq_odd_y t 0 v] <;> rfl
  | t + 1, 1, v + 1 => by
    rw [show 2 * (v + 1) + 1 = (2 * v + 1) + 2 by omega, sq_1s, sq_odd_y t 1 v] <;> rfl
  | t + 1, i + 2, v + 1 => by
    rw [show 2 * (v + 1) + 1 = (2 * v + 1) + 2 by omega, sq_ss,
      show sq t i (2 * v + 1 + 2) = 0 from sq_odd_y t i (v + 1), sq_odd_y t (i + 2) v] <;> rfl

/-- The coefficient of `x^(2u) y^(2v)` in `(x² - y²)^t`. -/
theorem sq_even : ∀ (t u v : Nat),
    sq t (2 * u) (2 * v) = if u + v = t then (-1) ^ v * (binom t u : Int) else 0
  | 0, u, v => by
    rw [sq_zero]
    split <;> split
    · obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 0 := by omega
      decide
    · omega
    · omega
    · rfl
  | t + 1, 0, 0 => by
    show sq (t + 1) 0 0 = _
    rw [sq_00]
    split
    · omega
    · rfl
  | t + 1, 0, v + 1 => by
    rw [show 2 * (v + 1) = 2 * v + 2 by omega]
    show sq (t + 1) 0 (2 * v + 2) = _
    rw [sq_0s, show sq t 0 (2 * v) = _ from sq_even t 0 v]
    by_cases h : v = t
    · subst h
      rw [if_pos (show 0 + v = v by omega), if_pos (show 0 + (v + 1) = v + 1 by omega),
        binom_zero_right, binom_zero_right, Int.pow_succ]
      grind
    · rw [if_neg (show ¬(0 + v = t) by omega), if_neg (show ¬(0 + (v + 1) = t + 1) by omega)]
      all_goals rfl
  | t + 1, u + 1, 0 => by
    rw [show 2 * (u + 1) = 2 * u + 2 by omega]
    show sq (t + 1) (2 * u + 2) 0 = _
    rw [sq_s0, show sq t (2 * u) 0 = _ from sq_even t u 0]
    by_cases h : u = t
    · subst h
      rw [if_pos (show u + 0 = u by omega), if_pos (show u + 1 + 0 = u + 1 by omega),
        binom_self, binom_self]
    · rw [if_neg (show ¬(u + 0 = t) by omega), if_neg (show ¬(u + 1 + 0 = t + 1) by omega)]
  | t + 1, u + 1, v + 1 => by
    rw [show 2 * (u + 1) = 2 * u + 2 by omega, show 2 * (v + 1) = 2 * v + 2 by omega, sq_ss,
      show sq t (2 * u) (2 * v + 2) = _ from sq_even t u (v + 1),
      show sq t (2 * u + 2) (2 * v) = _ from sq_even t (u + 1) v]
    by_cases h : u + v + 1 = t
    · rw [if_pos (show u + (v + 1) = t by omega), if_pos (show u + 1 + v = t by omega),
        if_pos (show u + 1 + (v + 1) = t + 1 by omega), binom_pascal_int, Int.pow_succ]
      grind
    · rw [if_neg (show ¬(u + (v + 1) = t) by omega), if_neg (show ¬(u + 1 + v = t) by omega),
        if_neg (show ¬(u + 1 + (v + 1) = t + 1) by omega)]
      all_goals rfl

end QueensPlacement4kPlus3
