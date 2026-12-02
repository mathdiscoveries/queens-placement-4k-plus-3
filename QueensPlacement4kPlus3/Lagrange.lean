/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QueensPlacement4kPlus3.Defs

/-!
# Lagrange weights and power moments of a finite node set

For a duplicate-free list `S` of `t + 1` integers, the Lagrange weight of a node `a ∈ S` is
`wt S a = 1 / ∏_{c ∈ S, c ≠ a} (a - c)`, and the power moments
`mom S p = ∑_{a ∈ S} a^p · wt S a` satisfy

* `mom S p = 0` for `p < t`,
* `mom S t = 1`,
* `mom S (t + 1) = ∑_{a ∈ S} a`.

These are the one-dimensional facts behind the coefficient formula on grids
(Lasoń 2010; Karasev–Petrov 2012) used in `Nullstellensatz.lean`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace QueensPlacement4kPlus3

/-! ### Rational sums over lists -/

/-- `lsum f l = ∑_{a ∈ l} f a`. -/
def lsum {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | a :: l => f a + lsum f l

@[simp] theorem lsum_nil {α : Type} (f : α → Rat) : lsum f [] = 0 := rfl

@[simp] theorem lsum_cons {α : Type} (f : α → Rat) (a : α) (l : List α) :
    lsum f (a :: l) = f a + lsum f l := rfl

theorem lsum_congr {α : Type} {f g : α → Rat} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    lsum f l = lsum g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [lsum_cons, lsum_cons, h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem lsum_eq_zero {α : Type} {f : α → Rat} {l : List α} (h : ∀ a ∈ l, f a = 0) :
    lsum f l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [lsum_cons, h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), Rat.add_zero]

theorem lsum_add2 {α : Type} (f g : α → Rat) (l : List α) :
    lsum (fun a => f a + g a) l = lsum f l + lsum g l := by
  induction l with
  | nil => simp only [lsum_nil, Rat.add_zero]
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_lin3 {α : Type} (c₁ c₂ c₃ : Rat) (f₁ f₂ f₃ : α → Rat) (l : List α) :
    lsum (fun a => c₁ * f₁ a + c₂ * f₂ a + c₃ * f₃ a) l =
      c₁ * lsum f₁ l + c₂ * lsum f₂ l + c₃ * lsum f₃ l := by
  induction l with
  | nil => simp only [lsum_nil, Rat.mul_zero, Rat.add_zero]
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_mul_left {α : Type} (c : Rat) (f : α → Rat) (l : List α) :
    lsum (fun a => c * f a) l = c * lsum f l := by
  induction l with
  | nil => simp only [lsum_nil, Rat.mul_zero]
  | cons a l ih => simp only [lsum_cons, ih, Rat.mul_add]

theorem lsum_mul_right {α : Type} (c : Rat) (f : α → Rat) (l : List α) :
    lsum (fun a => f a * c) l = lsum f l * c := by
  induction l with
  | nil => simp only [lsum_nil, Rat.zero_mul]
  | cons a l ih => simp only [lsum_cons, ih, Rat.add_mul]

/-- A sum over a duplicate-free list whose terms vanish away from `a₀ ∈ l` equals `f a₀`. -/
theorem lsum_single {α : Type} {f : α → Rat} {l : List α} {a₀ : α} (hl : l.Nodup)
    (ha : a₀ ∈ l) (h : ∀ a ∈ l, a ≠ a₀ → f a = 0) : lsum f l = f a₀ := by
  induction l with
  | nil => simp at ha
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [lsum_cons]
    by_cases hx : a = a₀
    · subst hx
      rw [lsum_eq_zero (fun b hb => h b (List.mem_cons_of_mem _ hb)
        (fun e => hl.1 (e ▸ hb))), Rat.add_zero]
    · have ha' : a₀ ∈ l := by
        rcases List.mem_cons.1 ha with e | e
        · exact absurd e.symm hx
        · exact e
      rw [h a (by simp) hx, ih hl.2 ha' (fun b hb => h b (List.mem_cons_of_mem _ hb)),
        Rat.zero_add]

/-- Removing one occurrence of `b` from the summation list. -/
theorem lsum_erase (f : Int → Rat) (l : List Int) (b : Int) (hb : b ∈ l) :
    lsum f l = f b + lsum f (l.erase b) := by
  induction l with
  | nil => simp at hb
  | cons c l ih =>
    by_cases hcb : c = b
    · subst hcb
      simp
    · have hb' : b ∈ l := by
        rcases List.mem_cons.1 hb with e | e
        · exact absurd e.symm hcb
        · exact e
      rw [List.erase_cons_tail (by simpa using hcb), lsum_cons, lsum_cons, ih hb']
      grind

/-- The sum of the entries of an integer list, as a rational. -/
theorem lsum_cast (l : List Int) : lsum (fun (a : Int) => (a : Rat)) l = ((l.sum : Int) : Rat) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [lsum_cons, ih, List.sum_cons, Rat.intCast_add]

/-! ### Lagrange weights -/

/-- `vprod a l = ∏_{c ∈ l} (a - c)`. -/
def vprod (a : Int) : List Int → Int
  | [] => 1
  | c :: l => (a - c) * vprod a l

theorem vprod_ne_zero (a : Int) (l : List Int) (h : a ∉ l) : vprod a l ≠ 0 := by
  induction l with
  | nil => simp [vprod]
  | cons c l ih =>
    simp only [List.mem_cons, not_or] at h
    have h1 : a ≠ c := h.1
    simp only [vprod]
    exact Int.mul_ne_zero (fun e => h1 (by omega)) (ih h.2)

theorem vprod_erase (a : Int) (l : List Int) (b : Int) (hb : b ∈ l) :
    vprod a l = (a - b) * vprod a (l.erase b) := by
  induction l with
  | nil => simp at hb
  | cons c l ih =>
    by_cases hcb : c = b
    · subst hcb
      simp [vprod]
    · have hb' : b ∈ l := by
        rcases List.mem_cons.1 hb with e | e
        · exact absurd e.symm hcb
        · exact e
      rw [List.erase_cons_tail (by simpa using hcb)]
      simp only [vprod]
      rw [ih hb']
      grind

/-- The Lagrange weight `1 / ∏_{c ∈ S, c ≠ a} (a - c)` of the node `a` of `S`. -/
def wt (S : List Int) (a : Int) : Rat := ((vprod a (S.erase a) : Int) : Rat)⁻¹

/-- The power moment `∑_{a ∈ S} a^p · wt S a`. -/
def mom (S : List Int) (p : Nat) : Rat := lsum (fun (a : Int) => (a : Rat) ^ p * wt S a) S

theorem rat_mul_inv_cancel_left (x y : Rat) (hx : x ≠ 0) : x * (x * y)⁻¹ = y⁻¹ := by
  rw [Rat.inv_mul_rev, ← Rat.mul_assoc, Rat.mul_comm x, Rat.mul_assoc, Rat.mul_inv_cancel x hx,
    Rat.mul_one]

theorem intCast_ne_zero {a : Int} (h : a ≠ 0) : (a : Rat) ≠ 0 :=
  fun e => h (Rat.intCast_eq_zero_iff.1 e)

theorem rat_inv_ne_zero {x : Rat} (hx : x ≠ 0) : x⁻¹ ≠ 0 := by
  intro h
  have := Rat.mul_inv_cancel x hx
  rw [h, Rat.mul_zero] at this
  exact absurd this (by decide)

theorem wt_ne_zero {S : List Int} (hS : S.Nodup) {a : Int} (ha : a ∈ S) : wt S a ≠ 0 := by
  unfold wt
  apply rat_inv_ne_zero
  apply intCast_ne_zero
  apply vprod_ne_zero
  intro h
  exact ((List.Nodup.mem_erase_iff hS).1 h).1 rfl

theorem wt_erase {S : List Int} {a b : Int} (hb : b ∈ S) (hab : a ≠ b) :
    ((a - b : Int) : Rat) * wt S a = wt (S.erase b) a := by
  have hb' : b ∈ S.erase a := (List.mem_erase_of_ne (Ne.symm hab)).2 hb
  unfold wt
  rw [vprod_erase a (S.erase a) b hb', List.erase_comm, Rat.intCast_mul]
  exact rat_mul_inv_cancel_left _ _ (intCast_ne_zero (by omega))

theorem rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  have h := Rat.mul_inv_cancel (1 : Rat) (by decide)
  rwa [Rat.one_mul] at h

/-- Peeling one node: `mom S (p + 1) = b · mom S p + mom (S.erase b) p` for `b ∈ S`. -/
theorem mom_succ {S : List Int} {b : Int} (hS : S.Nodup) (hb : b ∈ S) (p : Nat) :
    mom S (p + 1) = (b : Rat) * mom S p + mom (S.erase b) p := by
  have key : ∀ a ∈ S, (a : Rat) ^ (p + 1) * wt S a =
      (b : Rat) * ((a : Rat) ^ p * wt S a) + (a : Rat) ^ p * (((a - b : Int) : Rat) * wt S a) := by
    intro a _
    rw [Rat.intCast_sub, Rat.pow_succ]
    grind
  unfold mom
  rw [lsum_congr key, lsum_add2, lsum_mul_left (b : Rat) (fun (a : Int) => (a : Rat) ^ p * wt S a),
    lsum_erase (fun (a : Int) => (a : Rat) ^ p * (((a - b : Int) : Rat) * wt S a)) S b hb]
  have h0 : (b : Rat) ^ p * (((b - b : Int) : Rat) * wt S b) = 0 := by
    rw [Int.sub_self, Rat.intCast_zero, Rat.zero_mul, Rat.mul_zero]
  rw [h0, Rat.zero_add]
  congr 1
  apply lsum_congr
  intro a ha
  have hab := (List.Nodup.mem_erase_iff hS).1 ha
  rw [wt_erase hb hab.1]

/-- The moments of a node set of size `t + 1`. -/
theorem mom_spec (t : Nat) : ∀ S : List Int, S.Nodup → S.length = t + 1 →
    (∀ p, p < t → mom S p = 0) ∧ mom S t = 1 ∧
      mom S (t + 1) = lsum (fun (a : Int) => (a : Rat)) S := by
  induction t with
  | zero =>
    intro S _ hlen
    cases S with
    | nil => simp at hlen
    | cons s S' =>
      cases S' with
      | cons _ _ => simp at hlen
      | nil =>
        refine ⟨fun p hp => absurd hp (Nat.not_lt_zero _), ?_, ?_⟩
        · simp only [mom, wt, lsum_cons, lsum_nil, List.erase_cons_head, vprod, Rat.intCast_one,
            rat_inv_one, Rat.pow_zero, Rat.one_mul, Rat.add_zero]
        · simp only [mom, wt, lsum_cons, lsum_nil, List.erase_cons_head, vprod, Rat.intCast_one,
            rat_inv_one, Rat.mul_one, Rat.add_zero, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
  | succ t ih =>
    intro S hS hlen
    cases S with
    | nil => simp at hlen
    | cons s S' =>
      cases S' with
      | nil => simp at hlen
      | cons u S'' =>
        simp only [List.length_cons] at hlen
        have hS1 := List.nodup_cons.1 hS
        have hS2 := List.nodup_cons.1 hS1.2
        have hsu : s ≠ u := by
          intro e
          apply hS1.1
          rw [e]
          simp
        have hsS : s ∉ S'' := fun h => hS1.1 (List.mem_cons_of_mem _ h)
        have hs'' : (s :: S'').Nodup := List.nodup_cons.2 ⟨hsS, hS2.2⟩
        obtain ⟨h1a, h1b, h1c⟩ := ih (u :: S'') hS1.2 (by simp only [List.length_cons]; omega)
        obtain ⟨h2a, h2b, _⟩ := ih (s :: S'') hs'' (by simp only [List.length_cons]; omega)
        have e1 : (s :: u :: S'').erase s = u :: S'' := List.erase_cons_head s _
        have e2 : (s :: u :: S'').erase u = s :: S'' := by
          rw [List.erase_cons_tail (by simpa using hsu), List.erase_cons_head]
        have m1 := mom_succ hS (b := s) (by simp) 0
        have m2 := mom_succ hS (b := u) (by simp) 0
        rw [e1] at m1
        rw [e2] at m2
        have hz0 : mom (u :: S'') 0 = mom (s :: S'') 0 := by
          rcases Nat.eq_zero_or_pos t with ht | ht
          · subst ht
            rw [h1b, h2b]
          · rw [h1a 0 ht, h2a 0 ht]
        have hZ : mom (s :: u :: S'') 0 = 0 := by
          have h3 : ((s - u : Int) : Rat) * mom (s :: u :: S'') 0 = 0 := by
            rw [Rat.intCast_sub]
            grind
          rcases Rat.mul_eq_zero.1 h3 with h4 | h4
          · exact absurd (Rat.intCast_eq_zero_iff.1 h4) (by omega)
          · exact h4
        have hlt : ∀ p, p < t + 1 → mom (s :: u :: S'') p = 0 := by
          intro p
          induction p with
          | zero => intro _; exact hZ
          | succ p ihp =>
            intro hp
            rw [mom_succ hS (b := s) (by simp) p, e1, ihp (by omega), h1a p (by omega),
              Rat.mul_zero, Rat.add_zero]
        have htop : mom (s :: u :: S'') (t + 1) = 1 := by
          rw [mom_succ hS (b := s) (by simp) t, e1, hlt t (by omega), h1b, Rat.mul_zero,
            Rat.zero_add]
        refine ⟨hlt, htop, ?_⟩
        rw [mom_succ hS (b := s) (by simp) (t + 1), e1, htop, h1c, Rat.mul_one]
        simp only [lsum_cons]

end QueensPlacement4kPlus3
