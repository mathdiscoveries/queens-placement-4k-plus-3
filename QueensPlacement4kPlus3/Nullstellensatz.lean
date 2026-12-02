/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QueensPlacement4kPlus3.Lagrange
public import QueensPlacement4kPlus3.Tables

/-!
# The coefficient formula on grids, for products of lines

For duplicate-free node lists `S1`, `S2` of sizes `t1 + 1`, `t2 + 1`, the grid functional
`phi S1 S2 F = ∑_{a ∈ S1} ∑_{b ∈ S2} wt S1 a · wt S2 b · F a b` reads off coefficients of a
polynomial (Lasoń 2010; Karasev–Petrov 2012). We prove it for products of lines
`f = ∏ (key d p - c)` by peeling one node at a time:

* `phi_exact`: if `f` has at most `t1 + t2` factors, `phi S1 S2 f` is the coefficient of
  `x^t1 y^t2` in the top form of `f` (and `0` if there are fewer factors);
* `phi_first`: with `t1 + t2 + 1` factors, the formula picks up the next homogeneous layer
  (`subTable`) and the node sums.

This is the Combinatorial Nullstellensatz in the coefficient form used by the source.

Generated and checked by AI systems.
-/

@[expose] public section

namespace QueensPlacement4kPlus3

/-! ### The grid functional -/

/-- `phi S1 S2 F = ∑_{a ∈ S1} ∑_{b ∈ S2} wt S1 a · wt S2 b · F a b`. -/
def phi (S1 S2 : List Int) (F : Int → Int → Rat) : Rat :=
  lsum (fun a => wt S1 a * lsum (fun b => wt S2 b * F a b) S2) S1

theorem phi_nil_left (S2 : List Int) (F : Int → Int → Rat) : phi [] S2 F = 0 := rfl

theorem phi_nil_right (S1 : List Int) (F : Int → Int → Rat) : phi S1 [] F = 0 := by
  unfold phi
  apply lsum_eq_zero
  intro a _
  simp only [lsum_nil, Rat.mul_zero]

theorem phi_congr {S1 S2 : List Int} {F G : Int → Int → Rat}
    (h : ∀ a ∈ S1, ∀ b ∈ S2, F a b = G a b) : phi S1 S2 F = phi S1 S2 G := by
  unfold phi
  apply lsum_congr
  intro a ha
  congr 1
  apply lsum_congr
  intro b hb
  rw [h a ha b hb]

theorem phi_vanish {S1 S2 : List Int} {F : Int → Int → Rat}
    (h : ∀ a ∈ S1, ∀ b ∈ S2, F a b = 0) : phi S1 S2 F = 0 := by
  unfold phi
  apply lsum_eq_zero
  intro a ha
  have e : lsum (fun b => wt S2 b * F a b) S2 = 0 :=
    lsum_eq_zero (fun b hb => by rw [h a ha b hb, Rat.mul_zero])
  rw [e, Rat.mul_zero]

/-- If `F` vanishes on the grid except at `(x0, y0)`, then `phi` is one term. -/
theorem phi_single {S1 S2 : List Int} {F : Int → Int → Rat} (h1 : S1.Nodup) (h2 : S2.Nodup)
    {x0 y0 : Int} (hx : x0 ∈ S1) (hy : y0 ∈ S2)
    (h : ∀ a ∈ S1, ∀ b ∈ S2, (a, b) ≠ (x0, y0) → F a b = 0) :
    phi S1 S2 F = wt S1 x0 * (wt S2 y0 * F x0 y0) := by
  unfold phi
  have inner : ∀ a ∈ S1, a ≠ x0 → lsum (fun b => wt S2 b * F a b) S2 = 0 := by
    intro a ha hne
    exact lsum_eq_zero (fun b hb => by
      rw [h a ha b hb (fun e => hne (congrArg Prod.fst e)), Rat.mul_zero])
  rw [lsum_single (f := fun a => wt S1 a * lsum (fun b => wt S2 b * F a b) S2) h1 hx
    (fun a ha hne => by rw [inner a ha hne, Rat.mul_zero])]
  congr 1
  exact lsum_single h2 hy (fun b hb hne => by
    rw [h x0 hx b hb (fun e => hne (congrArg Prod.snd e)), Rat.mul_zero])

theorem phi_lin3 (S1 S2 : List Int) (c1 c2 c3 : Rat) (F1 F2 F3 : Int → Int → Rat) :
    phi S1 S2 (fun x y => c1 * F1 x y + c2 * F2 x y + c3 * F3 x y) =
      c1 * phi S1 S2 F1 + c2 * phi S1 S2 F2 + c3 * phi S1 S2 F3 := by
  unfold phi
  have inner : ∀ a, lsum (fun b => wt S2 b * (c1 * F1 a b + c2 * F2 a b + c3 * F3 a b)) S2 =
      c1 * lsum (fun b => wt S2 b * F1 a b) S2 + c2 * lsum (fun b => wt S2 b * F2 a b) S2 +
        c3 * lsum (fun b => wt S2 b * F3 a b) S2 := by
    intro a
    rw [← lsum_lin3]
    apply lsum_congr
    intro b _
    grind
  simp only [inner]
  rw [← lsum_lin3]
  apply lsum_congr
  intro a _
  grind

theorem lsum_peel {S : List Int} (hS : S.Nodup) {s : Int} (hs : s ∈ S) (g : Int → Rat) :
    lsum (fun a => wt S a * (((a - s : Int) : Rat) * g a)) S =
      lsum (fun a => wt (S.erase s) a * g a) (S.erase s) := by
  rw [lsum_erase _ S s hs]
  simp only [Int.sub_self, Rat.intCast_zero, Rat.zero_mul, Rat.mul_zero, Rat.zero_add]
  apply lsum_congr
  intro a ha
  have hab := (List.Nodup.mem_erase_iff hS).1 ha
  rw [← wt_erase hs hab.1]
  grind

/-- Peeling a node in `x`: `(x - s) F` on `S1 × S2` is `F` on `(S1 - s) × S2`. -/
theorem phi_peel_x {S1 : List Int} (S2 : List Int) (hS : S1.Nodup) {s : Int} (hs : s ∈ S1)
    (F : Int → Int → Rat) :
    phi S1 S2 (fun x y => ((x - s : Int) : Rat) * F x y) = phi (S1.erase s) S2 F := by
  unfold phi
  have inner : ∀ a, lsum (fun b => wt S2 b * (((a - s : Int) : Rat) * F a b)) S2 =
      ((a - s : Int) : Rat) * lsum (fun b => wt S2 b * F a b) S2 := by
    intro a
    rw [← lsum_mul_left]
    apply lsum_congr
    intro b _
    grind
  simp only [inner]
  exact lsum_peel hS hs (fun a => lsum (fun b => wt S2 b * F a b) S2)

/-- Peeling a node in `y`: `(y - u) F` on `S1 × S2` is `F` on `S1 × (S2 - u)`. -/
theorem phi_peel_y (S1 : List Int) {S2 : List Int} (hS : S2.Nodup) {u : Int} (hu : u ∈ S2)
    (F : Int → Int → Rat) :
    phi S1 S2 (fun x y => ((y - u : Int) : Rat) * F x y) = phi S1 (S2.erase u) F := by
  unfold phi
  apply lsum_congr
  intro a _
  congr 1
  exact lsum_peel hS hu (fun b => F a b)

theorem phi_one (S1 S2 : List Int) : phi S1 S2 (fun _ _ => 1) = mom S1 0 * mom S2 0 := by
  unfold phi mom
  simp only [Rat.pow_zero, Rat.one_mul, Rat.mul_one]
  exact lsum_mul_right _ _ _

/-! ### Products of lines -/

/-- The coefficient of `x` in the linear form `key d`. -/
def Dir.cx : Dir → Int
  | .col => 1
  | .row => 0
  | .diag => 1
  | .anti => 1

/-- The coefficient of `y` in the linear form `key d`. -/
def Dir.cy : Dir → Int
  | .col => 0
  | .row => 1
  | .diag => -1
  | .anti => 1

theorem Dir.key_eq (d : Dir) (p : Square) : d.key p = d.cx * p.1 + d.cy * p.2 := by
  cases d <;> simp only [Dir.key, Dir.cx, Dir.cy] <;> omega

/-- The product `∏_{(d, c) ∈ ls} (key d p - c)`. -/
def lineProd : List (Dir × Int) → Square → Int
  | [], _ => 1
  | l :: ls, p => (l.1.key p - l.2) * lineProd ls p

/-- `lineProd` as a rational function of two integer arguments. -/
def lp (ls : List (Dir × Int)) (x y : Int) : Rat := ((lineProd ls (x, y) : Int) : Rat)

/-- The table of the top homogeneous form of `lineProd ls`. -/
def topTable : List (Dir × Int) → Nat → Nat → Int
  | [] => oneTable
  | l :: ls => mulForm l.1.cx l.1.cy (topTable ls)

/-- The table of the homogeneous form one degree below the top of `lineProd ls`. -/
def subTable : List (Dir × Int) → Nat → Nat → Int
  | [] => fun _ _ => 0
  | l :: ls => fun i j => mulForm l.1.cx l.1.cy (subTable ls) i j - l.2 * topTable ls i j

theorem lineProd_eq_zero {ls : List (Dir × Int)} {p : Square}
    (h : ∃ l ∈ ls, l.1.key p = l.2) : lineProd ls p = 0 := by
  induction ls with
  | nil => obtain ⟨l, hl, _⟩ := h; simp at hl
  | cons l ls ih =>
    obtain ⟨l', hl', he⟩ := h
    simp only [lineProd]
    rcases List.mem_cons.1 hl' with e | e
    · subst e
      rw [he, Int.sub_self, Int.zero_mul]
    · rw [ih ⟨l', e, he⟩, Int.mul_zero]

theorem lineProd_ne_zero {ls : List (Dir × Int)} {p : Square}
    (h : ∀ l ∈ ls, l.1.key p ≠ l.2) : lineProd ls p ≠ 0 := by
  induction ls with
  | nil => simp [lineProd]
  | cons l ls ih =>
    simp only [lineProd]
    exact Int.mul_ne_zero (fun e => h l (by simp) (by omega))
      (ih (fun l' hl' => h l' (List.mem_cons_of_mem _ hl')))

/-- One peeling step for a product of lines, at nodes `s ∈ S1`, `u ∈ S2`. -/
theorem phi_cons (l : Dir × Int) (ls : List (Dir × Int)) {S1 S2 : List Int} (h1 : S1.Nodup)
    (h2 : S2.Nodup) {s u : Int} (hs : s ∈ S1) (hu : u ∈ S2) :
    phi S1 S2 (lp (l :: ls)) =
      (l.1.cx : Rat) * phi (S1.erase s) S2 (lp ls) +
        (l.1.cy : Rat) * phi S1 (S2.erase u) (lp ls) +
        ((l.1.key (s, u) - l.2 : Int) : Rat) * phi S1 S2 (lp ls) := by
  rw [← phi_peel_x S2 h1 hs, ← phi_peel_y S1 h2 hu, ← phi_lin3]
  apply phi_congr
  intro a _ b _
  simp only [lp, lineProd, Dir.key_eq, Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_add]
  grind

theorem erase_single {S : List Int} {s : Int} (hl : S.length = 0 + 1) (hs : s ∈ S) :
    S.erase s = [] := by
  have := List.length_erase_of_mem hs
  apply List.eq_nil_of_length_eq_zero
  omega

theorem exists_mem_of_length {S : List Int} {t : Nat} (hl : S.length = t + 1) :
    ∃ s, s ∈ S := by
  cases S with
  | nil => simp at hl
  | cons s _ => exact ⟨s, by simp⟩

/-- The coefficient formula at exact degree: a product of at most `t1 + t2` lines. -/
theorem phi_exact : ∀ (ls : List (Dir × Int)) (S1 S2 : List Int) (t1 t2 : Nat),
    S1.Nodup → S2.Nodup → S1.length = t1 + 1 → S2.length = t2 + 1 → ls.length ≤ t1 + t2 →
    phi S1 S2 (lp ls) = if ls.length = t1 + t2 then ((topTable ls t1 t2 : Int) : Rat) else 0
  | [], S1, S2, t1, t2, h1, h2, hl1, hl2, _ => by
    have e : phi S1 S2 (lp []) = mom S1 0 * mom S2 0 := by
      rw [← phi_one]
      apply phi_congr
      intro a _ b _
      simp only [lp, lineProd, Rat.intCast_one]
    rw [e]
    obtain ⟨a1, b1, _⟩ := mom_spec t1 S1 h1 hl1
    obtain ⟨a2, b2, _⟩ := mom_spec t2 S2 h2 hl2
    by_cases ht : t1 = 0 ∧ t2 = 0
    · obtain ⟨rfl, rfl⟩ := ht
      rw [b1, b2, if_pos (show ([] : List (Dir × Int)).length = 0 + 0 from rfl)]
      simp only [topTable, oneTable, Rat.intCast_one, Rat.mul_one]
    · rw [if_neg (show ¬(([] : List (Dir × Int)).length = t1 + t2) by
        simp only [List.length_nil]; omega)]
      rcases Nat.eq_zero_or_pos t1 with ht1 | ht1
      · rw [a2 0 (by omega), Rat.mul_zero]
      · rw [a1 0 ht1, Rat.zero_mul]
  | l :: ls, S1, S2, t1, t2, h1, h2, hl1, hl2, hle => by
    obtain ⟨s, hs⟩ := exists_mem_of_length hl1
    obtain ⟨u, hu⟩ := exists_mem_of_length hl2
    simp only [List.length_cons] at hle ⊢
    rw [phi_cons l ls h1 h2 hs hu, phi_exact ls S1 S2 t1 t2 h1 h2 hl1 hl2 (by omega),
      if_neg (show ¬(ls.length = t1 + t2) by omega), Rat.mul_zero, Rat.add_zero]
    have hx : ∀ i, t1 = i + 1 → phi (S1.erase s) S2 (lp ls) =
        if ls.length = i + t2 then ((topTable ls i t2 : Int) : Rat) else 0 := by
      intro i hi
      exact phi_exact ls (S1.erase s) S2 i t2 (h1.erase s) h2
        (by have := List.length_erase_of_mem hs; omega) hl2 (by omega)
    have hy : ∀ j, t2 = j + 1 → phi S1 (S2.erase u) (lp ls) =
        if ls.length = t1 + j then ((topTable ls t1 j : Int) : Rat) else 0 := by
      intro j hj
      exact phi_exact ls S1 (S2.erase u) t1 j h1 (h2.erase u) hl1
        (by have := List.length_erase_of_mem hu; omega) (by omega)
    rcases t1 with _ | i <;> rcases t2 with _ | j
    · omega
    · rw [erase_single hl1 hs, phi_nil_left, hy j rfl]
      simp only [topTable, mulForm]
      split <;> split <;> (try omega) <;>
        simp only [Rat.intCast_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
    · rw [erase_single hl2 hu, phi_nil_right, hx i rfl]
      simp only [topTable, mulForm]
      split <;> split <;> (try omega) <;>
        simp only [Rat.intCast_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
    · rw [hx i rfl, hy j rfl]
      simp only [topTable, mulForm]
      split <;> split <;> split <;> (try omega) <;>
        simp only [Rat.intCast_add, Rat.intCast_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero]

/-- The coefficient formula one degree above: a product of `t1 + t2 + 1` lines. -/
theorem phi_first : ∀ (ls : List (Dir × Int)) (S1 S2 : List Int) (t1 t2 : Nat),
    S1.Nodup → S2.Nodup → S1.length = t1 + 1 → S2.length = t2 + 1 →
    ls.length = t1 + t2 + 1 →
    phi S1 S2 (lp ls) = ((subTable ls t1 t2 : Int) : Rat) +
      lsum (fun (a : Int) => (a : Rat)) S1 * ((topTable ls (t1 + 1) t2 : Int) : Rat) +
      lsum (fun (b : Int) => (b : Rat)) S2 * ((topTable ls t1 (t2 + 1) : Int) : Rat)
  | [], _, _, _, _, _, _, _, _, hl => by simp at hl
  | l :: ls, S1, S2, t1, t2, h1, h2, hl1, hl2, hlen => by
    obtain ⟨s, hs⟩ := exists_mem_of_length hl1
    obtain ⟨u, hu⟩ := exists_mem_of_length hl2
    simp only [List.length_cons] at hlen
    have hsum1 := lsum_erase (fun (a : Int) => (a : Rat)) S1 s hs
    have hsum2 := lsum_erase (fun (a : Int) => (a : Rat)) S2 u hu
    rw [phi_cons l ls h1 h2 hs hu, phi_exact ls S1 S2 t1 t2 h1 h2 hl1 hl2 (by omega),
      if_pos (show ls.length = t1 + t2 by omega)]
    rcases t1 with _ | i <;> rcases t2 with _ | j
    · rw [hsum1, hsum2, erase_single hl1 hs, erase_single hl2 hu, phi_nil_left,
        phi_nil_right]
      simp only [subTable, topTable, mulForm, Dir.key_eq, lsum_nil, Rat.intCast_add,
        Rat.intCast_sub, Rat.intCast_mul]
      grind
    · have hy := phi_first ls S1 (S2.erase u) 0 j h1 (h2.erase u) hl1
        (by have := List.length_erase_of_mem hu; omega) (by omega)
      rw [hy, hsum1, hsum2, erase_single hl1 hs, phi_nil_left]
      simp only [subTable, topTable, mulForm, Dir.key_eq, lsum_nil, Rat.intCast_add,
        Rat.intCast_sub, Rat.intCast_mul]
      grind
    · have hx := phi_first ls (S1.erase s) S2 i 0 (h1.erase s) h2
        (by have := List.length_erase_of_mem hs; omega) hl2 (by omega)
      rw [hx, hsum1, hsum2, erase_single hl2 hu, phi_nil_right]
      simp only [subTable, topTable, mulForm, Dir.key_eq, lsum_nil, Rat.intCast_add,
        Rat.intCast_sub, Rat.intCast_mul]
      grind
    · have hx := phi_first ls (S1.erase s) S2 i (j + 1) (h1.erase s) h2
        (by have := List.length_erase_of_mem hs; omega) hl2 (by omega)
      have hy := phi_first ls S1 (S2.erase u) (i + 1) j h1 (h2.erase u) hl1
        (by have := List.length_erase_of_mem hu; omega) (by omega)
      rw [hx, hy, hsum1, hsum2]
      simp only [subTable, topTable, mulForm, Dir.key_eq, Rat.intCast_add,
        Rat.intCast_sub, Rat.intCast_mul]
      grind

/-! ### Top forms from direction counts -/

/-- Number of lines of direction `d` in a list of lines. -/
def dirCount (ls : List (Dir × Int)) (d : Dir) : Nat := ls.countP (fun l => l.1 == d)

theorem dirCount_cons (l : Dir × Int) (ls : List (Dir × Int)) (d : Dir) :
    dirCount (l :: ls) d = dirCount ls d + if l.1 = d then 1 else 0 := by
  simp [dirCount, List.countP_cons]

/-- The top form of a product of lines depends only on how many lines have each direction. -/
theorem topTable_eq : ∀ ls : List (Dir × Int), topTable ls =
    small (dirCount ls .col) (dirCount ls .row) (dirCount ls .diag) (dirCount ls .anti) oneTable
  | [] => rfl
  | (d, c) :: ls => by
    rw [show topTable ((d, c) :: ls) = mulForm d.cx d.cy (topTable ls) from rfl, topTable_eq ls]
    cases d <;>
      simp [dirCount_cons, Dir.cx, Dir.cy, small_succ_a, small_succ_b, small_succ_c,
        small_succ_d]

end QueensPlacement4kPlus3
