/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QueensPlacement4kPlus3.Covers

/-!
# The bounding box of a diagonal cover

Let `2k + 1` diagonals `x - y = g` (`g ∈ G`) and `2k + 1` antidiagonals `x + y = e` (`e ∈ D`)
cover a `(2k+2) × (2k+2)` grid `Uc × Ur` with bounding box `[a, b] × [a', b']`. Then

* the box is a square (`b - a = b' - a'`), by pigeonhole on its two extreme columns or rows;
* its `8k + 4` boundary points are matched in pairs: every line holds exactly two of them and
  every boundary point lies on exactly one line;
* the corner lines `x - y = a - a'` and `x + y = a + b'` are among the lines;
* the coordinate sums are `ΣUc = (k+1)(a+b)` and `ΣUr = (k+1)(a'+b')`, i.e. the interior
  columns and rows sum to `k` times the box side, measured from the box corner.

This is the companion (iii) of the source; it holds for every diagonal cover of a
`(2k+2) × (2k+2)` grid.

Generated and checked by AI systems.
-/

@[expose] public section

namespace QueensPlacement4kPlus3

/-! ### List helpers -/

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l1, l2, hn, hs => by
    rw [List.nodup_cons] at hn
    have ha : a ∈ l2 := hs a (by simp)
    have h' : ∀ x ∈ l1, x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (show x ≠ a from fun e => hn.1 (e ▸ hx))).2 (hs x (List.mem_cons_of_mem _ hx))
    have h1 := length_le_of_nodup_subset hn.2 h'
    rw [List.length_erase_of_mem ha] at h1
    have h2 : 0 < l2.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem nodup_map_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hf, hn => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy)) hn.2⟩
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    have := hf b (List.mem_cons_of_mem _ hb) a (by simp) he
    exact hn.1 (this ▸ hb)

/-- `nsum f l = ∑_{x ∈ l} f x` (natural numbers). -/
def nsum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a + nsum f l

/-- `isum f l = ∑_{x ∈ l} f x` (integers). -/
def isum {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | a :: l => f a + isum f l

theorem nsum_zero {α : Type} : ∀ l : List α, nsum (fun _ => 0) l = 0
  | [] => rfl
  | _ :: l => by simp only [nsum, nsum_zero l]

theorem nsum_add {α : Type} (f g : α → Nat) :
    ∀ l : List α, nsum (fun x => f x + g x) l = nsum f l + nsum g l
  | [] => rfl
  | a :: l => by simp only [nsum, nsum_add f g l]; omega

theorem nsum_ite {α : Type} (p : α → Bool) :
    ∀ l : List α, nsum (fun x => if p x then 1 else 0) l = l.countP p
  | [] => rfl
  | a :: l => by
    simp only [nsum, nsum_ite p l, List.countP_cons]
    exact Nat.add_comm _ _

theorem nsum_le_mul {α : Type} (f : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ c) → nsum f l ≤ c * l.length
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    have h1 := nsum_le_mul f c l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h2 := h a (by simp)
    simp only [nsum, List.length_cons, Nat.mul_succ]
    omega

theorem mul_le_nsum {α : Type} (f : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ x ∈ l, c ≤ f x) → c * l.length ≤ nsum f l
  | [], _ => by simp [nsum]
  | a :: l, h => by
    have h1 := mul_le_nsum f c l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h2 := h a (by simp)
    simp only [nsum, List.length_cons, Nat.mul_succ]
    omega

theorem nsum_eq_of_le {α : Type} (f : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ c) → c * l.length ≤ nsum f l → ∀ x ∈ l, f x = c
  | [], _, _, x, hx => by simp at hx
  | a :: l, h, hs, x, hx => by
    have h1 := nsum_le_mul f c l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have h2 := h a (by simp)
    simp only [nsum, List.length_cons, Nat.mul_succ] at hs
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact nsum_eq_of_le f c l (fun y hy => h y (List.mem_cons_of_mem _ hy)) (by omega) x hx

theorem nsum_eq_of_ge {α : Type} (f : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ x ∈ l, c ≤ f x) → nsum f l ≤ c * l.length → ∀ x ∈ l, f x = c
  | [], _, _, x, hx => by simp at hx
  | a :: l, h, hs, x, hx => by
    have h1 := mul_le_nsum f c l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have h2 := h a (by simp)
    simp only [nsum, List.length_cons, Nat.mul_succ] at hs
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact nsum_eq_of_ge f c l (fun y hy => h y (List.mem_cons_of_mem _ hy)) (by omega) x hx

/-- Double counting of incidences. -/
theorem nsum_countP_swap {α β : Type} (R : α → β → Bool) :
    ∀ (X : List α) (Y : List β),
      nsum (fun x => Y.countP (R x)) X = nsum (fun y => X.countP (fun x => R x y)) Y
  | [], Y => by simp only [nsum, List.countP_nil]; exact (nsum_zero Y).symm
  | x :: X, Y => by
    simp only [nsum, List.countP_cons]
    rw [nsum_add, nsum_ite, nsum_countP_swap R X Y]
    exact Nat.add_comm _ _

theorem isum_zero {α : Type} : ∀ l : List α, isum (fun _ => (0 : Int)) l = 0
  | [] => rfl
  | _ :: l => by simp only [isum, isum_zero l, Int.add_zero]

theorem isum_const {α : Type} (c : Int) : ∀ l : List α, isum (fun _ => c) l = (l.length : Int) * c
  | [] => by simp [isum]
  | _ :: l => by
    simp only [isum, isum_const c l, List.length_cons]
    push_cast
    rw [Int.add_mul, Int.one_mul]
    exact Int.add_comm _ _

theorem isum_ite_filter {α : Type} (p : α → Bool) (f : α → Int) :
    ∀ l : List α, isum (fun x => if p x then f x else 0) l = isum f (l.filter p)
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons]
    by_cases h : p a <;> simp [isum, h, isum_ite_filter p f l]

theorem nsum_congr {α : Type} {f g : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → nsum f l = nsum g l
  | [], _ => rfl
  | a :: l, h => by
    simp only [nsum]
    rw [h a (by simp), nsum_congr (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem nsum_const {α : Type} (c : Nat) : ∀ l : List α, nsum (fun _ => c) l = c * l.length
  | [] => rfl
  | _ :: l => by simp only [nsum, nsum_const c l, List.length_cons, Nat.mul_succ]; omega

theorem nsum_ite_mul {α : Type} (p : α → Bool) (c : Nat) :
    ∀ l : List α, nsum (fun x => if p x then c else 0) l = c * l.countP p
  | [] => rfl
  | a :: l => by
    simp only [nsum, nsum_ite_mul p c l, List.countP_cons]
    by_cases h : p a
    · rw [if_pos h, if_pos h, Nat.mul_succ]; omega
    · simp [h]

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) : (l.filter p).Nodup :=
  List.Pairwise.filter p h

theorem isum_append {α : Type} (f : α → Int) :
    ∀ l1 l2 : List α, isum f (l1 ++ l2) = isum f l1 + isum f l2
  | [], _ => by simp [isum]
  | a :: l, l2 => by simp only [List.cons_append, isum, isum_append f l l2]; omega

theorem isum_map {α β : Type} (f : β → Int) (g : α → β) :
    ∀ l : List α, isum f (l.map g) = isum (fun x => f (g x)) l
  | [] => rfl
  | a :: l => by simp only [List.map_cons, isum, isum_map f g l]

theorem isum_congr {α : Type} {f g : α → Int} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → isum f l = isum g l
  | [], _ => rfl
  | a :: l, h => by
    simp only [isum]
    rw [h a (by simp), isum_congr (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem isum_add {α : Type} (f g : α → Int) :
    ∀ l : List α, isum (fun x => f x + g x) l = isum f l + isum g l
  | [] => rfl
  | a :: l => by simp only [isum, isum_add f g l]; omega

theorem isum_ite {α : Type} (p : α → Bool) (c : Int) :
    ∀ l : List α, isum (fun x => if p x then c else 0) l = c * (l.countP p : Int)
  | [] => by simp [isum]
  | a :: l => by
    simp only [isum, isum_ite p c l, List.countP_cons]
    by_cases h : p a <;> simp [h, Int.mul_add] <;> omega

theorem isum_id : ∀ l : List Int, isum (fun x => x) l = l.sum
  | [] => rfl
  | a :: l => by simp only [isum, isum_id l, List.sum_cons]

/-- Double counting of weighted incidences. -/
theorem isum_countP_swap {α β : Type} (R : α → β → Bool) (w : α → Int) :
    ∀ (X : List α) (Y : List β),
      isum (fun x => w x * (Y.countP (R x) : Int)) X =
        isum (fun y => isum w (X.filter (fun x => R x y))) Y
  | [], Y => by
    simp only [isum, List.filter_nil]
    exact (isum_zero Y).symm
  | x :: X, Y => by
    simp only [isum]
    have e : ∀ y, isum w ((x :: X).filter (fun x => R x y)) =
        (if R x y then w x else 0) + isum w (X.filter (fun x => R x y)) := by
      intro y
      rw [List.filter_cons]
      by_cases h : R x y <;> simp [h, isum]
    rw [isum_congr (fun y _ => e y), isum_add, isum_ite, isum_countP_swap R w X Y]

theorem isum_pair {α : Type} (w : α → Int) {u v : α} :
    ∀ (L : List α), L.Nodup → L.length = 2 → (∀ x ∈ L, x = u ∨ x = v) → isum w L = w u + w v
  | [x1, x2], hn, _, hm => by
    have h12 : x1 ≠ x2 := by
      intro e
      rw [e] at hn
      simp at hn
    rcases hm x1 (by simp) with rfl | rfl <;> rcases hm x2 (by simp) with rfl | rfl
    · exact absurd rfl h12
    · simp only [isum]; omega
    · simp only [isum]; omega
    · exact absurd rfl h12
  | [], _, h, _ => by simp at h
  | [_], _, h, _ => by simp at h
  | _ :: _ :: _ :: _, _, h, _ => by simp at h

theorem countP_eq_one_of_nodup {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, l.Nodup → a ∈ l → l.countP (fun x => x == a) = 1
  | [], _, h => by simp at h
  | b :: l, hn, h => by
    rw [List.nodup_cons] at hn
    rw [List.countP_cons]
    rcases List.mem_cons.1 h with rfl | h
    · rw [List.countP_eq_zero.2 (fun x hx e => hn.1 (by simp at e; exact e ▸ hx))]
      simp
    · rw [countP_eq_one_of_nodup hn.2 h]
      have : b ≠ a := fun e => hn.1 (e ▸ h)
      simp [this]

theorem countP_or_eq_two {α : Type} [DecidableEq α] {a b : α} {l : List α} (hn : l.Nodup)
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : l.countP (fun x => x == a || x == b) = 2 := by
  have e : ∀ l' : List α, l'.countP (fun x => x == a || x == b) =
      l'.countP (fun x => x == a) + l'.countP (fun x => x == b) := by
    intro l'
    induction l' with
    | nil => rfl
    | cons c l' ih =>
      simp only [List.countP_cons, ih]
      cases hca : (c == a) <;> cases hcb : (c == b) <;>
        first
          | exact absurd ((beq_iff_eq.1 hca).symm.trans (beq_iff_eq.1 hcb)) hab
          | (simp <;> omega)
  rw [e, countP_eq_one_of_nodup hn ha, countP_eq_one_of_nodup hn hb]

theorem isum_filter_pair {α : Type} [DecidableEq α] (w : α → Int) {l : List α} {u v : α}
    (hn : l.Nodup) (hu : u ∈ l) (hv : v ∈ l) (huv : u ≠ v) :
    isum w (l.filter (fun x => x == u || x == v)) = w u + w v := by
  apply isum_pair w _ (nodup_filter _ hn)
  · rw [← List.countP_eq_length_filter]; exact countP_or_eq_two hn hu hv huv
  · intro x hx
    rw [List.mem_filter] at hx
    simpa using hx.2

/-! ### Grids -/

theorem mem_gridPoints {Uc Ur : List Int} {p : Square} :
    p ∈ gridPoints Uc Ur ↔ p.1 ∈ Uc ∧ p.2 ∈ Ur := by
  obtain ⟨x, y⟩ := p
  simp [gridPoints]

theorem gridPoints_nodup {Uc Ur : List Int} (h1 : Uc.Nodup) (h2 : Ur.Nodup) :
    (gridPoints Uc Ur).Nodup := by
  induction Uc with
  | nil => exact List.nodup_nil
  | cons x Uc ih =>
    rw [List.nodup_cons] at h1
    show (Ur.map (fun y => (x, y)) ++ gridPoints Uc Ur).Nodup
    rw [List.nodup_append]
    refine ⟨nodup_map_on (fun y _ y' _ e => by simp only [Prod.mk.injEq] at e; exact e.2) h2,
      ih h1.2, ?_⟩
    intro p hp q hq e
    rw [List.mem_map] at hp
    obtain ⟨y, _, rfl⟩ := hp
    rw [← e, mem_gridPoints] at hq
    exact h1.1 hq.1

theorem countP_gridPoints (P : Square → Bool) (Ur : List Int) :
    ∀ Uc : List Int, (gridPoints Uc Ur).countP P = nsum (fun x => Ur.countP (fun y => P (x, y))) Uc
  | [] => rfl
  | x :: Uc => by
    show (Ur.map (fun y => (x, y)) ++ gridPoints Uc Ur).countP P = _
    rw [List.countP_append, List.countP_map, countP_gridPoints P Ur Uc]
    rfl

theorem isum_filter_gridPoints (P : Square → Bool) (w : Square → Int) (Ur : List Int) :
    ∀ Uc : List Int, isum w ((gridPoints Uc Ur).filter P) =
      isum (fun x => isum (fun y => w (x, y)) (Ur.filter (fun y => P (x, y)))) Uc
  | [] => rfl
  | x :: Uc => by
    show isum w ((Ur.map (fun y => (x, y)) ++ gridPoints Uc Ur).filter P) = _
    rw [List.filter_append, isum_append, isum_filter_gridPoints P w Ur Uc, List.filter_map,
      isum_map]
    rfl

theorem length_filter_and {α : Type} (P Q : α → Bool) :
    ∀ l : List α, (l.filter (fun x => P x && Q x)).length = ((l.filter P).filter Q).length
  | [] => rfl
  | a :: l => by
    by_cases hp : P a <;> by_cases hq : Q a <;>
      simp [List.filter_cons, hp, hq, length_filter_and P Q l]

theorem sum_erase_int : ∀ {l : List Int} {a : Int}, a ∈ l → l.sum = a + (l.erase a).sum
  | [], _, h => by simp at h
  | b :: l, a, h => by
    by_cases hb : b = a
    · subst hb
      simp
    · rcases List.mem_cons.1 h with e | h
      · exact absurd e.symm hb
      · rw [List.erase_cons_tail (by simpa using hb), List.sum_cons, List.sum_cons,
          sum_erase_int h]
        omega

theorem sum_map_sub (a : Int) : ∀ l : List Int,
    (l.map (fun x => x - a)).sum = l.sum - (l.length : Int) * a
  | [] => by simp
  | b :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_sub a l]
    push_cast
    grind

/-! ### Lines through boundary points -/

/-- `l` passes through `p`. -/
def onLine (l : Dir × Int) (p : Square) : Bool := l.1.key p == l.2

/-- The line of a diagonal cover chosen for `p`: its diagonal if that is a line of the cover,
else its antidiagonal. -/
def lineOf (G : List Int) (p : Square) : Dir × Int :=
  if p.1 - p.2 ∈ G then (Dir.diag, p.1 - p.2) else (Dir.anti, p.1 + p.2)

theorem lineOf_mem {G D : List Int} {p : Square} (h : p.1 - p.2 ∈ G ∨ p.1 + p.2 ∈ D) :
    lineOf G p ∈ diagLines G D := by
  unfold lineOf diagLines
  split
  · exact List.mem_append_left _ (List.mem_map.2 ⟨_, by assumption, rfl⟩)
  · rename_i hg
    exact List.mem_append_right _ (List.mem_map.2 ⟨_, h.resolve_left hg, rfl⟩)

theorem lineOf_eq {G : List Int} {p q : Square} (h : lineOf G p = lineOf G q) :
    p.1 - p.2 = q.1 - q.2 ∨ p.1 + p.2 = q.1 + q.2 := by
  unfold lineOf at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and] at h <;>
    first | exact Or.inl h.2 | exact Or.inr h.2 | exact Or.inl h | exact Or.inr h

theorem pigeon {P : List Square} {G D : List Int} (hP : P.Nodup)
    (hcov : ∀ p ∈ P, p.1 - p.2 ∈ G ∨ p.1 + p.2 ∈ D)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, lineOf G p = lineOf G q → p = q) :
    P.length ≤ G.length + D.length := by
  have h1 : (P.map (lineOf G)).Nodup := nodup_map_on hinj hP
  have h2 := length_le_of_nodup_subset h1 (fun l hl => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    exact lineOf_mem (hcov p hp))
  rw [List.length_map, diagLines_length] at h2
  exact h2

/-- The first boundary point of the box on the diagonal `x - y = g`. -/
def diagEntry (a b a' b' g : Int) : Square := if g ≤ a - a' then (a, a - g) else (a' + g, a')

/-- The last boundary point of the box on the diagonal `x - y = g`. -/
def diagExit (a b a' b' g : Int) : Square := if b - g ≤ b' then (b, b - g) else (b' + g, b')

/-- The first boundary point of the box on the antidiagonal `x + y = e`. -/
def antiEntry (a b a' b' e : Int) : Square := if e - a ≤ b' then (a, e - a) else (e - b', b')

/-- The last boundary point of the box on the antidiagonal `x + y = e`. -/
def antiExit (a b a' b' e : Int) : Square := if a' ≤ e - b then (b, e - b) else (e - a', a')

theorem diag_bdry {a b a' b' g : Int} {p : Square} (h1 : a ≤ p.1 ∧ p.1 ≤ b)
    (h2 : a' ≤ p.2 ∧ p.2 ≤ b') (hb : boxBoundary a b a' b' p = true) (hg : p.1 - p.2 = g) :
    p = diagEntry a b a' b' g ∨ p = diagExit a b a' b' g := by
  obtain ⟨x, y⟩ := p
  simp only [boxBoundary, Bool.or_eq_true, beq_iff_eq] at hb
  simp only at h1 h2 hg
  unfold diagEntry diagExit
  by_cases c1 : g ≤ a - a' <;> by_cases c2 : b - g ≤ b' <;>
    simp only [c1, c2, ↓reduceIte, Prod.mk.injEq] <;> omega

theorem anti_bdry {a b a' b' e : Int} {p : Square} (h1 : a ≤ p.1 ∧ p.1 ≤ b)
    (h2 : a' ≤ p.2 ∧ p.2 ≤ b') (hb : boxBoundary a b a' b' p = true) (he : p.1 + p.2 = e) :
    p = antiEntry a b a' b' e ∨ p = antiExit a b a' b' e := by
  obtain ⟨x, y⟩ := p
  simp only [boxBoundary, Bool.or_eq_true, beq_iff_eq] at hb
  simp only at h1 h2 he
  unfold antiEntry antiExit
  by_cases c1 : e - a ≤ b' <;> by_cases c2 : a' ≤ e - b <;>
    simp only [c1, c2, ↓reduceIte, Prod.mk.injEq] <;> omega

/-! ### The cover hypotheses -/

/-- `2k + 1` diagonals (`G`) and `2k + 1` antidiagonals (`D`) cover the `(2k+2) × (2k+2)` grid
`Uc × Ur`, whose bounding box is `[a, b] × [a', b']`. -/
def BoxCover (k : Nat) (Uc Ur G D : List Int) (a b a' b' : Int) : Prop :=
  Uc.Nodup ∧ Ur.Nodup ∧ Uc.length = 2 * k + 2 ∧ Ur.length = 2 * k + 2 ∧
    G.length = 2 * k + 1 ∧ D.length = 2 * k + 1 ∧
    (∀ x ∈ Uc, ∀ y ∈ Ur, x - y ∈ G ∨ x + y ∈ D) ∧ a ∈ Uc ∧ b ∈ Uc ∧ a' ∈ Ur ∧ b' ∈ Ur ∧
    (∀ x ∈ Uc, a ≤ x ∧ x ≤ b) ∧ (∀ y ∈ Ur, a' ≤ y ∧ y ≤ b')

theorem lt_of_box {k : Nat} {U : List Int} {a b : Int} (hn : U.Nodup) (hl : U.length = 2 * k + 2)
    (ha : a ∈ U) (hbox : ∀ x ∈ U, a ≤ x ∧ x ≤ b) : a < b := by
  have hab : a ≤ b := (hbox a ha).2
  apply Classical.byContradiction
  intro hlt
  have := length_le_of_nodup_subset hn (l2 := [a]) (fun x hx => by
    have := hbox x hx
    simp only [List.mem_singleton]
    omega)
  simp only [List.length_singleton] at this
  omega

/-- The bounding box of a diagonal cover is a square. -/
theorem BoxCover.square {k : Nat} {Uc Ur G D : List Int} {a b a' b' : Int}
    (h : BoxCover k Uc Ur G D a b a' b') : b - a = b' - a' := by
  obtain ⟨hUc, hUr, hc, hr, hG, hD, hcov, ha, hb, ha', hb', hbox, hbox'⟩ := h
  have hab := lt_of_box hUc hc ha hbox
  have hab' := lt_of_box hUr hr ha' hbox'
  rcases Int.lt_trichotomy (b - a) (b' - a') with hlt | heq | hgt
  · exfalso
    let P : List Square := Uc.map (fun x => (x, a')) ++ Uc.map (fun x => (x, b'))
    have hP : P.Nodup := by
      simp only [P]
      rw [List.nodup_append]
      refine ⟨nodup_map_on (fun x _ y _ e => by simp only [Prod.mk.injEq] at e; exact e.1) hUc,
        nodup_map_on (fun x _ y _ e => by simp only [Prod.mk.injEq] at e; exact e.1) hUc, ?_⟩
      intro p hp q hq e
      rw [List.mem_map] at hp hq
      obtain ⟨x, _, rfl⟩ := hp
      obtain ⟨x', _, rfl⟩ := hq
      simp only [Prod.mk.injEq] at e
      omega
    have hmem : ∀ p ∈ P, p.1 ∈ Uc ∧ (p.2 = a' ∨ p.2 = b') := by
      intro p hp
      simp only [P, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨hx, Or.inl rfl⟩
      · exact ⟨hx, Or.inr rfl⟩
    have := pigeon hP
      (fun p hp => by
        obtain ⟨h1, h2⟩ := hmem p hp
        rcases h2 with h2 | h2
        · exact hcov p.1 h1 p.2 (h2 ▸ ha')
        · exact hcov p.1 h1 p.2 (h2 ▸ hb'))
      (fun p hp q hq hpq => by
        have e := lineOf_eq hpq
        obtain ⟨hp1, hp2⟩ := hmem p hp
        obtain ⟨hq1, hq2⟩ := hmem q hq
        have b1 := hbox p.1 hp1
        have b2 := hbox q.1 hq1
        refine Prod.ext ?_ ?_ <;> omega)
    simp only [P, List.length_append, List.length_map] at this
    omega
  · exact heq
  · exfalso
    let P : List Square := Ur.map (fun y => (a, y)) ++ Ur.map (fun y => (b, y))
    have hP : P.Nodup := by
      simp only [P]
      rw [List.nodup_append]
      refine ⟨nodup_map_on (fun x _ y _ e => by simp only [Prod.mk.injEq] at e; exact e.2) hUr,
        nodup_map_on (fun x _ y _ e => by simp only [Prod.mk.injEq] at e; exact e.2) hUr, ?_⟩
      intro p hp q hq e
      rw [List.mem_map] at hp hq
      obtain ⟨y, _, rfl⟩ := hp
      obtain ⟨y', _, rfl⟩ := hq
      simp only [Prod.mk.injEq] at e
      omega
    have hmem : ∀ p ∈ P, p.2 ∈ Ur ∧ (p.1 = a ∨ p.1 = b) := by
      intro p hp
      simp only [P, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact ⟨hy, Or.inl rfl⟩
      · exact ⟨hy, Or.inr rfl⟩
    have := pigeon hP
      (fun p hp => by
        obtain ⟨h1, h2⟩ := hmem p hp
        rcases h2 with h2 | h2
        · exact hcov p.1 (h2 ▸ ha) p.2 h1
        · exact hcov p.1 (h2 ▸ hb) p.2 h1)
      (fun p hp q hq hpq => by
        have e := lineOf_eq hpq
        obtain ⟨hp1, hp2⟩ := hmem p hp
        obtain ⟨hq1, hq2⟩ := hmem q hq
        have b1 := hbox' p.2 hp1
        have b2 := hbox' q.2 hq1
        refine Prod.ext ?_ ?_ <;> omega)
    simp only [P, List.length_append, List.length_map] at this
    omega

/-! ### The perimeter -/

/-- The boundary points of the box that belong to the grid. -/
def perim (Uc Ur : List Int) (a b a' b' : Int) : List Square :=
  (gridPoints Uc Ur).filter (boxBoundary a b a' b')

theorem mem_perim {Uc Ur : List Int} {a b a' b' : Int} {p : Square} :
    p ∈ perim Uc Ur a b a' b' ↔ (p.1 ∈ Uc ∧ p.2 ∈ Ur) ∧ boxBoundary a b a' b' p = true := by
  rw [perim, List.mem_filter, mem_gridPoints]

theorem perim_nodup {Uc Ur : List Int} {a b a' b' : Int} (h1 : Uc.Nodup) (h2 : Ur.Nodup) :
    (perim Uc Ur a b a' b').Nodup :=
  nodup_filter _ (gridPoints_nodup h1 h2)


/-- Points of a column of the grid on the boundary of its box. -/
theorem col_boundary {k : Nat} {Ur : List Int} {a b a' b' : Int} (hUr : Ur.Nodup)
    (hr : Ur.length = 2 * k + 2) (ha' : a' ∈ Ur) (hb' : b' ∈ Ur) (hab' : a' < b') (x : Int) :
    Ur.countP (fun y => boxBoundary a b a' b' (x, y)) =
      2 + (if (x == a || x == b) then 2 * k else 0) := by
  by_cases hx : x = a ∨ x = b
  · have h1 : Ur.countP (fun y => boxBoundary a b a' b' (x, y)) = Ur.length :=
      List.countP_eq_length.2 (fun y _ => by
        simp only [boxBoundary, Bool.or_eq_true, beq_iff_eq]; omega)
    have h2 : (x == a || x == b) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq]; exact hx
    rw [h1, h2, hr, if_pos rfl]
    omega
  · have h1 : Ur.countP (fun y => boxBoundary a b a' b' (x, y)) =
        Ur.countP (fun y => y == a' || y == b') := by
      apply List.countP_congr
      intro y _
      simp only [boxBoundary, Bool.or_eq_true, beq_iff_eq]
      constructor <;> intro h <;> omega
    have h2 : (x == a || x == b) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega
    rw [h1, countP_or_eq_two hUr ha' hb' (by omega), h2]
    simp

/-- The number of boundary points of a grid in its `(2k+2) × (2k+2)` box is `8k + 4`. -/
theorem perim_length {k : Nat} {Uc Ur G D : List Int} {a b a' b' : Int}
    (h : BoxCover k Uc Ur G D a b a' b') : (perim Uc Ur a b a' b').length = 8 * k + 4 := by
  obtain ⟨hUc, hUr, hc, hr, _, _, _, ha, hb, ha', hb', hbox, hbox'⟩ := h
  have hab := lt_of_box hUc hc ha hbox
  have hab' := lt_of_box hUr hr ha' hbox'
  unfold perim
  rw [← List.countP_eq_length_filter, countP_gridPoints,
    nsum_congr (fun x _ => col_boundary (a := a) (b := b) hUr hr ha' hb' hab' x), nsum_add, nsum_const,
    nsum_ite_mul, countP_or_eq_two hUc ha hb (by omega), hc]
  omega

theorem perim_diag_sub {Uc Ur : List Int} {a b a' b' : Int} (hbox : ∀ x ∈ Uc, a ≤ x ∧ x ≤ b)
    (hbox' : ∀ y ∈ Ur, a' ≤ y ∧ y ≤ b') (g : Int) :
    ∀ p ∈ (perim Uc Ur a b a' b').filter (onLine (Dir.diag, g)),
      p ∈ [diagEntry a b a' b' g, diagExit a b a' b' g] := by
  intro p hp
  rw [List.mem_filter, mem_perim] at hp
  obtain ⟨⟨⟨h1, h2⟩, hb⟩, hl⟩ := hp
  have hg : p.1 - p.2 = g := by simpa [onLine, Dir.key] using hl
  rcases diag_bdry (hbox _ h1) (hbox' _ h2) hb hg with e | e <;> rw [e] <;> simp

theorem perim_anti_sub {Uc Ur : List Int} {a b a' b' : Int} (hbox : ∀ x ∈ Uc, a ≤ x ∧ x ≤ b)
    (hbox' : ∀ y ∈ Ur, a' ≤ y ∧ y ≤ b') (e : Int) :
    ∀ p ∈ (perim Uc Ur a b a' b').filter (onLine (Dir.anti, e)),
      p ∈ [antiEntry a b a' b' e, antiExit a b a' b' e] := by
  intro p hp
  rw [List.mem_filter, mem_perim] at hp
  obtain ⟨⟨⟨h1, h2⟩, hb⟩, hl⟩ := hp
  have he : p.1 + p.2 = e := by simpa [onLine, Dir.key] using hl
  rcases anti_bdry (hbox _ h1) (hbox' _ h2) hb he with q | q <;> rw [q] <;> simp

theorem countP_pos_of_mem {α : Type} {p : α → Bool} :
    ∀ {l : List α} {a : α}, a ∈ l → p a = true → 0 < l.countP p
  | [], _, h, _ => by simp at h
  | b :: l, a, h, hp => by
    rw [List.countP_cons]
    rcases List.mem_cons.1 h with rfl | h
    · rw [if_pos hp]; omega
    · have := countP_pos_of_mem h hp; omega

/-- The lines of the cover through a point, counted with multiplicity. -/
theorem countP_lines (G D : List Int) (p : Square) :
    (diagLines G D).countP (fun l => onLine l p) = G.count (p.1 - p.2) + D.count (p.1 + p.2) := by
  simp only [diagLines, List.countP_append, List.countP_map, List.count_eq_countP]
  congr 1 <;> apply List.countP_congr <;> intro x _ <;>
    simp only [Function.comp, onLine, Dir.key, beq_iff_eq] <;> exact eq_comm

/-- **Perimeter incidence.** Every line of the cover holds exactly two boundary points of the box
and every boundary point lies on exactly one line of the cover (counted with multiplicity). -/
theorem BoxCover.incidence {k : Nat} {Uc Ur G D : List Int} {a b a' b' : Int}
    (h : BoxCover k Uc Ur G D a b a' b') :
    (∀ l ∈ diagLines G D, (perim Uc Ur a b a' b').countP (onLine l) = 2) ∧
      ∀ p ∈ perim Uc Ur a b a' b', (diagLines G D).countP (fun l => onLine l p) = 1 := by
  have hP := perim_length h
  obtain ⟨hUc, hUr, hc, hr, hG, hD, hcov, ha, hb, ha', hb', hbox, hbox'⟩ := h
  have hL : (diagLines G D).length = 4 * k + 2 := by rw [diagLines_length]; omega
  have hle : ∀ l ∈ diagLines G D, (perim Uc Ur a b a' b').countP (onLine l) ≤ 2 := by
    intro l hl
    rw [List.countP_eq_length_filter]
    have hn := nodup_filter (onLine l) (perim_nodup (a := a) (b := b) (a' := a') (b' := b') hUc hUr)
    simp only [diagLines, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨g, _, rfl⟩ | ⟨e, _, rfl⟩
    · exact length_le_of_nodup_subset hn (perim_diag_sub hbox hbox' g)
    · exact length_le_of_nodup_subset hn (perim_anti_sub hbox hbox' e)
  have hpos : ∀ p ∈ perim Uc Ur a b a' b', 1 ≤ (diagLines G D).countP (fun l => onLine l p) := by
    intro p hp
    rw [mem_perim] at hp
    have hc' := hcov p.1 hp.1.1 p.2 hp.1.2
    refine countP_pos_of_mem (lineOf_mem hc') ?_
    unfold lineOf onLine
    split <;> simp [Dir.key]
  have hsw := nsum_countP_swap onLine (diagLines G D) (perim Uc Ur a b a' b')
  have h1 := nsum_le_mul _ 2 _ hle
  have h2 := mul_le_nsum _ 1 _ hpos
  exact ⟨nsum_eq_of_le _ 2 _ hle (by omega), nsum_eq_of_ge _ 1 _ hpos (by omega)⟩

theorem BoxCover.corner_diag {k : Nat} {Uc Ur G D : List Int} {a b a' b' : Int}
    (h : BoxCover k Uc Ur G D a b a' b') : a - a' ∈ G := by
  have hinc := h.incidence
  obtain ⟨hUc, hUr, hc, hr, _, _, hcov, ha, hb, ha', hb', hbox, hbox'⟩ := h
  have hab := lt_of_box hUc hc ha hbox
  rcases hcov a ha a' ha' with hg | he
  · exact hg
  · exfalso
    have h2 := hinc.1 (Dir.anti, a + a') (List.mem_append_right _ (List.mem_map.2 ⟨_, he, rfl⟩))
    rw [List.countP_eq_length_filter] at h2
    have h3 := length_le_of_nodup_subset
      (nodup_filter (onLine (Dir.anti, a + a'))
        (perim_nodup (a := a) (b := b) (a' := a') (b' := b') hUc hUr))
      (l2 := [(a, a')]) (fun p hp => by
        rw [List.mem_filter, mem_perim] at hp
        obtain ⟨⟨⟨q1, q2⟩, _⟩, hl⟩ := hp
        have e : p.1 + p.2 = a + a' := by simpa [onLine, Dir.key] using hl
        have b1 := hbox _ q1
        have b2 := hbox' _ q2
        have : p = (a, a') := Prod.ext (by show p.1 = a; omega) (by show p.2 = a'; omega)
        rw [this]; simp)
    simp only [List.length_singleton] at h3
    omega

theorem BoxCover.corner_anti {k : Nat} {Uc Ur G D : List Int} {a b a' b' : Int}
    (h : BoxCover k Uc Ur G D a b a' b') : a + b' ∈ D := by
  have hinc := h.incidence
  obtain ⟨hUc, hUr, hc, hr, _, _, hcov, ha, hb, ha', hb', hbox, hbox'⟩ := h
  rcases hcov a ha b' hb' with hg | he
  · exfalso
    have h2 := hinc.1 (Dir.diag, a - b') (List.mem_append_left _ (List.mem_map.2 ⟨_, hg, rfl⟩))
    rw [List.countP_eq_length_filter] at h2
    have h3 := length_le_of_nodup_subset
      (nodup_filter (onLine (Dir.diag, a - b'))
        (perim_nodup (a := a) (b := b) (a' := a') (b' := b') hUc hUr))
      (l2 := [(a, b')]) (fun p hp => by
        rw [List.mem_filter, mem_perim] at hp
        obtain ⟨⟨⟨q1, q2⟩, _⟩, hl⟩ := hp
        have e : p.1 - p.2 = a - b' := by simpa [onLine, Dir.key] using hl
        have b1 := hbox _ q1
        have b2 := hbox' _ q2
        have : p = (a, b') := Prod.ext (by show p.1 = a; omega) (by show p.2 = b'; omega)
        rw [this]; simp)
    simp only [List.length_singleton] at h3
    omega
  · exact he

/-! ### Coordinate sums over the perimeter -/

theorem BoxCover.perim_sum {k : Nat} {Uc Ur G D : List Int} {a b a' b' : Int}
    (h : BoxCover k Uc Ur G D a b a' b') (w : Square → Int) :
    isum w (perim Uc Ur a b a' b') =
      isum (fun g => isum w ((perim Uc Ur a b a' b').filter (onLine (Dir.diag, g)))) G +
        isum (fun e => isum w ((perim Uc Ur a b a' b').filter (onLine (Dir.anti, e)))) D := by
  have hinc := h.incidence
  have hsw := isum_countP_swap (fun p l => onLine l p) w (perim Uc Ur a b a' b') (diagLines G D)
  have e1 : isum w (perim Uc Ur a b a' b') =
      isum (fun x => w x * ((diagLines G D).countP (fun l => onLine l x) : Int))
        (perim Uc Ur a b a' b') :=
    isum_congr (fun x hx => by rw [hinc.2 x hx]; simp)
  rw [e1]
  refine hsw.trans ?_
  unfold diagLines
  rw [isum_append, isum_map, isum_map]
  all_goals rfl

theorem BoxCover.diag_line_sum {k : Nat} {Uc Ur G D : List Int} {a b a' b' : Int}
    (h : BoxCover k Uc Ur G D a b a' b') (w : Square → Int) {g : Int} (hg : g ∈ G) :
    isum w ((perim Uc Ur a b a' b').filter (onLine (Dir.diag, g))) =
      w (diagEntry a b a' b' g) + w (diagExit a b a' b' g) := by
  have hinc := h.incidence
  obtain ⟨hUc, hUr, -, -, -, -, -, -, -, -, -, hbox, hbox'⟩ := h
  apply isum_pair w _ (nodup_filter _ (perim_nodup hUc hUr))
  · rw [← List.countP_eq_length_filter]
    exact hinc.1 _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))
  · intro p hp
    have := perim_diag_sub hbox hbox' g p hp
    simpa using this

theorem BoxCover.anti_line_sum {k : Nat} {Uc Ur G D : List Int} {a b a' b' : Int}
    (h : BoxCover k Uc Ur G D a b a' b') (w : Square → Int) {e : Int} (he : e ∈ D) :
    isum w ((perim Uc Ur a b a' b').filter (onLine (Dir.anti, e))) =
      w (antiEntry a b a' b' e) + w (antiExit a b a' b' e) := by
  have hinc := h.incidence
  obtain ⟨hUc, hUr, -, -, -, -, -, -, -, -, -, hbox, hbox'⟩ := h
  apply isum_pair w _ (nodup_filter _ (perim_nodup hUc hUr))
  · rw [← List.countP_eq_length_filter]
    exact hinc.1 _ (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))
  · intro p hp
    have := perim_anti_sub hbox hbox' e p hp
    simpa using this

theorem diagEnds_fst {a b a' b' g : Int} (hs : b - a = b' - a') :
    (diagEntry a b a' b' g).1 + (diagExit a b a' b' g).1 = g + (a + b') := by
  unfold diagEntry diagExit
  by_cases c1 : g ≤ a - a' <;> by_cases c2 : b - g ≤ b' <;> simp only [c1, c2, ↓reduceIte] <;>
    omega

theorem diagEnds_snd {a b a' b' g : Int} (hs : b - a = b' - a') :
    (diagEntry a b a' b' g).2 + (diagExit a b a' b' g).2 = (a + b') - g := by
  unfold diagEntry diagExit
  by_cases c1 : g ≤ a - a' <;> by_cases c2 : b - g ≤ b' <;> simp only [c1, c2, ↓reduceIte] <;>
    omega

theorem antiEnds_fst {a b a' b' e : Int} (hs : b - a = b' - a') :
    (antiEntry a b a' b' e).1 + (antiExit a b a' b' e).1 = e + (a - a') := by
  unfold antiEntry antiExit
  by_cases c1 : e - a ≤ b' <;> by_cases c2 : a' ≤ e - b <;> simp only [c1, c2, ↓reduceIte] <;>
    omega

theorem antiEnds_snd {a b a' b' e : Int} (hs : b - a = b' - a') :
    (antiEntry a b a' b' e).2 + (antiExit a b a' b' e).2 = e + (a' - a) := by
  unfold antiEntry antiExit
  by_cases c1 : e - a ≤ b' <;> by_cases c2 : a' ≤ e - b <;> simp only [c1, c2, ↓reduceIte] <;>
    omega

theorem isum_add_const (c : Int) (l : List Int) :
    isum (fun x => x + c) l = l.sum + (l.length : Int) * c := by
  rw [isum_add, isum_id, isum_const]

theorem isum_sub_const (c : Int) (l : List Int) :
    isum (fun x => c - x) l = (l.length : Int) * c - l.sum := by
  have e : ∀ x ∈ l, c - x = c + (-1) * x := fun x _ => by omega
  rw [isum_congr e, isum_add, isum_const]
  have : isum (fun x => (-1) * x) l = -l.sum := by
    clear e
    induction l with
    | nil => rfl
    | cons a l ih => simp only [isum, ih, List.sum_cons]; omega
  rw [this]
  omega

/-- Sum over the grid points of the box boundary, column by column. -/
theorem perim_isum {k : Nat} {Uc Ur G D : List Int} {a b a' b' : Int}
    (h : BoxCover k Uc Ur G D a b a' b') (w : Square → Int) :
    isum w (perim Uc Ur a b a' b') =
      isum (fun x => w (x, a') + w (x, b')) Uc +
        ((isum (fun y => w (a, y)) Ur - (w (a, a') + w (a, b'))) +
          (isum (fun y => w (b, y)) Ur - (w (b, a') + w (b, b')))) := by
  obtain ⟨hUc, hUr, hc, hr, _, _, _, ha, hb, ha', hb', hbox, hbox'⟩ := h
  have hab := lt_of_box hUc hc ha hbox
  have hab' := lt_of_box hUr hr ha' hbox'
  have inner : ∀ x ∈ Uc,
      isum (fun y => w (x, y)) (Ur.filter (fun y => boxBoundary a b a' b' (x, y))) =
        (w (x, a') + w (x, b')) +
          (if (x == a || x == b) then isum (fun y => w (x, y)) Ur - (w (x, a') + w (x, b'))
            else 0) := by
    intro x _
    by_cases hx : x = a ∨ x = b
    · have h1 : Ur.filter (fun y => boxBoundary a b a' b' (x, y)) = Ur :=
        List.filter_eq_self.2 (fun y _ => by
          simp only [boxBoundary, Bool.or_eq_true, beq_iff_eq]; omega)
      have h2 : (x == a || x == b) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq]; exact hx
      rw [h1, h2, if_pos rfl]
      omega
    · have h1 : Ur.filter (fun y => boxBoundary a b a' b' (x, y)) =
          Ur.filter (fun y => y == a' || y == b') := by
        apply List.filter_congr
        intro y _
        rw [Bool.eq_iff_iff]
        simp only [boxBoundary, Bool.or_eq_true, beq_iff_eq]
        constructor <;> intro h <;> omega
      have h2 : (x == a || x == b) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega
      rw [h1, h2, isum_filter_pair (fun y => w (x, y)) hUr ha' hb' (by omega)]
      simp
  unfold perim
  rw [isum_filter_gridPoints, isum_congr inner, isum_add,
    isum_ite_filter (fun x => x == a || x == b)
      (fun x => isum (fun y => w (x, y)) Ur - (w (x, a') + w (x, b'))),
    isum_filter_pair (fun x => isum (fun y => w (x, y)) Ur - (w (x, a') + w (x, b'))) hUc ha hb
      (by omega)]

theorem BoxCover.sum_fst {k : Nat} {Uc Ur G D : List Int} {a b a' b' : Int}
    (h : BoxCover k Uc Ur G D a b a' b') :
    2 * Uc.sum + 2 * (k : Int) * (a + b) =
      G.sum + (2 * (k : Int) + 1) * (a + b') + (D.sum + (2 * (k : Int) + 1) * (a - a')) := by
  have hs := h.square
  have e1 := h.perim_sum Prod.fst
  rw [isum_congr (fun g hg => (h.diag_line_sum Prod.fst hg).trans (diagEnds_fst hs)),
    isum_congr (fun e he => (h.anti_line_sum Prod.fst he).trans (antiEnds_fst hs)),
    isum_add_const, isum_add_const, perim_isum h] at e1
  obtain ⟨_, _, _, hr, hG, hD, _, _, _, _, _, _, _⟩ := h
  dsimp only at e1
  rw [isum_add, isum_id, isum_const, isum_const] at e1
  have hr' : (Ur.length : Int) = 2 * (k : Int) + 2 := by omega
  have hG' : (G.length : Int) = 2 * (k : Int) + 1 := by omega
  have hD' : (D.length : Int) = 2 * (k : Int) + 1 := by omega
  rw [hr', hG', hD'] at e1
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.one_mul,
    Int.mul_one] at e1 ⊢
  omega

theorem BoxCover.sum_snd {k : Nat} {Uc Ur G D : List Int} {a b a' b' : Int}
    (h : BoxCover k Uc Ur G D a b a' b') :
    2 * Ur.sum + 2 * (k : Int) * (a' + b') =
      ((2 * (k : Int) + 1) * (a + b') - G.sum) + (D.sum + (2 * (k : Int) + 1) * (a' - a)) := by
  have hs := h.square
  have e1 := h.perim_sum Prod.snd
  rw [isum_congr (fun g hg => (h.diag_line_sum Prod.snd hg).trans (diagEnds_snd hs)),
    isum_congr (fun e he => (h.anti_line_sum Prod.snd he).trans (antiEnds_snd hs)),
    isum_sub_const, isum_add_const, perim_isum h] at e1
  obtain ⟨_, _, hc, _, hG, hD, _, _, _, _, _, _, _⟩ := h
  dsimp only at e1
  simp only [isum_const, isum_id] at e1
  have hc' : (Uc.length : Int) = 2 * (k : Int) + 2 := by omega
  have hG' : (G.length : Int) = 2 * (k : Int) + 1 := by omega
  have hD' : (D.length : Int) = 2 * (k : Int) + 1 := by omega
  rw [hc', hG', hD'] at e1
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.one_mul,
    Int.mul_one] at e1 ⊢
  omega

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
  have h : BoxCover k Uc Ur G D a b a' b' :=
    ⟨hUc, hUr, hc, hr, hG, hD, hcov, ha, hb, ha', hb', hbox, hbox'⟩
  have hinc := h.incidence
  refine ⟨h.square, h.corner_diag, h.corner_anti, ?_, ?_, ?_⟩
  · intro g hg
    have := hinc.1 (Dir.diag, g) (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))
    rw [List.countP_eq_length_filter] at this
    exact (length_filter_and (boxBoundary a b a' b') (fun p => p.1 - p.2 == g) _).trans this
  · intro e he
    have := hinc.1 (Dir.anti, e) (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))
    rw [List.countP_eq_length_filter] at this
    exact (length_filter_and (boxBoundary a b a' b') (fun p => p.1 + p.2 == e) _).trans this
  · intro p hp hbd
    rw [← countP_lines]
    exact hinc.2 p (mem_perim.2 ⟨mem_gridPoints.1 hp, hbd⟩)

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
  have h : BoxCover k Uc Ur G D a b a' b' :=
    ⟨hUc, hUr, hc, hr, hG, hD, hcov, ha, hb, ha', hb', hbox, hbox'⟩
  have hs := h.square
  have h1 := h.sum_fst
  have h2 := h.sum_snd
  have hab := lt_of_box hUc hc ha hbox
  have hab' := lt_of_box hUr hr ha' hbox'
  obtain ⟨u1, u2⟩ := cover_unica k Uc Ur G D hUc hUr hc hr hG hD hcov
  have hks : (k : Int) * (b - a) = (k : Int) * (b' - a') := by rw [hs]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.one_mul,
    Int.mul_one] at h1 h2 hks
  have hsum : G.sum + D.sum = 2 * Uc.sum - (a + b) := by omega
  have hdif : D.sum - G.sum = 2 * Ur.sum - (a' + b') := by omega
  rw [hsum] at u1
  rw [hdif] at u2
  have centre (r z c : Int) (eqn : (r + 1) * (2 * z - c) = (2 * r + 1) * z) :
      z = (r + 1) * c := by grind only
  have hU := centre _ _ _ u1
  have hV := centre _ _ _ u2
  refine ⟨hU, hV, ?_, ?_⟩
  · have hb1 : b ∈ Uc.erase a := (List.mem_erase_of_ne (show b ≠ a by omega)).2 hb
    have e1 := sum_erase_int ha
    have e2 := sum_erase_int hb1
    have l1 := List.length_erase_of_mem ha
    have l2 := List.length_erase_of_mem hb1
    rw [sum_map_sub]
    have hl : ((((Uc.erase a).erase b).length : Nat) : Int) = 2 * (k : Int) := by omega
    rw [hl]
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.one_mul,
      Int.mul_one] at hU ⊢
    omega
  · have hb1 : b' ∈ Ur.erase a' := (List.mem_erase_of_ne (show b' ≠ a' by omega)).2 hb'
    have e1 := sum_erase_int ha'
    have e2 := sum_erase_int hb1
    have l1 := List.length_erase_of_mem ha'
    have l2 := List.length_erase_of_mem hb1
    rw [sum_map_sub]
    have hl : ((((Ur.erase a').erase b').length : Nat) : Int) = 2 * (k : Int) := by omega
    rw [hl]
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.one_mul,
      Int.mul_one] at hV ⊢
    omega

end QueensPlacement4kPlus3
