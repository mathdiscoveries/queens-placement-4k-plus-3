/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QueensPlacement4kPlus3.Nullstellensatz
public import QueensPlacement4kPlus3.Coeff

/-!
# Line covers of grids

* `alon_exact`, `alon_no_cover`: no family of lines whose direction counts are dominated by
  an arrangement of `2k + (2, 1, 1, 0)` covers the board (Alon's Combinatorial
  Nullstellensatz with the closed-form coefficients of `Coeff.lean`);
* `punctured_grid_no_cover` (Theorem D): `2k + 1` diagonals and `2k + 1` antidiagonals
  covering a `(2k+2) × (2k+2)` grid but one point cover that point too;
* `odd_extension_no_cover`: they never cover `(2k+3+2i) × (2k+1-2i)` grids;
* `cover_unica`: the first-order (Nica-type) relations of a diagonal cover of a
  `(2k+2) × (2k+2)` grid between the intercept sums and the grid's coordinate sums.

Generated and checked by AI systems.
-/

@[expose] public section

namespace QueensPlacement4kPlus3

/-! ### Integer ranges and the board -/

theorem mem_intRange {lo x : Int} {n : Nat} : x ∈ intRange lo n ↔ lo ≤ x ∧ x < lo + n := by
  induction n generalizing lo with
  | zero => simp only [intRange, List.not_mem_nil, false_iff]; omega
  | succ n ih => simp only [intRange, List.mem_cons, ih]; omega

theorem length_intRange (lo : Int) (n : Nat) : (intRange lo n).length = n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => simp only [intRange, List.length_cons, ih]

theorem nodup_intRange (lo : Int) (n : Nat) : (intRange lo n).Nodup := by
  induction n generalizing lo with
  | zero => exact List.nodup_nil
  | succ n ih =>
    simp only [intRange]
    rw [List.nodup_cons]
    exact ⟨fun h => by rw [mem_intRange] at h; omega, ih (lo + 1)⟩

theorem sum_intRange (lo : Int) (n : Nat) :
    2 * (intRange lo n).sum = (n : Int) * (2 * lo + (n : Int) - 1) := by
  induction n generalizing lo with
  | zero => simp [intRange]
  | succ n ih =>
    simp only [intRange, List.sum_cons]
    have h := ih (lo + 1)
    push_cast
    grind

theorem boardRange_length (k : Nat) : (boardRange k).length = 4 * k + 2 + 1 :=
  length_intRange _ _

theorem boardRange_nodup (k : Nat) : (boardRange k).Nodup := nodup_intRange _ _

theorem mem_boardRange {k : Nat} {x : Int} :
    x ∈ boardRange k ↔ -(2 * (k : Int) + 1) ≤ x ∧ x ≤ 2 * (k : Int) + 1 := by
  unfold boardRange
  rw [mem_intRange]
  constructor <;> (intro h; omega)

theorem boardRange_sum (k : Nat) : (boardRange k).sum = 0 := by
  have h := sum_intRange (-(2 * (k : Int) + 1)) (4 * k + 3)
  have h3 : 2 * -(2 * (k : Int) + 1) + ((4 * k + 3 : Nat) : Int) - 1 = 0 := by omega
  rw [h3, Int.mul_zero] at h
  unfold boardRange
  omega

theorem mem_interceptRange {k : Nat} {c : Int} :
    c ∈ interceptRange k ↔ -(4 * (k : Int) + 2) ≤ c ∧ c ≤ 4 * (k : Int) + 2 := by
  unfold interceptRange
  rw [mem_intRange]
  constructor <;> (intro h; omega)

theorem interceptRange_nodup (k : Nat) : (interceptRange k).Nodup := nodup_intRange _ _

theorem onBoard_iff {k : Nat} {p : Square} :
    OnBoard k p ↔ p.1 ∈ boardRange k ∧ p.2 ∈ boardRange k := by
  rw [mem_boardRange, mem_boardRange]
  unfold OnBoard
  constructor <;> (intro h; omega)

theorem key_mem_interceptRange {k : Nat} {p : Square} (h : OnBoard k p) (d : Dir) :
    d.key p ∈ interceptRange k := by
  rw [mem_interceptRange]
  unfold OnBoard at h
  cases d <;> simp only [Dir.key] <;> omega

/-! ### The Alon step -/

/-- A family of exactly `8k + 4` lines with a non-zero top coefficient misses a board point. -/
theorem alon_exact (k : Nat) (ls : List (Dir × Int)) (hlen : ls.length = 8 * k + 4)
    (hc : slopeCoeff (dirCount ls .col) (dirCount ls .row) (dirCount ls .diag)
      (dirCount ls .anti) (4 * k + 2) (4 * k + 2) ≠ 0) :
    ∃ p : Square, OnBoard k p ∧ ∀ l ∈ ls, l.1.key p ≠ l.2 := by
  refine Classical.byContradiction fun hno => hc ?_
  have hcov : ∀ x ∈ boardRange k, ∀ y ∈ boardRange k, lp ls x y = 0 := by
    intro x hx y hy
    have hp : OnBoard k (x, y) := onBoard_iff.2 ⟨hx, hy⟩
    have h : ∃ l ∈ ls, l.1.key (x, y) = l.2 :=
      Classical.byContradiction fun h => hno ⟨(x, y), hp, fun l hl he => h ⟨l, hl, he⟩⟩
    simp only [lp, lineProd_eq_zero h, Rat.intCast_zero]
  have h0 := phi_vanish hcov
  rw [phi_exact ls (boardRange k) (boardRange k) (4 * k + 2) (4 * k + 2) (boardRange_nodup k)
    (boardRange_nodup k) (boardRange_length k) (boardRange_length k) (by omega),
    if_pos (show ls.length = 4 * k + 2 + (4 * k + 2) by omega), topTable_eq] at h0
  exact Rat.intCast_eq_zero_iff.1 h0

theorem dirCount_append (l1 l2 : List (Dir × Int)) (d : Dir) :
    dirCount (l1 ++ l2) d = dirCount l1 d + dirCount l2 d := by
  simp [dirCount, List.countP_append]

theorem dirCount_replicate (n : Nat) (d d' : Dir) :
    dirCount (List.replicate n (d, (0 : Int))) d' = if d = d' then n else 0 := by
  simp [dirCount, List.countP_replicate]

theorem length_eq_dirCounts : ∀ ls : List (Dir × Int),
    ls.length = dirCount ls .col + dirCount ls .row + dirCount ls .diag + dirCount ls .anti
  | [] => rfl
  | (d, c) :: ls => by
    rw [dirCount_cons, dirCount_cons, dirCount_cons, dirCount_cons, List.length_cons,
      length_eq_dirCounts ls]
    cases d <;> simp <;> omega

theorem slot_sum (d2 d0 : Dir) (h : d2 ≠ d0) :
    slot d2 d0 .col + slot d2 d0 .row + slot d2 d0 .diag + slot d2 d0 .anti = 4 := by
  cases d2 <;> cases d0 <;> first | exact absurd rfl h | rfl

/-- **Alon step.** No family of lines whose direction counts are dominated by the arrangement
`2k + (2, 1, 1, 0)` with `2` on `d2` and `0` on `d0` covers the `(4k+3) × (4k+3)` board. -/
theorem alon_no_cover (k : Nat) (d2 d0 : Dir) (h : d2 ≠ d0) (ls : List (Dir × Int))
    (hcnt : ∀ d, ls.countP (fun l => l.1 == d) ≤ 2 * k + slot d2 d0 d) :
    ∃ p : Square, OnBoard k p ∧ ∀ l ∈ ls, l.1.key p ≠ l.2 := by
  let v : Dir → Nat := fun d => 2 * k + slot d2 d0 d
  have hc : ∀ d, dirCount ls d ≤ v d := hcnt
  let pad : List (Dir × Int) :=
    List.replicate (v .col - dirCount ls .col) (.col, 0) ++
      List.replicate (v .row - dirCount ls .row) (.row, 0) ++
      List.replicate (v .diag - dirCount ls .diag) (.diag, 0) ++
      List.replicate (v .anti - dirCount ls .anti) (.anti, 0)
  have hcount : ∀ d, dirCount (ls ++ pad) d = v d := by
    intro d
    have := hc d
    cases d <;> simp only [pad, dirCount_append, dirCount_replicate] <;> simp <;> omega
  have hlen : (ls ++ pad).length = 8 * k + 4 := by
    rw [length_eq_dirCounts, hcount, hcount, hcount, hcount]
    have := slot_sum d2 d0 h
    simp only [v]
    omega
  obtain ⟨p, hp, hno⟩ := alon_exact k (ls ++ pad) hlen (by
    rw [hcount, hcount, hcount, hcount]
    exact arrangement_ne_zero k d2 d0 h)
  exact ⟨p, hp, fun l hl => hno l (List.mem_append_left _ hl)⟩

/-! ### Diagonal line families -/

/-- The diagonals `x - y = g` (`g ∈ G`) followed by the antidiagonals `x + y = e` (`e ∈ D`). -/
def diagLines (G D : List Int) : List (Dir × Int) :=
  G.map (fun g => (Dir.diag, g)) ++ D.map (fun e => (Dir.anti, e))

theorem diagLines_cover (G D : List Int) (x y : Int) :
    (∃ l ∈ diagLines G D, l.1.key (x, y) = l.2) ↔ x - y ∈ G ∨ x + y ∈ D := by
  simp only [diagLines, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨l, (⟨g, hg, rfl⟩ | ⟨e, he, rfl⟩), hk⟩
    · left
      simp only [Dir.key] at hk
      rw [hk]
      exact hg
    · right
      simp only [Dir.key] at hk
      rw [hk]
      exact he
  · rintro (h | h)
    · exact ⟨(Dir.diag, x - y), Or.inl ⟨x - y, h, rfl⟩, rfl⟩
    · exact ⟨(Dir.anti, x + y), Or.inr ⟨x + y, h, rfl⟩, rfl⟩

theorem diagLines_length (G D : List Int) : (diagLines G D).length = G.length + D.length := by
  simp [diagLines]

theorem topTable_diagLines (G D : List Int) :
    topTable (diagLines G D) = small 0 0 G.length D.length oneTable := by
  rw [topTable_eq]
  congr 1 <;> simp [diagLines, dirCount, List.countP_append, List.countP_map, Function.comp_def]

theorem lp_diagLines_eq_zero {G D : List Int} {x y : Int} (h : x - y ∈ G ∨ x + y ∈ D)
    (pre : List (Dir × Int)) : lp (pre ++ diagLines G D) x y = 0 := by
  obtain ⟨l, hl, he⟩ := (diagLines_cover G D x y).2 h
  simp only [lp, lineProd_eq_zero ⟨l, List.mem_append_right _ hl, he⟩, Rat.intCast_zero]

/-! ### Theorem D and the odd extension -/

theorem wt_ne_zero' {S : List Int} (hS : S.Nodup) {a : Int} (ha : a ∈ S) : wt S a ≠ 0 :=
  wt_ne_zero hS ha

/-- **Theorem D (punctured grid).** If `2k + 1` diagonals and `2k + 1` antidiagonals cover every
point but `(x0, y0)` of a `(2k+2) × (2k+2)` grid, they cover `(x0, y0)` as well. -/
theorem punctured_grid_no_cover (k : Nat) (Uc Ur G D : List Int) (x0 y0 : Int)
    (hUc : Uc.Nodup) (hUr : Ur.Nodup) (hc : Uc.length = 2 * k + 2)
    (hr : Ur.length = 2 * k + 2) (hG : G.length = 2 * k + 1) (hD : D.length = 2 * k + 1)
    (hx0 : x0 ∈ Uc) (hy0 : y0 ∈ Ur)
    (hcov : ∀ x ∈ Uc, ∀ y ∈ Ur, (x, y) ≠ (x0, y0) → x - y ∈ G ∨ x + y ∈ D) :
    x0 - y0 ∈ G ∨ x0 + y0 ∈ D := by
  refine Classical.byContradiction fun hl => ?_
  have hexact := phi_exact (diagLines G D) Uc Ur (2 * k + 1) (2 * k + 1) hUc hUr
    (by omega) (by omega) (by rw [diagLines_length]; omega)
  rw [if_pos (show (diagLines G D).length = 2 * k + 1 + (2 * k + 1) by
    rw [diagLines_length]; omega), topTable_diagLines, hG, hD] at hexact
  have hz : small 0 0 (2 * k + 1) (2 * k + 1) oneTable (2 * k + 1) (2 * k + 1) = 0 :=
    diag_top_mid k
  rw [hz, Rat.intCast_zero] at hexact
  have hsingle := phi_single (F := lp (diagLines G D)) hUc hUr hx0 hy0 (fun a ha b hb hne => by
    have := lp_diagLines_eq_zero (hcov a ha b hb hne) []
    simpa using this)
  rw [hexact] at hsingle
  have hne : lp (diagLines G D) x0 y0 ≠ 0 := by
    intro h0
    have h1 : lineProd (diagLines G D) (x0, y0) ≠ 0 := lineProd_ne_zero (fun l hl' he =>
      hl ((diagLines_cover G D x0 y0).1 ⟨l, hl', he⟩))
    exact h1 (Rat.intCast_eq_zero_iff.1 h0)
  have := Rat.mul_eq_zero.1 hsingle.symm
  rcases this with h | h
  · exact wt_ne_zero hUc hx0 h
  · rcases Rat.mul_eq_zero.1 h with h' | h'
    · exact wt_ne_zero hUr hy0 h'
    · exact hne h'

/-- **Odd extension.** `2k + 1` diagonals and `2k + 1` antidiagonals never cover a grid of
`2k + 3 + 2i` columns and `2k + 1 - 2i` rows. -/
theorem odd_extension_no_cover (k i : Nat) (S1 S2 G D : List Int) (h1 : S1.Nodup)
    (h2 : S2.Nodup) (hl1 : S1.length = 2 * k + 3 + 2 * i) (hl2 : S2.length + 2 * i = 2 * k + 1)
    (hG : G.length = 2 * k + 1) (hD : D.length = 2 * k + 1) :
    ∃ x ∈ S1, ∃ y ∈ S2, x - y ∉ G ∧ x + y ∉ D := by
  refine Classical.byContradiction fun hno => ?_
  have hcov : ∀ x ∈ S1, ∀ y ∈ S2, lp (diagLines G D) x y = 0 := by
    intro x hx y hy
    have h : x - y ∈ G ∨ x + y ∈ D := Classical.byContradiction fun h =>
      hno ⟨x, hx, y, hy, fun hg => h (Or.inl hg), fun he => h (Or.inr he)⟩
    have := lp_diagLines_eq_zero h []
    simpa using this
  have h0 := phi_vanish hcov
  rw [phi_exact (diagLines G D) S1 S2 (2 * (k + 1 + i)) (2 * (k - i)) h1 h2 (by omega)
    (by omega) (by rw [diagLines_length]; omega),
    if_pos (show (diagLines G D).length = 2 * (k + 1 + i) + 2 * (k - i) by
      rw [diagLines_length]; omega), topTable_diagLines, hG, hD] at h0
  exact diag_top_odd_ne k i (by omega) (Rat.intCast_eq_zero_iff.1 h0)

/-! ### The first-order relations of a diagonal cover -/

theorem mulForm_zero_fn (α β : Int) (i j : Nat) : mulForm α β (fun _ _ => 0) i j = 0 := by
  rcases i with _ | i <;> rcases j with _ | j <;> simp only [mulForm] <;> grind

theorem mulForm_smul_apply (α β c : Int) (f : Nat → Nat → Int) (i j : Nat) :
    mulForm α β (fun i j => c * f i j) i j = c * mulForm α β f i j := by
  rcases i with _ | i <;> rcases j with _ | j <;> simp only [mulForm] <;> grind

theorem mulForm_add_smul_apply (α β c : Int) (f g : Nat → Nat → Int) (i j : Nat) :
    mulForm α β (fun i j => f i j + c * g i j) i j = mulForm α β f i j + c * mulForm α β g i j := by
  rcases i with _ | i <;> rcases j with _ | j <;> simp only [mulForm] <;> grind

theorem powForm_smul_apply (α β c : Int) (e : Nat) (f : Nat → Nat → Int) (i j : Nat) :
    powForm α β e (fun i j => c * f i j) i j = c * powForm α β e f i j := by
  induction e generalizing i j with
  | zero => rfl
  | succ e ih =>
    simp only [powForm]
    rw [show powForm α β e (fun i j => c * f i j) = fun i j => c * powForm α β e f i j from
      funext fun i => funext fun j => ih i j]
    exact mulForm_smul_apply α β c _ i j

theorem topTable_antis : ∀ D : List Int,
    topTable (D.map (fun e => (Dir.anti, e))) = powForm 1 1 D.length oneTable
  | [] => rfl
  | e :: D => by
    show mulForm 1 1 (topTable (D.map (fun e => (Dir.anti, e)))) =
      powForm 1 1 (D.length + 1) oneTable
    rw [topTable_antis D]
    rfl

theorem subTable_antis : ∀ (δ : Int) (D : List Int),
    subTable ((δ :: D).map (fun e => (Dir.anti, e))) =
      fun i j => (-(δ + D.sum)) * powForm 1 1 D.length oneTable i j
  | δ, [] => by
    funext i j
    show mulForm 1 1 (fun _ _ => 0) i j - δ * oneTable i j = _
    rw [mulForm_zero_fn]
    simp only [List.sum_nil, List.length_nil, powForm]
    grind
  | δ, δ' :: D => by
    funext i j
    show mulForm 1 1 (subTable ((δ' :: D).map (fun e => (Dir.anti, e)))) i j -
      δ * topTable ((δ' :: D).map (fun e => (Dir.anti, e))) i j = _
    rw [subTable_antis δ' D, mulForm_smul_apply, topTable_antis]
    simp only [List.sum_cons, List.length_cons, powForm]
    grind

theorem topTable_diags (L : List (Dir × Int)) : ∀ G : List Int,
    topTable (G.map (fun g => (Dir.diag, g)) ++ L) = powForm 1 (-1) G.length (topTable L)
  | [] => rfl
  | g :: G => by
    show mulForm 1 (-1) (topTable (G.map (fun g => (Dir.diag, g)) ++ L)) =
      powForm 1 (-1) (G.length + 1) (topTable L)
    rw [topTable_diags L G]
    rfl

theorem subTable_diags (L : List (Dir × Int)) : ∀ (g : Int) (G : List Int),
    subTable ((g :: G).map (fun g => (Dir.diag, g)) ++ L) =
      fun i j => powForm 1 (-1) (G.length + 1) (subTable L) i j +
        (-(g + G.sum)) * powForm 1 (-1) G.length (topTable L) i j
  | g, [] => by
    funext i j
    show mulForm 1 (-1) (subTable L) i j - g * topTable L i j = _
    simp only [List.sum_nil, List.length_nil, powForm]
    grind
  | g, g' :: G => by
    funext i j
    show mulForm 1 (-1) (subTable ((g' :: G).map (fun g => (Dir.diag, g)) ++ L)) i j -
      g * topTable ((g' :: G).map (fun g => (Dir.diag, g)) ++ L) i j = _
    rw [subTable_diags L g' G, mulForm_add_smul_apply, topTable_diags L (g' :: G)]
    simp only [List.sum_cons, List.length_cons, powForm]
    grind

/-- The degree-`4k+1` layer of the product of `2k + 1` diagonals and `2k + 1` antidiagonals. -/
theorem subTable_cover (k : Nat) (g δ : Int) (G' D' : List Int) (hG : G'.length = 2 * k)
    (hD : D'.length = 2 * k) (i j : Nat) :
    subTable (diagLines (g :: G') (δ :: D')) i j =
      (-(δ + D'.sum)) * mulForm 1 (-1) (sq (2 * k)) i j +
        (-(g + G'.sum)) * mulForm 1 1 (sq (2 * k)) i j := by
  unfold diagLines
  simp only [subTable_diags, subTable_antis, topTable_antis, powForm_smul_apply, List.length_cons]
  rw [hG, hD, show powForm 1 1 (2 * k + 1) oneTable = mulForm 1 1 (powForm 1 1 (2 * k) oneTable)
    from rfl, powForm_mulForm]
  rfl

theorem mf_m_10 (k : Nat) :
    mulForm 1 (-1) (sq (2 * k)) (2 * k + 1) (2 * k) = (-1) ^ k * (binom (2 * k) k : Int) := by
  rcases k with _ | k
  · decide
  · rw [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega]
    simp only [mulForm, sqv22, sqv31, Int.pow_succ]
    grind

theorem mf_p_10 (k : Nat) :
    mulForm 1 1 (sq (2 * k)) (2 * k + 1) (2 * k) = (-1) ^ k * (binom (2 * k) k : Int) := by
  rcases k with _ | k
  · decide
  · rw [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega]
    simp only [mulForm, sqv22, sqv31, Int.pow_succ]
    grind

theorem mf_m_01 (k : Nat) :
    mulForm 1 (-1) (sq (2 * k)) (2 * k) (2 * k + 1) = -((-1) ^ k * (binom (2 * k) k : Int)) := by
  rcases k with _ | k
  · decide
  · rw [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega]
    simp only [mulForm, sqv22, sqv13, Int.pow_succ]
    grind

theorem mf_p_01 (k : Nat) :
    mulForm 1 1 (sq (2 * k)) (2 * k) (2 * k + 1) = (-1) ^ k * (binom (2 * k) k : Int) := by
  rcases k with _ | k
  · decide
  · rw [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega]
    simp only [mulForm, sqv22, sqv13, Int.pow_succ]
    grind

theorem sq_odd_top_20 (k : Nat) :
    sq (2 * k + 1) (2 * k + 2) (2 * k) = (-1) ^ k * (binom (2 * k + 1) (k + 1) : Int) := by
  have h := sq_even (2 * k + 1) (k + 1) k
  rw [show 2 * (k + 1) = 2 * k + 2 by omega,
    if_pos (show k + 1 + k = 2 * k + 1 by omega)] at h
  exact h

theorem sq_odd_top_02 (k : Nat) :
    sq (2 * k + 1) (2 * k) (2 * k + 2) = (-1) ^ (k + 1) * (binom (2 * k + 1) k : Int) := by
  have h := sq_even (2 * k + 1) k (k + 1)
  rw [show 2 * (k + 1) = 2 * k + 2 by omega,
    if_pos (show k + (k + 1) = 2 * k + 1 by omega)] at h
  exact h

theorem sq_odd_top_11 (k : Nat) : sq (2 * k + 1) (2 * k + 1) (2 * k + 1) = 0 :=
  sq_odd_x (2 * k + 1) k (2 * k + 1)

theorem rat_cast_combo (a b c d e : Int) (h : (0 : Rat) = (a : Rat) + (b : Rat) * (c : Rat) +
    (d : Rat) * (e : Rat)) : a + b * c + d * e = 0 := by
  rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_add, ← Rat.intCast_add] at h
  exact Rat.intCast_eq_zero_iff.1 h.symm

/-- **First-order relations of a diagonal cover.** If `2k + 1` diagonals `x - y = g` (`g ∈ G`)
and `2k + 1` antidiagonals `x + y = e` (`e ∈ D`) cover a `(2k+2) × (2k+2)` grid `Uc × Ur`,
then `(k+1)(ΣG + ΣD) = (2k+1) ΣUc` and `(k+1)(ΣD - ΣG) = (2k+1) ΣUr`. -/
theorem cover_unica (k : Nat) (Uc Ur G D : List Int) (hUc : Uc.Nodup) (hUr : Ur.Nodup)
    (hc : Uc.length = 2 * k + 2) (hr : Ur.length = 2 * k + 2) (hG : G.length = 2 * k + 1)
    (hD : D.length = 2 * k + 1) (hcov : ∀ x ∈ Uc, ∀ y ∈ Ur, x - y ∈ G ∨ x + y ∈ D) :
    ((k : Int) + 1) * (G.sum + D.sum) = (2 * (k : Int) + 1) * Uc.sum ∧
      ((k : Int) + 1) * (D.sum - G.sum) = (2 * (k : Int) + 1) * Ur.sum := by
  obtain ⟨g, G', rfl⟩ : ∃ g G', G = g :: G' := by
    cases G with
    | nil => simp at hG
    | cons g G' => exact ⟨g, G', rfl⟩
  obtain ⟨δ, D', rfl⟩ : ∃ δ D', D = δ :: D' := by
    cases D with
    | nil => simp at hD
    | cons δ D' => exact ⟨δ, D', rfl⟩
  simp only [List.length_cons] at hG hD
  have hG' : G'.length = 2 * k := by omega
  have hD' : D'.length = 2 * k := by omega
  have hlen : (diagLines (g :: G') (δ :: D')).length = 4 * k + 2 := by
    rw [diagLines_length]; simp only [List.length_cons]; omega
  have htop : topTable (diagLines (g :: G') (δ :: D')) = sq (2 * k + 1) := by
    rw [topTable_diagLines]
    simp only [List.length_cons, hG', hD']
    rfl
  have hvan : ∀ (l : Dir × Int), ∀ x ∈ Uc, ∀ y ∈ Ur,
      lp (l :: diagLines (g :: G') (δ :: D')) x y = 0 := by
    intro l x hx y hy
    have := lp_diagLines_eq_zero (hcov x hx y hy) [l]
    simpa using this
  have key : ∀ l : Dir × Int, (0 : Rat) =
      ((subTable (l :: diagLines (g :: G') (δ :: D')) (2 * k + 1) (2 * k + 1) : Int) : Rat) +
        ((Uc.sum : Int) : Rat) *
          ((topTable (l :: diagLines (g :: G') (δ :: D')) (2 * k + 2) (2 * k + 1) : Int) : Rat) +
        ((Ur.sum : Int) : Rat) *
          ((topTable (l :: diagLines (g :: G') (δ :: D')) (2 * k + 1) (2 * k + 2) : Int) : Rat) := by
    intro l
    have h := phi_first (l :: diagLines (g :: G') (δ :: D')) Uc Ur (2 * k + 1) (2 * k + 1) hUc hUr
      (by omega) (by omega) (by simp only [List.length_cons, hlen]; omega)
    rw [phi_vanish (hvan l), lsum_cast, lsum_cast] at h
    exact h
  have ey := rat_cast_combo _ _ _ _ _ (key (Dir.row, 0))
  have ex := rat_cast_combo _ _ _ _ _ (key (Dir.col, 0))
  have mul_succ (α β : Int) (f : Nat → Nat → Int) (i j : Nat) :
      mulForm α β f (i + 1) (j + 1) = α * f i (j + 1) + β * f (i + 1) j := rfl
  simp only [subTable, topTable, Dir.cx, Dir.cy, mul_succ, htop, subTable_cover k g δ G' D' hG' hD',
    mf_m_10, mf_p_10, mf_m_01, mf_p_01, sq_odd_top_20, sq_odd_top_02, sq_odd_top_11] at ey ex
  -- `ey`: `-E (ΣG + ΣD) + ΣUc (-1)^k C(2k+1, k+1) = 0`;
  -- `ex`: `E (ΣD - ΣG) + ΣUr (-1)^(k+1) C(2k+1, k) = 0`, with `E = (-1)^k C(2k, k)`.
  have hs := negOnePow_ne_zero k
  have hc0 : (binom (2 * k) k : Int) ≠ 0 := binom_int_ne_zero (by omega)
  have habs : ((k : Int) + 1) * (binom (2 * k + 1) (k + 1) : Int) =
      (2 * (k : Int) + 1) * (binom (2 * k) k : Int) := by
    have := binom_absorb (2 * k) k
    exact_mod_cast this
  have hsymm : (binom (2 * k + 1) k : Int) = (binom (2 * k + 1) (k + 1) : Int) := by
    have := binom_symm k (k + 1)
    rw [show k + (k + 1) = 2 * k + 1 by omega] at this
    exact_mod_cast this
  rw [hsymm] at ex
  simp only [Int.pow_succ] at ex
  simp only [List.sum_cons]
  generalize (binom (2 * k) k : Int) = c0 at *
  generalize (binom (2 * k + 1) (k + 1) : Int) = c1 at *
  generalize ((-1 : Int)) ^ k = s at *
  generalize Uc.sum = U at *
  generalize Ur.sum = V at *
  generalize G'.sum = SG at *
  generalize D'.sum = SD at *
  have e1 : s * (U * c1 - c0 * (g + SG + (δ + SD))) = 0 := by grind
  have e2 : s * (c0 * (δ + SD - (g + SG)) - V * c1) = 0 := by grind
  have f1 : U * c1 = c0 * (g + SG + (δ + SD)) := by
    rcases Int.mul_eq_zero.1 e1 with h | h
    · exact absurd h hs
    · omega
  have f2 : c0 * (δ + SD - (g + SG)) = V * c1 := by
    rcases Int.mul_eq_zero.1 e2 with h | h
    · exact absurd h hs
    · omega
  constructor
  · apply Int.eq_of_mul_eq_mul_left hc0
    calc c0 * (((k : Int) + 1) * (g + SG + (δ + SD)))
        = ((k : Int) + 1) * (c0 * (g + SG + (δ + SD))) := by rw [Int.mul_left_comm]
      _ = ((k : Int) + 1) * (U * c1) := by rw [f1]
      _ = U * (((k : Int) + 1) * c1) := by rw [Int.mul_left_comm]
      _ = U * ((2 * (k : Int) + 1) * c0) := by rw [habs]
      _ = c0 * ((2 * (k : Int) + 1) * U) := by grind
  · apply Int.eq_of_mul_eq_mul_left hc0
    calc c0 * (((k : Int) + 1) * (δ + SD - (g + SG)))
        = ((k : Int) + 1) * (c0 * (δ + SD - (g + SG))) := by rw [Int.mul_left_comm]
      _ = ((k : Int) + 1) * (V * c1) := by rw [f2]
      _ = V * (((k : Int) + 1) * c1) := by rw [Int.mul_left_comm]
      _ = V * ((2 * (k : Int) + 1) * c0) := by rw [habs]
      _ = c0 * ((2 * (k : Int) + 1) * V) := by grind

end QueensPlacement4kPlus3
