/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QueensPlacement4kPlus3.Box

/-!
# Good placements of at most `4k + 3` queens

The main theorem: a good placement `Q` of at most `4k + 3` queens on the `(4k+3) × (4k+3)` board
has no lonely queen and exactly `2k + 1` defined lines in each direction (`good_placement_dichotomy`).

Proof. Let `a_d` be the number of defined lines of direction `d` and `e` the number of lonely
queens. The defined lines, together with one line through each lonely queen, cover the board.
Since `2 a_d + e ≤ |Q| ≤ 4k + 3`, unless `e = 0` and every `a_d = 2k + 1`, or `e = 1` and every
`a_d = 2k + 1`, these lines can be arranged under one of the arrangements `(2, 1, 1, 0)` of
`alon_no_cover`, which leaves a square uncovered. In the case `e = 1` the grid of undefined columns
and rows, minus the lonely queen, is covered by the `4k + 2` defined diagonals, and
`punctured_grid_no_cover` puts the lonely queen on a defined diagonal.

The companions: `|Q| ∈ {4k+2, 4k+3}` (`good_placement_classification`), the uncovered grid
(`uncovered_grid`), Nica's relations (`nica_relations`) and the centred box of the case
`|Q| = 4k + 2` (`size_4k2_centred`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace QueensPlacement4kPlus3

/-! ### Counting queens by lines -/

theorem countP_eq_one_of_nodup' {a : Int} {l : List Int} (hn : l.Nodup) (ha : a ∈ l) :
    l.countP (fun x => a == x) = 1 :=
  (List.countP_congr (fun x _ => by simp only [beq_iff_eq]; exact eq_comm)).trans
    (countP_eq_one_of_nodup hn ha)

/-- `|l| = ∑_{c ∈ R} #{p ∈ l : key p = c}` when `R` lists every key once. -/
theorem length_eq_nsum_key (d : Dir) {R : List Int} (hR : R.Nodup) :
    ∀ l : List Square, (∀ p ∈ l, d.key p ∈ R) →
      l.length = nsum (fun c => l.countP (fun p => d.key p == c)) R
  | [], _ => by simp only [List.countP_nil, List.length_nil]; exact (nsum_zero R).symm
  | p :: l, h => by
    simp only [List.countP_cons, List.length_cons]
    rw [nsum_add, nsum_ite, countP_eq_one_of_nodup' hR (h p (by simp)),
      ← length_eq_nsum_key d hR l (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem lineCount_pos_mem {Q : List Square} {d : Dir} {c : Int} (h : 0 < lineCount Q d c) :
    ∃ p ∈ Q, d.key p = c := by
  obtain ⟨p, hp, hpc⟩ := List.countP_pos_iff.1 h
  exact ⟨p, hp, by simpa using hpc⟩

theorem lineCount_pos_range {k : Nat} {Q : List Square} (hon : ∀ p ∈ Q, OnBoard k p) {d : Dir}
    {c : Int} (h : 0 < lineCount Q d c) : c ∈ interceptRange k := by
  obtain ⟨p, hp, rfl⟩ := lineCount_pos_mem h
  exact key_mem_interceptRange (hon p hp) d

/-- `|Q| = 2 · (defined lines) + (single lines)` in every direction. -/
theorem card_eq_defined {k : Nat} {Q : List Square} (hQ : IsGood k Q) (d : Dir) :
    Q.length = 2 * definedLines k Q d + singleLines k Q d := by
  obtain ⟨_, hon, hle, _⟩ := hQ
  rw [length_eq_nsum_key d (interceptRange_nodup k) Q
    (fun p hp => key_mem_interceptRange (hon p hp) d)]
  have e : ∀ c ∈ interceptRange k, Q.countP (fun p => d.key p == c) =
      (if lineCount Q d c == 2 then 2 else 0) + (if lineCount Q d c == 1 then 1 else 0) := by
    intro c _
    have h := hle d c
    show lineCount Q d c = _
    rcases (by omega : lineCount Q d c = 0 ∨ lineCount Q d c = 1 ∨ lineCount Q d c = 2)
      with h0 | h0 | h0 <;> rw [h0] <;> rfl
  rw [nsum_congr e, nsum_add, nsum_ite_mul, nsum_ite]
  unfold definedLines singleLines
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]

/-! ### Lonely queens -/

/-- Boolean form of "alone on each of its four lines". -/
def lonelyB (Q : List Square) (q : Square) : Bool :=
  lineCount Q .col (Dir.col.key q) == 1 && lineCount Q .row (Dir.row.key q) == 1 &&
    lineCount Q .diag (Dir.diag.key q) == 1 && lineCount Q .anti (Dir.anti.key q) == 1

theorem lonelyB_iff {Q : List Square} {q : Square} :
    lonelyB Q q = true ↔ ∀ d, lineCount Q d (d.key q) = 1 := by
  simp only [lonelyB, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ d
    cases d <;> assumption
  · intro h
    exact ⟨⟨⟨h .col, h .row⟩, h .diag⟩, h .anti⟩

theorem isLonely_iff {Q : List Square} {q : Square} :
    IsLonely Q q ↔ q ∈ Q ∧ lonelyB Q q = true := by
  unfold IsLonely
  rw [lonelyB_iff]

/-- A queen that is not lonely lies on a defined line. -/
theorem defined_of_not_lonely {Q : List Square} (hle : ∀ d c, lineCount Q d c ≤ 2) {q : Square}
    (hq : q ∈ Q) (hl : ¬ lonelyB Q q = true) : ∃ d, lineCount Q d (d.key q) = 2 := by
  refine Classical.byContradiction fun hno => hl (lonelyB_iff.2 fun d => ?_)
  have h1 := hle d (d.key q)
  have h2 : 0 < lineCount Q d (d.key q) := countP_pos_of_mem hq (by simp)
  have h3 : lineCount Q d (d.key q) ≠ 2 := fun e => hno ⟨d, e⟩
  omega

/-- Two distinct queens on one line make it a line of at least two queens. -/
theorem two_le_lineCount {Q : List Square} {d : Dir} {p q : Square} (hp : p ∈ Q) (hq : q ∈ Q)
    (hne : p ≠ q) (e : d.key p = d.key q) : 2 ≤ lineCount Q d (d.key p) := by
  have h := length_le_of_nodup_subset (l1 := [p, q])
    (l2 := Q.filter (fun r => d.key r == d.key p)) (by simp [hne]) (fun r hr => by
      simp at hr
      rcases hr with rfl | rfl
      · exact List.mem_filter.2 ⟨hp, by simp⟩
      · exact List.mem_filter.2 ⟨hq, by simp [e]⟩)
  have e2 : lineCount Q d (d.key p) = (Q.filter (fun r => d.key r == d.key p)).length :=
    List.countP_eq_length_filter
  rw [e2]
  exact h

/-- Lonely queens lie on distinct single lines of each direction. -/
theorem lonely_le_single {k : Nat} {Q : List Square} (hQ : IsGood k Q) (d : Dir) :
    (Q.filter (lonelyB Q)).length ≤ singleLines k Q d := by
  obtain ⟨hnd, hon, _, _⟩ := hQ
  have hE : (Q.filter (lonelyB Q)).Nodup := nodup_filter _ hnd
  have hinj : ∀ p ∈ Q.filter (lonelyB Q), ∀ q ∈ Q.filter (lonelyB Q),
      d.key p = d.key q → p = q := by
    intro p hp q hq e
    rw [List.mem_filter] at hp hq
    refine Classical.byContradiction fun hne => ?_
    have h1 := (lonelyB_iff.1 hp.2) d
    have h2 := two_le_lineCount hp.1 hq.1 hne e
    omega
  have h := length_le_of_nodup_subset (nodup_map_on hinj hE)
    (l2 := (interceptRange k).filter (fun c => lineCount Q d c == 1)) (fun c hc => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
      rw [List.mem_filter] at hp ⊢
      exact ⟨key_mem_interceptRange (hon p hp.1) d, by simp [(lonelyB_iff.1 hp.2) d]⟩)
  rw [List.length_map] at h
  exact h

/-! ### Covering the board by lines -/

/-- The defined lines of direction `d`. -/
def dl (k : Nat) (Q : List Square) (d : Dir) : List (Dir × Int) :=
  ((interceptRange k).filter (fun c => lineCount Q d c == 2)).map (fun c => (d, c))

/-- All defined lines. -/
def defLines (k : Nat) (Q : List Square) : List (Dir × Int) :=
  dl k Q .col ++ dl k Q .row ++ dl k Q .diag ++ dl k Q .anti

theorem dirCount_map (d' d : Dir) :
    ∀ L : List Int, dirCount (L.map (fun c => (d', c))) d = if d' = d then L.length else 0
  | [] => by simp [dirCount]
  | c :: L => by
    rw [List.map_cons, dirCount_cons, dirCount_map d' d L]
    by_cases h : d' = d <;> simp [h]

theorem dirCount_defLines (k : Nat) (Q : List Square) (d : Dir) :
    dirCount (defLines k Q) d = definedLines k Q d := by
  simp only [defLines, dl, dirCount_append, dirCount_map, definedLines]
  cases d <;> simp

theorem mem_defLines {k : Nat} {Q : List Square} {d : Dir} {c : Int}
    (hc : c ∈ interceptRange k) (h2 : lineCount Q d c = 2) : (d, c) ∈ defLines k Q := by
  have hm : (d, c) ∈ dl k Q d := List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, by simp [h2]⟩, rfl⟩
  simp only [defLines, List.mem_append]
  cases d <;> simp only [hm, true_or, or_true]

theorem exists_spare (cap : Dir → Nat) (B : List (Dir × Int))
    (hlt : dirCount B .col + dirCount B .row + dirCount B .diag + dirCount B .anti <
      cap .col + cap .row + cap .diag + cap .anti) : ∃ d, dirCount B d < cap d := by
  by_cases h1 : dirCount B .col < cap .col
  · exact ⟨_, h1⟩
  by_cases h2 : dirCount B .row < cap .row
  · exact ⟨_, h2⟩
  by_cases h3 : dirCount B .diag < cap .diag
  · exact ⟨_, h3⟩
  by_cases h4 : dirCount B .anti < cap .anti
  · exact ⟨_, h4⟩
  omega

/-- Lines through the points of `E`, one each, can be added to `B` within the capacities `cap`
as long as the total capacity suffices. -/
theorem extend_lines (cap : Dir → Nat) : ∀ (E : List Square) (B : List (Dir × Int)),
    (∀ d, dirCount B d ≤ cap d) →
    E.length + dirCount B .col + dirCount B .row + dirCount B .diag + dirCount B .anti ≤
      cap .col + cap .row + cap .diag + cap .anti →
    ∃ X : List (Dir × Int), (∀ q ∈ E, ∃ l ∈ X, l.1.key q = l.2) ∧
      ∀ d, dirCount (B ++ X) d ≤ cap d
  | [], B, hB, _ => ⟨[], fun q hq => absurd hq List.not_mem_nil, fun d => by
      rw [List.append_nil]; exact hB d⟩
  | q :: E, B, hB, hs => by
    simp only [List.length_cons] at hs
    obtain ⟨d, hd⟩ := exists_spare cap B (by omega)
    have h0 : ∀ d', dirCount ([] : List (Dir × Int)) d' = 0 := fun _ => rfl
    have hB' : ∀ d', dirCount (B ++ [(d, d.key q)]) d' ≤ cap d' := by
      intro d'
      rw [dirCount_append, dirCount_cons, h0]
      by_cases e : d = d'
      · subst e
        simp <;> omega
      · have := hB d'
        simp [e] <;> omega
    have hs' : E.length + dirCount (B ++ [(d, d.key q)]) .col +
        dirCount (B ++ [(d, d.key q)]) .row + dirCount (B ++ [(d, d.key q)]) .diag +
        dirCount (B ++ [(d, d.key q)]) .anti ≤ cap .col + cap .row + cap .diag + cap .anti := by
      simp only [dirCount_append, dirCount_cons, h0]
      cases d <;> simp <;> omega
    obtain ⟨X, hX, hXc⟩ := extend_lines cap E (B ++ [(d, d.key q)]) hB' hs'
    refine ⟨(d, d.key q) :: X, ?_, ?_⟩
    · intro q' hq'
      rcases List.mem_cons.1 hq' with rfl | hq'
      · exact ⟨(d, d.key q'), by simp, rfl⟩
      · obtain ⟨l, hl, he⟩ := hX q' hq'
        exact ⟨l, List.mem_cons_of_mem _ hl, he⟩
    · intro d'
      have := hXc d'
      rwa [List.append_assoc, List.singleton_append] at this

/-- If the defined lines and one line per lonely queen fit an arrangement `(2, 1, 1, 0)`, the
placement is not good. -/
theorem arrangement_contra {k : Nat} {Q : List Square} (hQ : IsGood k Q) (d2 d0 : Dir)
    (h : d2 ≠ d0) (hcap : ∀ d, definedLines k Q d ≤ 2 * k + slot d2 d0 d)
    (htot : (Q.filter (lonelyB Q)).length + (definedLines k Q .col + definedLines k Q .row +
      definedLines k Q .diag + definedLines k Q .anti) ≤ 8 * k + 4) : False := by
  obtain ⟨_, hon, hle, hcov⟩ := hQ
  have hs := slot_sum d2 d0 h
  obtain ⟨X, hX, hXc⟩ := extend_lines (fun d => 2 * k + slot d2 d0 d) (Q.filter (lonelyB Q))
    (defLines k Q) (fun d => by rw [dirCount_defLines]; exact hcap d)
    (by simp only [dirCount_defLines]; omega)
  obtain ⟨p, hp, hpl⟩ := alon_no_cover k d2 d0 h (defLines k Q ++ X) hXc
  have hcovered : ∃ l ∈ defLines k Q ++ X, l.1.key p = l.2 := by
    by_cases hpQ : p ∈ Q
    · by_cases hl : lonelyB Q p = true
      · obtain ⟨l, hl1, hl2⟩ := hX p (List.mem_filter.2 ⟨hpQ, hl⟩)
        exact ⟨l, List.mem_append_right _ hl1, hl2⟩
      · obtain ⟨d, hd⟩ := defined_of_not_lonely hle hpQ hl
        exact ⟨(d, d.key p),
          List.mem_append_left _ (mem_defLines (key_mem_interceptRange hp d) hd), rfl⟩
    · obtain ⟨d, hd⟩ := hcov p hp hpQ
      exact ⟨(d, d.key p),
        List.mem_append_left _ (mem_defLines (key_mem_interceptRange hp d) hd), rfl⟩
  obtain ⟨l, hl, he⟩ := hcovered
  exact hpl l hl he

/-! ### The uncovered grid -/

theorem intRange_append (lo : Int) (m n : Nat) :
    intRange lo (m + n) = intRange lo m ++ intRange (lo + m) n := by
  induction m generalizing lo with
  | zero => simp [intRange]
  | succ m ih =>
    rw [Nat.add_right_comm m 1 n]
    simp only [intRange, List.cons_append]
    rw [ih (lo + 1)]
    have e : lo + 1 + (m : Int) = lo + ((m + 1 : Nat) : Int) := by omega
    rw [e]

theorem interceptRange_split (k : Nat) :
    interceptRange k = intRange (-(4 * (k : Int) + 2)) (2 * k + 1) ++
      (boardRange k ++ intRange (2 * (k : Int) + 2) (2 * k + 1)) := by
  unfold interceptRange boardRange
  rw [show 8 * k + 5 = (2 * k + 1) + ((4 * k + 3) + (2 * k + 1)) by omega, intRange_append,
    intRange_append (-(4 * (k : Int) + 2) + ((2 * k + 1 : Nat) : Int)) (4 * k + 3) (2 * k + 1)]
  have e1 : -(4 * (k : Int) + 2) + ((2 * k + 1 : Nat) : Int) = -(2 * (k : Int) + 1) := by omega
  have e2 : -(4 * (k : Int) + 2) + ((2 * k + 1 : Nat) : Int) + ((4 * k + 3 : Nat) : Int) =
      2 * (k : Int) + 2 := by omega
  rw [e2, e1]

theorem filter_intercept_eq_board {k : Nat} {P : Int → Bool}
    (hP : ∀ c, P c = true → c ∈ boardRange k) :
    (interceptRange k).filter P = (boardRange k).filter P := by
  rw [interceptRange_split, List.filter_append, List.filter_append]
  have h1 : (intRange (-(4 * (k : Int) + 2)) (2 * k + 1)).filter P = [] :=
    List.filter_eq_nil_iff.2 (fun c hc hpc => by
      have := hP c hpc
      rw [mem_intRange] at hc
      rw [mem_boardRange] at this
      omega)
  have h2 : (intRange (2 * (k : Int) + 2) (2 * k + 1)).filter P = [] :=
    List.filter_eq_nil_iff.2 (fun c hc hpc => by
      have := hP c hpc
      rw [mem_intRange] at hc
      rw [mem_boardRange] at this
      omega)
  rw [h1, h2, List.nil_append, List.append_nil]

/-- The defined columns (rows) are columns (rows) of the board. -/
theorem defined_board {k : Nat} {Q : List Square} (hon : ∀ p ∈ Q, OnBoard k p) (d : Dir)
    (hd : d = .col ∨ d = .row) :
    (interceptRange k).filter (fun c => lineCount Q d c == 2) =
      (boardRange k).filter (fun c => lineCount Q d c == 2) := by
  apply filter_intercept_eq_board
  intro c hc
  have h2 : lineCount Q d c = 2 := by simpa using hc
  obtain ⟨p, hp, hpc⟩ := lineCount_pos_mem (by omega : 0 < lineCount Q d c)
  have := onBoard_iff.1 (hon p hp)
  rcases hd with rfl | rfl
  · rw [← hpc]; exact this.1
  · rw [← hpc]; exact this.2

theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_add_not p l
    rw [List.filter_cons, List.filter_cons]
    by_cases h : p a
    · rw [if_pos h, if_neg (by simp [h])]; simp only [List.length_cons]; omega
    · rw [if_neg h, if_pos (by simpa using h)]; simp only [List.length_cons]; omega

theorem sum_filter_add_not (p : Int → Bool) :
    ∀ l : List Int, (l.filter p).sum + (l.filter (fun x => !p x)).sum = l.sum
  | [] => rfl
  | a :: l => by
    have ih := sum_filter_add_not p l
    rw [List.filter_cons, List.filter_cons]
    by_cases h : p a
    · rw [if_pos h, if_neg (by simp [h])]; simp only [List.sum_cons]; omega
    · rw [if_neg h, if_pos (by simpa using h)]; simp only [List.sum_cons]; omega

theorem freeCols_length {k : Nat} {Q : List Square} (hon : ∀ p ∈ Q, OnBoard k p) :
    (freeCols k Q).length + definedLines k Q .col = 4 * k + 3 := by
  have h1 := length_filter_add_not (fun c => lineCount Q .col c == 2) (boardRange k)
  have h2 : (freeCols k Q).length =
      ((boardRange k).filter (fun x => !(lineCount Q .col x == 2))).length := rfl
  have h3 : definedLines k Q .col =
      ((boardRange k).filter (fun c => lineCount Q .col c == 2)).length := by
    unfold definedLines
    rw [defined_board hon .col (Or.inl rfl)]
  have h4 := boardRange_length k
  omega

theorem freeRows_length {k : Nat} {Q : List Square} (hon : ∀ p ∈ Q, OnBoard k p) :
    (freeRows k Q).length + definedLines k Q .row = 4 * k + 3 := by
  have h1 := length_filter_add_not (fun c => lineCount Q .row c == 2) (boardRange k)
  have h2 : (freeRows k Q).length =
      ((boardRange k).filter (fun x => !(lineCount Q .row x == 2))).length := rfl
  have h3 : definedLines k Q .row =
      ((boardRange k).filter (fun c => lineCount Q .row c == 2)).length := by
    unfold definedLines
    rw [defined_board hon .row (Or.inr rfl)]
  have h4 := boardRange_length k
  omega

theorem freeCols_sum {k : Nat} {Q : List Square} (hon : ∀ p ∈ Q, OnBoard k p) :
    (freeCols k Q).sum = -definedSum k Q .col := by
  have h1 := sum_filter_add_not (fun c => lineCount Q .col c == 2) (boardRange k)
  have h2 : (freeCols k Q).sum =
      ((boardRange k).filter (fun x => !(lineCount Q .col x == 2))).sum := rfl
  have h3 : definedSum k Q .col = ((boardRange k).filter (fun c => lineCount Q .col c == 2)).sum := by
    unfold definedSum
    rw [defined_board hon .col (Or.inl rfl)]
  have h4 := boardRange_sum k
  omega

theorem freeRows_sum {k : Nat} {Q : List Square} (hon : ∀ p ∈ Q, OnBoard k p) :
    (freeRows k Q).sum = -definedSum k Q .row := by
  have h1 := sum_filter_add_not (fun c => lineCount Q .row c == 2) (boardRange k)
  have h2 : (freeRows k Q).sum =
      ((boardRange k).filter (fun x => !(lineCount Q .row x == 2))).sum := rfl
  have h3 : definedSum k Q .row = ((boardRange k).filter (fun c => lineCount Q .row c == 2)).sum := by
    unfold definedSum
    rw [defined_board hon .row (Or.inr rfl)]
  have h4 := boardRange_sum k
  omega

theorem mem_freeCols {k : Nat} {Q : List Square} {x : Int} :
    x ∈ freeCols k Q ↔ x ∈ boardRange k ∧ lineCount Q .col x ≠ 2 := by
  unfold freeCols
  rw [List.mem_filter]
  simp

theorem mem_freeRows {k : Nat} {Q : List Square} {y : Int} :
    y ∈ freeRows k Q ↔ y ∈ boardRange k ∧ lineCount Q .row y ≠ 2 := by
  unfold freeRows
  rw [List.mem_filter]
  simp

/-- A square of the uncovered grid on a defined line lies on a defined diagonal. -/
theorem grid_diag {k : Nat} {Q : List Square} {x y : Int} (hx : x ∈ freeCols k Q)
    (hy : y ∈ freeRows k Q) {d : Dir} (hd : lineCount Q d (d.key (x, y)) = 2) :
    x - y ∈ (interceptRange k).filter (fun c => lineCount Q .diag c == 2) ∨
      x + y ∈ (interceptRange k).filter (fun c => lineCount Q .anti c == 2) := by
  rw [mem_freeCols] at hx
  rw [mem_freeRows] at hy
  have hp : OnBoard k (x, y) := onBoard_iff.2 ⟨hx.1, hy.1⟩
  cases d with
  | col => exact absurd hd hx.2
  | row => exact absurd hd hy.2
  | diag =>
    left
    exact List.mem_filter.2 ⟨key_mem_interceptRange hp .diag, by simp only [Dir.key] at hd; simp [hd]⟩
  | anti =>
    right
    exact List.mem_filter.2 ⟨key_mem_interceptRange hp .anti, by simp only [Dir.key] at hd; simp [hd]⟩

/-- The square cases: `e ≤ 1` and every direction has `2k + 1` defined lines. -/
theorem surviving {k : Nat} {Q : List Square} (hQ : IsGood k Q) (hlen : Q.length ≤ 4 * k + 3) :
    (Q.filter (lonelyB Q)).length ≤ 1 ∧ ∀ d, definedLines k Q d = 2 * k + 1 := by
  have hc := lonely_le_single hQ
  have hq := card_eq_defined hQ
  have q1 := hq .col
  have q2 := hq .row
  have q3 := hq .diag
  have q4 := hq .anti
  have c1 := hc .col
  have c2 := hc .row
  have c3 := hc .diag
  have c4 := hc .anti
  -- at most one lonely queen
  have he : (Q.filter (lonelyB Q)).length ≤ 1 := by
    refine Nat.le_of_not_lt fun h2 => arrangement_contra hQ .col .row (by decide) ?_ ?_
    · intro d; cases d <;> simp [slot] <;> omega
    · omega
  refine ⟨he, ?_⟩
  -- every direction has at least `2k + 1` defined lines
  have hge : ∀ d0, 2 * k + 1 ≤ definedLines k Q d0 := by
    intro d0
    refine Nat.le_of_not_lt fun hlt => ?_
    cases d0 with
    | col =>
      refine arrangement_contra hQ .row .col (by decide) ?_ ?_
      · intro d; cases d <;> simp [slot] <;> omega
      · omega
    | row =>
      refine arrangement_contra hQ .col .row (by decide) ?_ ?_
      · intro d; cases d <;> simp [slot] <;> omega
      · omega
    | diag =>
      refine arrangement_contra hQ .col .diag (by decide) ?_ ?_
      · intro d; cases d <;> simp [slot] <;> omega
      · omega
    | anti =>
      refine arrangement_contra hQ .col .anti (by decide) ?_ ?_
      · intro d; cases d <;> simp [slot] <;> omega
      · omega
  intro d
  have := hge d
  cases d <;> omega

/-- The uncovered grid in the square cases. -/
theorem grid_facts {k : Nat} {Q : List Square} (hQ : IsGood k Q) (hlen : Q.length ≤ 4 * k + 3) :
    (freeCols k Q).length = 2 * k + 2 ∧ (freeRows k Q).length = 2 * k + 2 ∧
      ((interceptRange k).filter (fun c => lineCount Q .diag c == 2)).length = 2 * k + 1 ∧
      ((interceptRange k).filter (fun c => lineCount Q .anti c == 2)).length = 2 * k + 1 := by
  obtain ⟨_, ha⟩ := surviving hQ hlen
  have h1 := freeCols_length hQ.2.1
  have h2 := freeRows_length hQ.2.1
  have a1 := ha .col
  have a2 := ha .row
  exact ⟨by omega, by omega, ha .diag, ha .anti⟩

/-- **Lonely-queen exclusion and `2k + 1` defined lines.** A good placement of at most `4k + 3`
queens has no lonely queen and exactly `2k + 1` defined lines in each direction. -/
theorem good_placement_dichotomy (k : Nat) (Q : List Square) (hQ : IsGood k Q) :
    4 * k + 4 ≤ Q.length ∨ ((∀ q, ¬ IsLonely Q q) ∧ ∀ d, definedLines k Q d = 2 * k + 1) := by
  rcases Nat.lt_or_ge Q.length (4 * k + 4) with hlen | hlen
  · right
    have hlen' : Q.length ≤ 4 * k + 3 := by omega
    obtain ⟨he, ha⟩ := surviving hQ hlen'
    refine ⟨?_, ha⟩
    -- no lonely queen
    have hE0 : (Q.filter (lonelyB Q)).length = 0 := by
      refine Nat.le_zero.1 (Nat.le_of_not_lt fun h1 => ?_)
      have hE1 : (Q.filter (lonelyB Q)).length = 1 := by omega
      obtain ⟨q0, hq0⟩ : ∃ q0, Q.filter (lonelyB Q) = [q0] := by
        revert hE1
        cases Q.filter (lonelyB Q) with
        | nil => intro h; simp at h
        | cons q0 t =>
          cases t with
          | nil => intro _; exact ⟨q0, rfl⟩
          | cons _ _ => intro h; simp at h
      have hq0m : q0 ∈ Q.filter (lonelyB Q) := by rw [hq0]; simp
      rw [List.mem_filter] at hq0m
      have hl0 := lonelyB_iff.1 hq0m.2
      have hon := hQ.2.1
      have hle := hQ.2.2.1
      have hcov := hQ.2.2.2
      obtain ⟨g1, g2, g3, g4⟩ := grid_facts hQ hlen'
      have hb0 := onBoard_iff.1 (hon q0 hq0m.1)
      have hx0 : q0.1 ∈ freeCols k Q := mem_freeCols.2 ⟨hb0.1, by
        have := hl0 .col; simp only [Dir.key] at this; omega⟩
      have hy0 : q0.2 ∈ freeRows k Q := mem_freeRows.2 ⟨hb0.2, by
        have := hl0 .row; simp only [Dir.key] at this; omega⟩
      have hgrid := punctured_grid_no_cover k (freeCols k Q) (freeRows k Q)
        ((interceptRange k).filter (fun c => lineCount Q .diag c == 2))
        ((interceptRange k).filter (fun c => lineCount Q .anti c == 2)) q0.1 q0.2
        (nodup_filter _ (boardRange_nodup k)) (nodup_filter _ (boardRange_nodup k)) g1 g2 g3 g4
        hx0 hy0 (fun x hx y hy hne => by
          have hp : OnBoard k (x, y) :=
            onBoard_iff.2 ⟨(mem_freeCols.1 hx).1, (mem_freeRows.1 hy).1⟩
          by_cases hpQ : (x, y) ∈ Q
          · have hnl : ¬ lonelyB Q (x, y) = true := by
              intro hl
              have : (x, y) ∈ Q.filter (lonelyB Q) := List.mem_filter.2 ⟨hpQ, hl⟩
              rw [hq0] at this
              simp only [List.mem_singleton] at this
              exact hne (by rw [this])
            obtain ⟨d, hd⟩ := defined_of_not_lonely hle hpQ hnl
            exact grid_diag hx hy hd
          · obtain ⟨d, hd⟩ := hcov (x, y) hp hpQ
            exact grid_diag hx hy hd)
      rcases hgrid with h | h
      · have := hl0 .diag
        simp only [Dir.key] at this
        rw [List.mem_filter] at h
        simp [this] at h
      · have := hl0 .anti
        simp only [Dir.key] at this
        rw [List.mem_filter] at h
        simp [this] at h
    intro q hq
    rw [isLonely_iff] at hq
    have : q ∈ Q.filter (lonelyB Q) := List.mem_filter.2 hq
    rw [List.eq_nil_of_length_eq_zero hE0] at this
    simp at this
  · exact Or.inl hlen

/-- The square cases have no lonely queen. -/
theorem no_lonely {k : Nat} {Q : List Square} (hQ : IsGood k Q) (hlen : Q.length ≤ 4 * k + 3) :
    ∀ q ∈ Q, ¬ lonelyB Q q = true := by
  rcases good_placement_dichotomy k Q hQ with h | h
  · exact absurd h (by omega)
  · intro q hq hl
    exact h.1 q (isLonely_iff.2 ⟨hq, hl⟩)

/-- **Size classification.** A good placement of at most `4k + 3` queens has either `4k + 2`
queens, every line holding `0` or `2` of them, or `4k + 3` queens, with exactly one line holding a
single queen in each direction. -/
theorem good_placement_classification (k : Nat) (Q : List Square) (hQ : IsGood k Q) :
    4 * k + 4 ≤ Q.length ∨
      (Q.length = 4 * k + 2 ∧ ∀ d c, lineCount Q d c = 0 ∨ lineCount Q d c = 2) ∨
      (Q.length = 4 * k + 3 ∧ ∀ d, singleLines k Q d = 1) := by
  rcases Nat.lt_or_ge Q.length (4 * k + 4) with hlen | hlen
  · right
    have hlen' : Q.length ≤ 4 * k + 3 := by omega
    obtain ⟨_, ha⟩ := surviving hQ hlen'
    have hq := card_eq_defined hQ
    have hon := hQ.2.1
    have hle := hQ.2.2.1
    rcases Nat.lt_or_ge Q.length (4 * k + 3) with hlt | hge
    · left
      have hs : ∀ d, singleLines k Q d = 0 := by
        intro d; have := hq d; have := ha d; omega
      refine ⟨by have := hq .col; have := ha .col; omega, fun d c => ?_⟩
      have h2 := hle d c
      refine Classical.byContradiction fun hno => ?_
      have h1 : lineCount Q d c = 1 := by omega
      have hc : c ∈ interceptRange k := lineCount_pos_range (d := d) hon (by omega)
      have : 0 < singleLines k Q d :=
        List.length_pos_of_mem (List.mem_filter.2 ⟨hc, by simp [h1]⟩)
      have := hs d
      omega
    · right
      refine ⟨by omega, fun d => ?_⟩
      have := hq d; have := ha d; omega
  · exact Or.inl hlen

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
  rcases Nat.lt_or_ge Q.length (4 * k + 4) with hlen | hlen
  · right
    have hlen' : Q.length ≤ 4 * k + 3 := by omega
    obtain ⟨g1, g2, g3, g4⟩ := grid_facts hQ hlen'
    have hnl := no_lonely hQ hlen'
    obtain ⟨_, ha⟩ := surviving hQ hlen'
    have hon := hQ.2.1
    have hle := hQ.2.2.1
    have hcov := hQ.2.2.2
    refine ⟨g1, g2, g3, g4, ?_, ?_⟩
    · intro p hp q hq hpx hpy hqx hqy
      refine Classical.byContradiction fun hne => ?_
      -- two queens of `U` lie on two distinct single columns
      have hp1 : lineCount Q .col p.1 = 1 := by
        have := hle .col p.1
        have h0 : 0 < lineCount Q .col p.1 := countP_pos_of_mem hp (by simp [Dir.key])
        have := (mem_freeCols.1 hpx).2
        omega
      have hq1 : lineCount Q .col q.1 = 1 := by
        have := hle .col q.1
        have h0 : 0 < lineCount Q .col q.1 := countP_pos_of_mem hq (by simp [Dir.key])
        have := (mem_freeCols.1 hqx).2
        omega
      have hcol : p.1 ≠ q.1 := by
        intro e
        have := two_le_lineCount (d := .col) hp hq hne e
        simp only [Dir.key] at this
        omega
      have hs : 2 ≤ singleLines k Q .col := by
        have := length_le_of_nodup_subset (l1 := [p.1, q.1])
          (l2 := (interceptRange k).filter (fun c => lineCount Q .col c == 1)) (by simp [hcol])
          (fun c hc => by
            simp at hc
            rcases hc with rfl | rfl
            · exact List.mem_filter.2 ⟨key_mem_interceptRange (hon p hp) .col, by simp [hp1]⟩
            · exact List.mem_filter.2 ⟨key_mem_interceptRange (hon q hq) .col, by simp [hq1]⟩)
        exact this
      have := card_eq_defined hQ .col
      have := ha .col
      omega
    · intro x hx y hy
      have hp : OnBoard k (x, y) := onBoard_iff.2 ⟨(mem_freeCols.1 hx).1, (mem_freeRows.1 hy).1⟩
      by_cases hpQ : (x, y) ∈ Q
      · obtain ⟨d, hd⟩ := defined_of_not_lonely hle hpQ (hnl _ hpQ)
        exact grid_diag hx hy hd
      · obtain ⟨d, hd⟩ := hcov (x, y) hp hpQ
        exact grid_diag hx hy hd
  · exact Or.inl hlen

/-- **Nica's relations.** For a good placement of at most `4k + 3` queens, the sums `A`, `B`,
`G`, `D` of the intercepts of the defined columns, rows, diagonals and antidiagonals satisfy
`(2k+1) A = -(k+1)(G + D)` and `(2k+1) B = (k+1)(G - D)`. -/
theorem nica_relations (k : Nat) (Q : List Square) (hQ : IsGood k Q) :
    4 * k + 4 ≤ Q.length ∨
      ((2 * (k : Int) + 1) * definedSum k Q .col =
          -(((k : Int) + 1) * (definedSum k Q .diag + definedSum k Q .anti)) ∧
        (2 * (k : Int) + 1) * definedSum k Q .row =
          ((k : Int) + 1) * (definedSum k Q .diag - definedSum k Q .anti)) := by
  rcases uncovered_grid k Q hQ with h | ⟨g1, g2, g3, g4, _, hcov⟩
  · exact Or.inl h
  · right
    have hon := hQ.2.1
    obtain ⟨u1, u2⟩ := cover_unica k (freeCols k Q) (freeRows k Q)
      ((interceptRange k).filter (fun c => lineCount Q .diag c == 2))
      ((interceptRange k).filter (fun c => lineCount Q .anti c == 2))
      (nodup_filter _ (boardRange_nodup k)) (nodup_filter _ (boardRange_nodup k)) g1 g2 g3 g4 hcov
    have s1 := freeCols_sum hon (k := k)
    have s2 := freeRows_sum hon (k := k)
    change ((k : Int) + 1) * (definedSum k Q .diag + definedSum k Q .anti) =
      (2 * (k : Int) + 1) * (freeCols k Q).sum at u1
    change ((k : Int) + 1) * (definedSum k Q .anti - definedSum k Q .diag) =
      (2 * (k : Int) + 1) * (freeRows k Q).sum at u2
    rw [s1] at u1
    rw [s2] at u2
    constructor
    · rw [u1, Int.mul_neg, Int.neg_neg]
    · have e : definedSum k Q .diag - definedSum k Q .anti =
          -(definedSum k Q .anti - definedSum k Q .diag) := by omega
      rw [e, Int.mul_neg, u2, Int.mul_neg, Int.neg_neg]

/-! ### The case `|Q| = 4k + 2` -/

theorem isum_sub {α : Type} (f g : α → Int) :
    ∀ l : List α, isum (fun x => f x - g x) l = isum f l - isum g l
  | [] => rfl
  | a :: l => by simp only [isum, isum_sub f g l]; omega

/-- `∑_{q ∈ Q} key q = 2 · (sum of the defined intercepts)` when every line holds `0` or `2`
queens. -/
theorem key_sum {k : Nat} {Q : List Square} (hon : ∀ p ∈ Q, OnBoard k p)
    (h02 : ∀ d c, lineCount Q d c = 0 ∨ lineCount Q d c = 2) (d : Dir) :
    isum (fun q => d.key q) Q = 2 * definedSum k Q d := by
  have hsw := isum_countP_swap (fun c q => d.key q == c) (fun c => c) (interceptRange k) Q
  have e1 : ∀ q ∈ Q, isum (fun c => c) ((interceptRange k).filter (fun c => d.key q == c)) =
      d.key q := by
    intro q hq
    have h1 : ∀ c ∈ interceptRange k, (if (d.key q == c) then c else 0) =
        (if (d.key q == c) then d.key q else 0) := by
      intro c _
      by_cases h : d.key q = c
      · subst h; rfl
      · simp [h]
    rw [← isum_ite_filter, isum_congr h1, isum_ite, countP_eq_one_of_nodup' (interceptRange_nodup k)
        (key_mem_interceptRange (hon q hq) d)]
    simp
  have e2 : ∀ c ∈ interceptRange k, c * ((Q.countP (fun q => d.key q == c) : Nat) : Int) =
      if lineCount Q d c == 2 then c + c else 0 := by
    intro c _
    show c * ((lineCount Q d c : Nat) : Int) = _
    rcases h02 d c with h | h <;> rw [h] <;> simp <;> omega
  rw [isum_congr e2, isum_ite_filter, isum_add, isum_id] at hsw
  rw [← isum_congr e1, ← hsw]
  unfold definedSum
  omega

theorem exists_min : ∀ {l : List Int}, l ≠ [] → ∃ a ∈ l, ∀ x ∈ l, a ≤ x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun x hx => by simp at hx; omega⟩
  | a :: b :: l, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min (l := b :: l) (by simp)
    by_cases h : a ≤ m
    · refine ⟨a, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hmin x hx; omega
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact hmin x hx

theorem exists_max : ∀ {l : List Int}, l ≠ [] → ∃ b ∈ l, ∀ x ∈ l, x ≤ b
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun x hx => by simp at hx; omega⟩
  | a :: b :: l, _ => by
    obtain ⟨m, hm, hmax⟩ := exists_max (l := b :: l) (by simp)
    by_cases h : m ≤ a
    · refine ⟨a, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hmax x hx; omega
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact hmax x hx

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
  by_cases hsz : Q.length = 4 * k + 2
  · right
    have hon := hQ.2.1
    have h02 : ∀ d c, lineCount Q d c = 0 ∨ lineCount Q d c = 2 := by
      rcases good_placement_classification k Q hQ with h | h | h
      · exact absurd h (by omega)
      · exact h.2
      · exact absurd h.1 (by omega)
    obtain ⟨n1, n2⟩ := (nica_relations k Q hQ).resolve_left (by omega)
    obtain ⟨g1, g2, g3, g4, _, hcov⟩ := (uncovered_grid k Q hQ).resolve_left (by omega)
    have kc : isum Prod.fst Q = 2 * definedSum k Q .col := key_sum hon h02 .col
    have kr : isum Prod.snd Q = 2 * definedSum k Q .row := key_sum hon h02 .row
    have hd : isum (fun p : Square => p.1 - p.2) Q = 2 * definedSum k Q .diag :=
      key_sum hon h02 .diag
    have ha : isum (fun p : Square => p.1 + p.2) Q = 2 * definedSum k Q .anti :=
      key_sum hon h02 .anti
    rw [isum_sub Prod.fst Prod.snd, kc, kr, ← Int.mul_sub] at hd
    rw [isum_add Prod.fst Prod.snd, kc, kr, ← Int.mul_add] at ha
    have hG := Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) hd.symm
    have hD := Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) ha.symm
    rw [hG, hD] at n1 n2
    have hA : definedSum k Q .col = 0 := by
      have : (4 * (k : Int) + 3) * definedSum k Q .col = 0 := by
        simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.one_mul,
          Int.mul_one, Int.neg_add, Int.mul_neg] at n1 ⊢
        omega
      rcases Int.mul_eq_zero.1 this with h | h
      · omega
      · exact h
    have hB : definedSum k Q .row = 0 := by
      have : (4 * (k : Int) + 3) * definedSum k Q .row = 0 := by
        simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.one_mul,
          Int.mul_one] at n2 ⊢
        omega
      rcases Int.mul_eq_zero.1 this with h | h
      · omega
      · exact h
    have hG0 : definedSum k Q .diag = 0 := by omega
    have hD0 : definedSum k Q .anti = 0 := by omega
    have hsc : (freeCols k Q).sum = 0 := by
      have := freeCols_sum hon (k := k) (Q := Q); omega
    have hsr : (freeRows k Q).sum = 0 := by
      have := freeRows_sum hon (k := k) (Q := Q); omega
    have hbox : ∀ a b a' b', a ∈ freeCols k Q → b ∈ freeCols k Q → a' ∈ freeRows k Q →
        b' ∈ freeRows k Q → (∀ x ∈ freeCols k Q, a ≤ x ∧ x ≤ b) →
        (∀ y ∈ freeRows k Q, a' ≤ y ∧ y ≤ b') →
        a + b = 0 ∧ a' + b' = 0 ∧ a = a' ∧ a - a' ∈
          (interceptRange k).filter (fun c => lineCount Q .diag c == 2) ∧
          a + b' ∈ (interceptRange k).filter (fun c => lineCount Q .anti c == 2) := by
      intro a b a' b' ha hb ha' hb' hx hy
      obtain ⟨c1, c2, _, _⟩ := diagonal_cover_centre_sums k (freeCols k Q) (freeRows k Q)
        ((interceptRange k).filter (fun c => lineCount Q .diag c == 2))
        ((interceptRange k).filter (fun c => lineCount Q .anti c == 2)) a b a' b'
        (nodup_filter _ (boardRange_nodup k)) (nodup_filter _ (boardRange_nodup k)) g1 g2 g3 g4
        hcov ha hb ha' hb' hx hy
      obtain ⟨sq, cd, ca, _⟩ := diagonal_cover_box k (freeCols k Q) (freeRows k Q)
        ((interceptRange k).filter (fun c => lineCount Q .diag c == 2))
        ((interceptRange k).filter (fun c => lineCount Q .anti c == 2)) a b a' b'
        (nodup_filter _ (boardRange_nodup k)) (nodup_filter _ (boardRange_nodup k)) g1 g2 g3 g4
        hcov ha hb ha' hb' hx hy
      rw [hsc] at c1
      rw [hsr] at c2
      have e1 : a + b = 0 := by
        rcases Int.mul_eq_zero.1 c1.symm with h | h
        · omega
        · exact h
      have e2 : a' + b' = 0 := by
        rcases Int.mul_eq_zero.1 c2.symm with h | h
        · omega
        · exact h
      exact ⟨e1, e2, by omega, cd, ca⟩
    -- a box exists
    have hne1 : freeCols k Q ≠ [] := fun e => by rw [e] at g1; simp at g1
    have hne2 : freeRows k Q ≠ [] := fun e => by rw [e] at g2; simp at g2
    obtain ⟨a, ha, ham⟩ := exists_min hne1
    obtain ⟨b, hb, hbm⟩ := exists_max hne1
    obtain ⟨a', ha', ham'⟩ := exists_min hne2
    obtain ⟨b', hb', hbm'⟩ := exists_max hne2
    obtain ⟨e1, e2, e3, cd, ca⟩ := hbox a b a' b' ha hb ha' hb' (fun x hx => ⟨ham x hx, hbm x hx⟩)
      (fun y hy => ⟨ham' y hy, hbm' y hy⟩)
    have hd0 : a - a' = 0 := by omega
    have ha0 : a + b' = 0 := by omega
    rw [hd0] at cd
    rw [ha0] at ca
    rw [List.mem_filter] at cd ca
    refine ⟨fun d => ?_, by simpa using cd.2, by simpa using ca.2, hsc, hsr,
      fun a b a' b' ha hb ha' hb' hx hy => ?_⟩
    · cases d
      · exact hA
      · exact hB
      · exact hG0
      · exact hD0
    · obtain ⟨f1, f2, f3, _, _⟩ := hbox a b a' b' ha hb ha' hb' hx hy
      exact ⟨f1, f2, f3⟩
  · exact Or.inl hsz

end QueensPlacement4kPlus3
