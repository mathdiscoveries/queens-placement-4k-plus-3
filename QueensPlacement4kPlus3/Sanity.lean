/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import QueensPlacement4kPlus3.Basic

/-!
# Sanity checks

Positive and negative tests of every definition of `Challenge.lean`, and a hypothesis-satisfiability witness for
every theorem: an instance of all of its hypotheses. The placement theorems are witnessed by the
four corner queens of the `3 × 3` board (`k = 0`), a good placement of `4 = 4k + 4` queens; the
punctured-grid, cover, box and centre-sum theorems by the `2 × 2` grid `{0, 1}²` covered by the
diagonal `x - y = 0` and the antidiagonal `x + y = 1`. The odd-extension witness uses
`[0, 1, 2] × [0]` and the Alon witness uses the empty line list.

Generated and checked by AI systems.
-/

public section

namespace QueensPlacement4kPlus3

/-! ### A good placement: the four corners of the `3 × 3` board -/

theorem corners_good : IsGood 0 [(-1, -1), (-1, 1), (1, -1), (1, 1)] := by
  have hon : ∀ p ∈ ([(-1, -1), (-1, 1), (1, -1), (1, 1)] : List Square), OnBoard 0 p := by
    unfold OnBoard; decide
  refine ⟨by decide, hon, fun d c => ?_, fun p hp hpQ => ?_⟩
  · by_cases hc : c ∈ interceptRange 0
    · revert c
      cases d <;> decide
    · have h0 : ¬ 0 < lineCount [(-1, -1), (-1, 1), (1, -1), (1, 1)] d c :=
        fun h => hc (lineCount_pos_range hon h)
      omega
  · have hb := onBoard_iff.1 hp
    have key : ∀ x ∈ boardRange 0, ∀ y ∈ boardRange 0,
        (x, y) ∉ ([(-1, -1), (-1, 1), (1, -1), (1, 1)] : List Square) →
        lineCount [(-1, -1), (-1, 1), (1, -1), (1, 1)] .col x = 2 ∨
          lineCount [(-1, -1), (-1, 1), (1, -1), (1, 1)] .row y = 2 ∨
          lineCount [(-1, -1), (-1, 1), (1, -1), (1, 1)] .diag (x - y) = 2 ∨
          lineCount [(-1, -1), (-1, 1), (1, -1), (1, 1)] .anti (x + y) = 2 := by decide
    rcases key p.1 hb.1 p.2 hb.2 hpQ with h | h | h | h
    · exact ⟨.col, h⟩
    · exact ⟨.row, h⟩
    · exact ⟨.diag, h⟩
    · exact ⟨.anti, h⟩

/-! ### Definition tests -/

theorem key_diag_pos : Dir.key Dir.diag (3, 1) = 2 := by decide
theorem key_anti_neg : Dir.key Dir.anti (3, 1) ≠ 2 := by decide

theorem onBoard_pos : OnBoard 1 (3, -3) := by unfold OnBoard; decide
theorem onBoard_neg : ¬ OnBoard 1 (4, 0) := by unfold OnBoard; decide

theorem lineCount_pos : lineCount [(0, 0), (0, 1)] Dir.col 0 = 2 := by decide
theorem lineCount_neg : lineCount [(0, 0), (0, 1)] Dir.row 0 ≠ 2 := by decide

theorem isGood_neg : ¬ IsGood 0 [] := by
  intro h
  obtain ⟨d, hd⟩ := h.2.2.2 (0, 0) (by unfold OnBoard; decide) (by decide)
  cases d <;> exact absurd hd (by decide)

theorem isLonely_pos : IsLonely [(0, 0)] (0, 0) :=
  ⟨by decide, fun d => by cases d <;> decide⟩
theorem isLonely_neg : ¬ IsLonely [(0, 0), (0, 1)] (0, 0) :=
  fun h => absurd (h.2 .col) (by decide)

theorem intRange_pos : intRange 0 3 = [0, 1, 2] := by decide
theorem intRange_neg : intRange 0 3 ≠ [0, 1] := by decide

theorem boardRange_pos : boardRange 0 = [-1, 0, 1] := by decide
theorem boardRange_neg : boardRange 0 ≠ [0] := by decide

theorem interceptRange_pos : interceptRange 0 = [-2, -1, 0, 1, 2] := by decide
theorem interceptRange_neg : interceptRange 0 ≠ [] := by decide

theorem definedLines_pos : definedLines 0 [(-1, -1), (-1, 1), (1, -1), (1, 1)] Dir.col = 2 := by
  decide
theorem definedLines_neg : definedLines 0 [(-1, -1), (-1, 1), (1, -1), (1, 1)] Dir.diag ≠ 2 := by
  decide

theorem singleLines_pos : singleLines 0 [(-1, -1), (-1, 1), (1, -1), (1, 1)] Dir.diag = 2 := by
  decide
theorem singleLines_neg : singleLines 0 [(-1, -1), (-1, 1), (1, -1), (1, 1)] Dir.col ≠ 1 := by
  decide

theorem definedSum_pos : definedSum 0 [(-1, -1), (-1, 1), (1, -1), (1, 1)] Dir.col = 0 := by
  decide
theorem definedSum_neg : definedSum 0 [(0, 0), (0, 1)] Dir.col ≠ 1 := by decide

theorem freeCols_pos : freeCols 0 [(-1, -1), (-1, 1), (1, -1), (1, 1)] = [0] := by decide
theorem freeCols_neg : freeCols 0 [(-1, -1), (-1, 1), (1, -1), (1, 1)] ≠ [] := by decide

theorem freeRows_pos : freeRows 0 [(-1, -1), (-1, 1), (1, -1), (1, 1)] = [0] := by decide
theorem freeRows_neg : freeRows 0 [(-1, -1), (-1, 1), (1, -1), (1, 1)] ≠ [] := by decide

theorem gridPoints_pos : gridPoints [0, 1] [2] = [(0, 2), (1, 2)] := by decide
theorem gridPoints_neg : gridPoints [0] [1] ≠ [] := by decide

theorem boxBoundary_pos : boxBoundary 0 2 0 2 (0, 1) = true := by decide
theorem boxBoundary_neg : boxBoundary 0 2 0 2 (1, 1) ≠ true := by decide

theorem binom_pos' : binom 4 2 = 6 := by decide
theorem binom_neg : binom 4 2 ≠ 5 := by decide

theorem mulForm_pos : mulForm 1 1 oneTable 1 0 = 1 := by decide
theorem mulForm_neg : mulForm 1 1 oneTable 1 1 ≠ 1 := by decide

theorem oneTable_pos : oneTable 0 0 = 1 := by decide
theorem oneTable_neg : oneTable 1 0 ≠ 1 := by decide

theorem powForm_pos : powForm 1 1 2 oneTable 1 1 = 2 := by decide
theorem powForm_neg : powForm 1 1 2 oneTable 2 0 ≠ 2 := by decide

theorem slopeCoeff_pos : slopeCoeff 1 1 1 1 3 1 = 1 := by decide
theorem slopeCoeff_neg : slopeCoeff 1 1 1 1 2 2 ≠ 1 := by decide

theorem slot_pos : slot Dir.col Dir.row Dir.col = 2 := by decide
theorem slot_neg : slot Dir.col Dir.row Dir.row ≠ 2 := by decide

/-! ### Hypothesis-satisfiability witnesses -/

theorem slopeCoeff_closed_forms_nonvacuous : ∃ _ : Nat, True := ⟨0, trivial⟩

theorem slopeCoeff_arrangement_ne_zero_nonvacuous :
    ∃ (_ : Nat) (d2 d0 : Dir) (_ : d2 ≠ d0), True :=
  ⟨0, .col, .row, by decide, trivial⟩

theorem slopeCoeff_balanced_nonvacuous : ∃ _ : Nat, True := ⟨0, trivial⟩

theorem diag_top_mid_nonvacuous : ∃ _ : Nat, True := ⟨0, trivial⟩

theorem diag_top_odd_nonvacuous : ∃ (k i j : Nat) (_ : i + j = k), True :=
  ⟨0, 0, 0, rfl, trivial⟩

theorem alon_no_cover_nonvacuous :
    ∃ (k : Nat) (d2 d0 : Dir) (_ : d2 ≠ d0) (ls : List (Dir × Int))
      (_ : ∀ d, ls.countP (fun l => l.1 == d) ≤ 2 * k + slot d2 d0 d), True :=
  ⟨0, .col, .row, by decide, [], fun _ => Nat.zero_le _, trivial⟩

theorem punctured_grid_no_cover_nonvacuous :
    ∃ (k : Nat) (Uc Ur G D : List Int) (x0 y0 : Int) (_ : Uc.Nodup) (_ : Ur.Nodup)
      (_ : Uc.length = 2 * k + 2) (_ : Ur.length = 2 * k + 2) (_ : G.length = 2 * k + 1)
      (_ : D.length = 2 * k + 1) (_ : x0 ∈ Uc) (_ : y0 ∈ Ur)
      (_ : ∀ x ∈ Uc, ∀ y ∈ Ur, (x, y) ≠ (x0, y0) → x - y ∈ G ∨ x + y ∈ D), True :=
  ⟨0, [0, 1], [0, 1], [0], [1], 0, 0, by decide, by decide, rfl, rfl, rfl, rfl, by decide,
    by decide, by decide, trivial⟩

theorem odd_extension_no_cover_nonvacuous :
    ∃ (k i : Nat) (S1 S2 G D : List Int) (_ : S1.Nodup) (_ : S2.Nodup)
      (_ : S1.length = 2 * k + 3 + 2 * i) (_ : S2.length + 2 * i = 2 * k + 1)
      (_ : G.length = 2 * k + 1) (_ : D.length = 2 * k + 1), True :=
  ⟨0, 0, [0, 1, 2], [0], [0], [0], by decide, by decide, rfl, rfl, rfl, rfl, trivial⟩

theorem cover_unica_nonvacuous :
    ∃ (k : Nat) (Uc Ur G D : List Int) (_ : Uc.Nodup) (_ : Ur.Nodup)
      (_ : Uc.length = 2 * k + 2) (_ : Ur.length = 2 * k + 2) (_ : G.length = 2 * k + 1)
      (_ : D.length = 2 * k + 1) (_ : ∀ x ∈ Uc, ∀ y ∈ Ur, x - y ∈ G ∨ x + y ∈ D), True :=
  ⟨0, [0, 1], [0, 1], [0], [1], by decide, by decide, rfl, rfl, rfl, rfl, by decide, trivial⟩

theorem diagonal_cover_box_nonvacuous :
    ∃ (k : Nat) (Uc Ur G D : List Int) (a b a' b' : Int) (_ : Uc.Nodup) (_ : Ur.Nodup)
      (_ : Uc.length = 2 * k + 2) (_ : Ur.length = 2 * k + 2) (_ : G.length = 2 * k + 1)
      (_ : D.length = 2 * k + 1) (_ : ∀ x ∈ Uc, ∀ y ∈ Ur, x - y ∈ G ∨ x + y ∈ D)
      (_ : a ∈ Uc) (_ : b ∈ Uc) (_ : a' ∈ Ur) (_ : b' ∈ Ur)
      (_ : ∀ x ∈ Uc, a ≤ x ∧ x ≤ b) (_ : ∀ y ∈ Ur, a' ≤ y ∧ y ≤ b'), True :=
  ⟨0, [0, 1], [0, 1], [0], [1], 0, 1, 0, 1, by decide, by decide, rfl, rfl, rfl, rfl, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩

theorem diagonal_cover_centre_sums_nonvacuous :
    ∃ (k : Nat) (Uc Ur G D : List Int) (a b a' b' : Int) (_ : Uc.Nodup) (_ : Ur.Nodup)
      (_ : Uc.length = 2 * k + 2) (_ : Ur.length = 2 * k + 2) (_ : G.length = 2 * k + 1)
      (_ : D.length = 2 * k + 1) (_ : ∀ x ∈ Uc, ∀ y ∈ Ur, x - y ∈ G ∨ x + y ∈ D)
      (_ : a ∈ Uc) (_ : b ∈ Uc) (_ : a' ∈ Ur) (_ : b' ∈ Ur)
      (_ : ∀ x ∈ Uc, a ≤ x ∧ x ≤ b) (_ : ∀ y ∈ Ur, a' ≤ y ∧ y ≤ b'), True :=
  ⟨0, [0, 1], [0, 1], [0], [1], 0, 1, 0, 1, by decide, by decide, rfl, rfl, rfl, rfl, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩

theorem good_placement_dichotomy_nonvacuous :
    ∃ (k : Nat) (Q : List Square) (_ : IsGood k Q), True := ⟨0, _, corners_good, trivial⟩

theorem good_placement_classification_nonvacuous :
    ∃ (k : Nat) (Q : List Square) (_ : IsGood k Q), True := ⟨0, _, corners_good, trivial⟩

theorem uncovered_grid_nonvacuous :
    ∃ (k : Nat) (Q : List Square) (_ : IsGood k Q), True := ⟨0, _, corners_good, trivial⟩

theorem nica_relations_nonvacuous :
    ∃ (k : Nat) (Q : List Square) (_ : IsGood k Q), True := ⟨0, _, corners_good, trivial⟩

theorem dir_ctorIdx_col : Dir.ctorIdx Dir.col = 0 := rfl

theorem dir_ctorIdx_row_ne_zero : Dir.ctorIdx Dir.row ≠ 0 := by decide

theorem size_4k2_centred_nonvacuous :
    ∃ (k : Nat) (Q : List Square) (_ : IsGood k Q), True := ⟨0, _, corners_good, trivial⟩

end QueensPlacement4kPlus3
