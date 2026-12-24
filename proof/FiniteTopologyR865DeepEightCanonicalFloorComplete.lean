module

public import FiniteTopologyR865DeepEightCanonicalFloor00To16
public import FiniteTopologyR865DeepEightCanonicalFloor16To32
public import FiniteTopologyR865DeepEightCanonicalFloor32To48
public import FiniteTopologyR865DeepEightCanonicalFloor48To57

import all FiniteTopologyCategoryDepthSupport

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightDeep

open Topology MarkedOrder DeepEightCatalogue WeakTwoBlockDrop

set_option maxRecDepth 16000
set_option maxHeartbeats 0

/-- The fixed pair witnesses certify the target ordinary floor on all
original two-beat marked representatives. -/
theorem original_two_beat_cases_floor_checks :
    (twoBeatCases.map CheckedCase.rows).all (fun row =>
      R490FloorChecks.branchFloorCheck 12 5
        (R490FloorChecks.vertexDeletionRows row (12 : Fin 13))) = true := by
  obtain ⟨case00, case01, case02, case03, case04, case05, case06, case07, case08, case09, case10, case11, case12, case13, case14, case15⟩ := two_beat_case_00_through_16_floor_checks
  obtain ⟨case16, case17, case18, case19, case20, case21, case22, case23, case24, case25, case26, case27, case28, case29, case30, case31⟩ := two_beat_case_16_through_32_floor_checks
  obtain ⟨case32, case33, case34, case35, case36, case37, case38, case39, case40, case41, case42, case43, case44, case45, case46, case47⟩ := two_beat_case_32_through_48_floor_checks
  obtain ⟨case48, case49, case50, case51, case52, case53, case54, case55, case56⟩ := two_beat_case_48_through_57_floor_checks
  simp only [twoBeatCases, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    case00, case01, case02, case03, case04, case05, case06, case07,
    case08, case09, case10, case11, case12, case13, case14, case15,
    case16, case17, case18, case19, case20, case21, case22, case23,
    case24, case25, case26, case27, case28, case29, case30, case31,
    case32, case33, case34, case35, case36, case37, case38, case39,
    case40, case41, case42, case43, case44, case45, case46, case47,
    case48, case49, case50, case51, case52, case53, case54, case55,
    case56, Bool.and_self]

theorem original_two_beat_cases_target_floor (entry : CheckedCase) (listed : entry ∈ twoBeatCases)
    (target : StrictOrder 13 entry.rows) {b j : Nat}
    (actual : HasAtlasProfile (ofRows target 12) 8 2 b j) :
    5 ≤ b := by
  let _ : Fintype (ofRows target 12).Point := inferInstanceAs (Fintype (Fin 13))
  let _ : DecidableEq (ofRows target 12).Point := inferInstanceAs (DecidableEq (Fin 13))
  obtain ⟨_, _, _, endpoints⟩ := actual
  obtain ⟨_, _, after⟩ := endpoints.holds
  have checked := List.all_eq_true.mp original_two_beat_cases_floor_checks entry.rows
    (List.mem_map.mpr ⟨entry, listed, rfl⟩)
  let mark : Fin 13 := 12
  let deleted := R490FloorChecks.vertexDeletionRows_strictOrder target mark
  let standard := deleteMarkOrderIso target deleted mark (by
    intro a c
    have same : mark.succAbove a = mark.succAbove c ↔ a = c := Fin.succAbove_right_injective.eq_iff
    have edge := R490FloorChecks.vertexDeletionRows_strict entry.rows mark a c
    change (mark.succAbove a = mark.succAbove c ∨
      strict entry.rows (mark.succAbove a).val (mark.succAbove c).val = true) ↔
      (a = c ∨ strict (R490FloorChecks.vertexDeletionRows entry.rows mark) a.val c.val = true)
    rw [same, edge])
  exact R490FloorChecks.branchFloorCheck_sound deleted checked
    (after.1.1.of_homotopyEquiv (lowerSetHomeomorph standard).toHomotopyEquiv)

#print axioms original_two_beat_cases_floor_checks
#print axioms original_two_beat_cases_target_floor

end FiniteTopology.WeakTwoThirteenEightDeep
