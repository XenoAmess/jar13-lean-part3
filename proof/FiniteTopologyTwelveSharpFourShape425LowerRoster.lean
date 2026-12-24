module

public import FiniteTopologySortedLayerWideSupportBanks
public import FiniteTopologySortedLayerCertifiedLowerRoster
public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterData

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open HighTarget

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def shape425LowerRoster : List Rows := [[0, 0, 0, 0, 14, 31], [0, 0, 0, 0, 15, 15], [0, 0, 0, 0, 14, 15], [0, 0, 0, 0, 15, 14], [0, 0, 0, 0, 12, 31], [0, 0, 0, 0, 13, 14], [0, 0, 0, 0, 12, 15], [0, 0, 0, 0, 12, 30], [0, 0, 0, 0, 14, 14], [0, 0, 0, 0, 15, 12], [0, 0, 0, 0, 9, 14], [0, 0, 0, 0, 11, 12], [0, 0, 0, 0, 12, 14], [0, 0, 0, 0, 14, 12], [0, 0, 0, 0, 3, 12], [0, 0, 0, 0, 10, 12], [0, 0, 0, 0, 12, 12]]

def shape425RosterTest (initial : Rows) : Bool :=
  (shape425LowerRoster.any fun row => row == initial) || !minimumColumnsSorted 4 2 initial

theorem shape425BaseChoices : upperChoices [0, 0, 0, 0] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15] := by decide +kernel

theorem shape425RosterFirst03 : allNonzeroSuffix 1 [0, 0, 0, 0, 3] shape425RosterTest = true := by
  decide +kernel

theorem shape425RosterFirst05 : allNonzeroSuffix 1 [0, 0, 0, 0, 5] shape425RosterTest = true := by
  decide +kernel

theorem shape425RosterFirst06 : allNonzeroSuffix 1 [0, 0, 0, 0, 6] shape425RosterTest = true := by
  decide +kernel

theorem shape425RosterFirst07 : allNonzeroSuffix 1 [0, 0, 0, 0, 7] shape425RosterTest = true := by
  decide +kernel

theorem shape425RosterFirst09 : allNonzeroSuffix 1 [0, 0, 0, 0, 9] shape425RosterTest = true := by
  decide +kernel

theorem shape425RosterFirst10 : allNonzeroSuffix 1 [0, 0, 0, 0, 10] shape425RosterTest = true := by
  decide +kernel

theorem shape425RosterFirst11 : allNonzeroSuffix 1 [0, 0, 0, 0, 11] shape425RosterTest = true := by
  decide +kernel

theorem shape425RosterFirst12 : allNonzeroSuffix 1 [0, 0, 0, 0, 12] shape425RosterTest = true := by
  decide +kernel

theorem shape425RosterFirst13 : allNonzeroSuffix 1 [0, 0, 0, 0, 13] shape425RosterTest = true := by
  decide +kernel

theorem shape425RosterFirst14 : allNonzeroSuffix 1 [0, 0, 0, 0, 14] shape425RosterTest = true := by
  decide +kernel

theorem shape425RosterFirst15 : allNonzeroSuffix 1 [0, 0, 0, 0, 15] shape425RosterTest = true := by
  decide +kernel

theorem shape425LowerRoster_checked : allNonzeroSuffix 2 (List.replicate 4 0) shape425RosterTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro mask member
  change mask ∈ upperChoices [0, 0, 0, 0] at member
  simp only [shape425BaseChoices, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shape425RosterFirst03
  · exact shape425RosterFirst05
  · exact shape425RosterFirst06
  · exact shape425RosterFirst07
  · exact shape425RosterFirst09
  · exact shape425RosterFirst10
  · exact shape425RosterFirst11
  · exact shape425RosterFirst12
  · exact shape425RosterFirst13
  · exact shape425RosterFirst14
  · exact shape425RosterFirst15

theorem wideSupport425_of_checked_lower_blocks {bankFor : Rows → RelabelBank}
    (checked : ∀ initial ∈ shape425LowerRoster,
      wideSupportLowerBlock 4 2 5 (bankFor initial) initial = true) :
    wideSupportReplayBanks 4 2 5 bankFor = true := by
  have verified := lowerBlockTest_of_certifiedRoster shape425LowerRoster_checked checked
  unfold wideSupportReplayBanks
  rw [allWithoutDownBeat_eq] at verified ⊢
  apply List.all_eq_true.mpr
  intro initial present
  have accepted := List.all_eq_true.mp verified initial present
  split
  · rename_i both
    obtain ⟨minimum, columns⟩ := Bool.and_eq_true_iff.mp both
    simpa only [minimum, columns, Bool.not_true, Bool.false_or] using accepted
  · rfl

#print axioms shape425LowerRoster_checked
#print axioms wideSupport425_of_checked_lower_blocks

end FiniteTopology.SortedLayerCatalogue
