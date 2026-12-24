module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterFirst3
public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterFirst5
public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterFirst6
public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterFirst7
public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterFirst9
public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterFirst10
public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterFirst11
public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterFirst12
public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterFirst13
public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterFirst14
public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterFirst15

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue

theorem lowDim435OriginalLowerRoster_checked :
    allNonzeroSuffix 3 (List.replicate 4 0) lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro first present
  have choices : upperChoices (List.replicate 4 0) = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15] := by decide +kernel
  rw [choices] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lowDim435OriginalLowerFirst3
  · exact lowDim435OriginalLowerFirst5
  · exact lowDim435OriginalLowerFirst6
  · exact lowDim435OriginalLowerFirst7
  · exact lowDim435OriginalLowerFirst9
  · exact lowDim435OriginalLowerFirst10
  · exact lowDim435OriginalLowerFirst11
  · exact lowDim435OriginalLowerFirst12
  · exact lowDim435OriginalLowerFirst13
  · exact lowDim435OriginalLowerFirst14
  · exact lowDim435OriginalLowerFirst15

#print axioms lowDim435OriginalLowerRoster_checked

end FiniteTopology.HighTarget
