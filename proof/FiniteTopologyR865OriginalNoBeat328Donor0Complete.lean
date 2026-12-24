module

public import FiniteTopologyR865OriginalNoBeat328Donor0000To024
public import FiniteTopologyR865OriginalNoBeat328Donor0024To048
public import FiniteTopologyR865OriginalNoBeat328Donor0048To066

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor0Tops : List (List Nat) := original328Donor0Tops000To024 ++ original328Donor0Tops024To048 ++ original328Donor0Tops048To066

theorem original328Donor0Tops_checked :
    original328Donor0Tops.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0,0,0,3,3] ++ tops))) = true := by
  simp only [original328Donor0Tops, List.all_append, original328Donor0Tops000To024_checked, original328Donor0Tops024To048_checked, original328Donor0Tops048To066_checked, Bool.and_self]

#print axioms original328Donor0Tops_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
