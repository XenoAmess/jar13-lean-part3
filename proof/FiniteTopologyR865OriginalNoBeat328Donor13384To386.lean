module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor13Tops384To386 : List (List Nat) := [
    [15, 31, 31, 31, 31, 31, 31, 31],
    [31, 31, 31, 31, 31, 31, 31, 31]]

theorem original328Donor13Tops384To386_checked :
    original328Donor13Tops384To386.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 6, 7] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor13Tops384To386_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
