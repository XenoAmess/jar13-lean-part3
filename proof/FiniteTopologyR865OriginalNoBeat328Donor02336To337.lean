module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor02Tops336To337 : List (List Nat) := [
    [5, 6, 31, 31, 31, 31, 31, 31]]

theorem original328Donor02Tops336To337_checked :
    original328Donor02Tops336To337.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 3, 6] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor02Tops336To337_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
