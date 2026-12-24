module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor01Tops408To432 : List (List Nat) := [
    [6, 7, 15, 15, 31, 31, 31, 31],
    [6, 7, 15, 23, 31, 31, 31, 31],
    [6, 7, 15, 31, 31, 31, 31, 31],
    [6, 7, 31, 31, 31, 31, 31, 31],
    [6, 15, 15, 15, 15, 15, 15, 15],
    [6, 15, 15, 15, 15, 15, 15, 23],
    [6, 15, 15, 15, 15, 15, 15, 31],
    [6, 15, 15, 15, 15, 15, 23, 23],
    [6, 15, 15, 15, 15, 15, 23, 31],
    [6, 15, 15, 15, 15, 15, 31, 31],
    [6, 15, 15, 15, 15, 23, 23, 23],
    [6, 15, 15, 15, 15, 23, 23, 31],
    [6, 15, 15, 15, 15, 23, 31, 31],
    [6, 15, 15, 15, 15, 31, 31, 31],
    [6, 15, 15, 15, 23, 23, 23, 31],
    [6, 15, 15, 15, 23, 23, 31, 31],
    [6, 15, 15, 15, 23, 31, 31, 31],
    [6, 15, 15, 15, 31, 31, 31, 31],
    [6, 15, 15, 23, 23, 31, 31, 31],
    [6, 15, 15, 23, 31, 31, 31, 31],
    [6, 15, 15, 31, 31, 31, 31, 31],
    [6, 15, 23, 31, 31, 31, 31, 31],
    [6, 15, 31, 31, 31, 31, 31, 31],
    [6, 31, 31, 31, 31, 31, 31, 31]]

theorem original328Donor01Tops408To432_checked :
    original328Donor01Tops408To432.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 3, 5] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor01Tops408To432_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
