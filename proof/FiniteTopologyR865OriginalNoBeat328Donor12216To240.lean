module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor12Tops216To240 : List (List Nat) := [
    [3, 5, 5, 7, 7, 30, 30, 30],
    [3, 5, 5, 7, 7, 30, 30, 31],
    [3, 5, 5, 7, 7, 30, 31, 31],
    [3, 5, 5, 7, 15, 15, 15, 30],
    [3, 5, 5, 7, 15, 15, 23, 30],
    [3, 5, 5, 7, 15, 15, 30, 30],
    [3, 5, 5, 7, 15, 15, 30, 31],
    [3, 5, 5, 7, 15, 23, 30, 30],
    [3, 5, 5, 7, 15, 23, 30, 31],
    [3, 5, 5, 7, 15, 30, 30, 30],
    [3, 5, 5, 7, 15, 30, 30, 31],
    [3, 5, 5, 7, 15, 30, 31, 31],
    [3, 5, 5, 7, 30, 30, 30, 30],
    [3, 5, 5, 7, 30, 30, 30, 31],
    [3, 5, 5, 7, 30, 30, 31, 31],
    [3, 5, 5, 7, 30, 31, 31, 31],
    [3, 5, 5, 15, 15, 15, 15, 30],
    [3, 5, 5, 15, 15, 15, 23, 30],
    [3, 5, 5, 15, 15, 15, 30, 30],
    [3, 5, 5, 15, 15, 15, 30, 31],
    [3, 5, 5, 15, 15, 23, 23, 30],
    [3, 5, 5, 15, 15, 23, 30, 30],
    [3, 5, 5, 15, 15, 23, 30, 31],
    [3, 5, 5, 15, 15, 30, 30, 30]]

theorem original328Donor12Tops216To240_checked :
    original328Donor12Tops216To240.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 6, 6] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor12Tops216To240_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
