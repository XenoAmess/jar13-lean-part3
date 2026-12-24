module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor12Tops1968To1992 : List (List Nat) := [
    [7, 7, 7, 30, 30, 30, 30, 31],
    [7, 7, 7, 30, 30, 30, 31, 31],
    [7, 7, 7, 30, 30, 31, 31, 31],
    [7, 7, 7, 30, 31, 31, 31, 31],
    [7, 7, 7, 31, 31, 31, 31, 31],
    [7, 7, 15, 15, 15, 15, 15, 15],
    [7, 7, 15, 15, 15, 15, 15, 23],
    [7, 7, 15, 15, 15, 15, 15, 30],
    [7, 7, 15, 15, 15, 15, 15, 31],
    [7, 7, 15, 15, 15, 15, 23, 23],
    [7, 7, 15, 15, 15, 15, 23, 30],
    [7, 7, 15, 15, 15, 15, 23, 31],
    [7, 7, 15, 15, 15, 15, 30, 30],
    [7, 7, 15, 15, 15, 15, 30, 31],
    [7, 7, 15, 15, 15, 15, 31, 31],
    [7, 7, 15, 15, 15, 23, 23, 23],
    [7, 7, 15, 15, 15, 23, 23, 30],
    [7, 7, 15, 15, 15, 23, 23, 31],
    [7, 7, 15, 15, 15, 23, 30, 30],
    [7, 7, 15, 15, 15, 23, 30, 31],
    [7, 7, 15, 15, 15, 23, 31, 31],
    [7, 7, 15, 15, 15, 30, 30, 30],
    [7, 7, 15, 15, 15, 30, 30, 31],
    [7, 7, 15, 15, 15, 30, 31, 31]]

theorem original328Donor12Tops1968To1992_checked :
    original328Donor12Tops1968To1992.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 6, 6] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor12Tops1968To1992_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
