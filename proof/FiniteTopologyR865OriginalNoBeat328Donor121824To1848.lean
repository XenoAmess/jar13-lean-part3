module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor12Tops1824To1848 : List (List Nat) := [
    [6, 15, 15, 15, 15, 15, 15, 23],
    [6, 15, 15, 15, 15, 15, 15, 30],
    [6, 15, 15, 15, 15, 15, 15, 31],
    [6, 15, 15, 15, 15, 15, 23, 23],
    [6, 15, 15, 15, 15, 15, 23, 30],
    [6, 15, 15, 15, 15, 15, 23, 31],
    [6, 15, 15, 15, 15, 15, 30, 30],
    [6, 15, 15, 15, 15, 15, 30, 31],
    [6, 15, 15, 15, 15, 15, 31, 31],
    [6, 15, 15, 15, 15, 23, 23, 23],
    [6, 15, 15, 15, 15, 23, 23, 30],
    [6, 15, 15, 15, 15, 23, 23, 31],
    [6, 15, 15, 15, 15, 23, 30, 30],
    [6, 15, 15, 15, 15, 23, 30, 31],
    [6, 15, 15, 15, 15, 23, 31, 31],
    [6, 15, 15, 15, 15, 30, 30, 30],
    [6, 15, 15, 15, 15, 30, 30, 31],
    [6, 15, 15, 15, 15, 30, 31, 31],
    [6, 15, 15, 15, 15, 31, 31, 31],
    [6, 15, 15, 15, 23, 23, 23, 30],
    [6, 15, 15, 15, 23, 23, 23, 31],
    [6, 15, 15, 15, 23, 23, 30, 30],
    [6, 15, 15, 15, 23, 23, 30, 31],
    [6, 15, 15, 15, 23, 23, 31, 31]]

theorem original328Donor12Tops1824To1848_checked :
    original328Donor12Tops1824To1848.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 6, 6] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor12Tops1824To1848_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
