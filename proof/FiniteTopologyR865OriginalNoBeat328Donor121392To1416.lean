module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor12Tops1392To1416 : List (List Nat) := [
    [5, 30, 30, 30, 30, 31, 31, 31],
    [5, 30, 30, 30, 31, 31, 31, 31],
    [5, 30, 30, 31, 31, 31, 31, 31],
    [5, 30, 31, 31, 31, 31, 31, 31],
    [5, 31, 31, 31, 31, 31, 31, 31],
    [6, 6, 6, 6, 6, 6, 6, 6],
    [6, 6, 6, 6, 6, 6, 6, 7],
    [6, 6, 6, 6, 6, 6, 6, 15],
    [6, 6, 6, 6, 6, 6, 6, 30],
    [6, 6, 6, 6, 6, 6, 6, 31],
    [6, 6, 6, 6, 6, 6, 7, 7],
    [6, 6, 6, 6, 6, 6, 7, 15],
    [6, 6, 6, 6, 6, 6, 7, 30],
    [6, 6, 6, 6, 6, 6, 7, 31],
    [6, 6, 6, 6, 6, 6, 15, 15],
    [6, 6, 6, 6, 6, 6, 15, 23],
    [6, 6, 6, 6, 6, 6, 15, 30],
    [6, 6, 6, 6, 6, 6, 15, 31],
    [6, 6, 6, 6, 6, 6, 30, 30],
    [6, 6, 6, 6, 6, 6, 30, 31],
    [6, 6, 6, 6, 6, 6, 31, 31],
    [6, 6, 6, 6, 6, 7, 7, 7],
    [6, 6, 6, 6, 6, 7, 7, 15],
    [6, 6, 6, 6, 6, 7, 7, 30]]

theorem original328Donor12Tops1392To1416_checked :
    original328Donor12Tops1392To1416.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 6, 6] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor12Tops1392To1416_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
