module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor03Tops144To155 : List (List Nat) := [
    [5, 6, 7, 15, 15, 15, 31, 31],
    [5, 6, 7, 15, 15, 31, 31, 31],
    [5, 6, 7, 15, 31, 31, 31, 31],
    [5, 6, 7, 31, 31, 31, 31, 31],
    [5, 6, 15, 15, 15, 15, 15, 15],
    [5, 6, 15, 15, 15, 15, 15, 31],
    [5, 6, 15, 15, 15, 15, 31, 31],
    [5, 6, 15, 15, 15, 31, 31, 31],
    [5, 6, 15, 15, 31, 31, 31, 31],
    [5, 6, 15, 31, 31, 31, 31, 31],
    [5, 6, 31, 31, 31, 31, 31, 31]]

theorem original328Donor03Tops144To155_checked :
    original328Donor03Tops144To155.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 3, 7] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor03Tops144To155_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
