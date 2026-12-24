module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor12Tops552To576 : List (List Nat) := [
    [5, 5, 5, 5, 6, 6, 6, 15],
    [5, 5, 5, 5, 6, 6, 6, 30],
    [5, 5, 5, 5, 6, 6, 6, 31],
    [5, 5, 5, 5, 6, 6, 7, 30],
    [5, 5, 5, 5, 6, 6, 15, 30],
    [5, 5, 5, 5, 6, 6, 30, 30],
    [5, 5, 5, 5, 6, 6, 30, 31],
    [5, 5, 5, 5, 6, 7, 30, 30],
    [5, 5, 5, 5, 6, 15, 30, 30],
    [5, 5, 5, 5, 6, 30, 30, 30],
    [5, 5, 5, 5, 6, 30, 30, 31],
    [5, 5, 5, 5, 7, 30, 30, 30],
    [5, 5, 5, 5, 15, 30, 30, 30],
    [5, 5, 5, 5, 30, 30, 30, 30],
    [5, 5, 5, 5, 30, 30, 30, 31],
    [5, 5, 5, 6, 6, 6, 6, 6],
    [5, 5, 5, 6, 6, 6, 6, 7],
    [5, 5, 5, 6, 6, 6, 6, 15],
    [5, 5, 5, 6, 6, 6, 6, 30],
    [5, 5, 5, 6, 6, 6, 6, 31],
    [5, 5, 5, 6, 6, 6, 7, 7],
    [5, 5, 5, 6, 6, 6, 7, 15],
    [5, 5, 5, 6, 6, 6, 7, 30],
    [5, 5, 5, 6, 6, 6, 7, 31]]

theorem original328Donor12Tops552To576_checked :
    original328Donor12Tops552To576.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 6, 6] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor12Tops552To576_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
