module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor13Tops072To096 : List (List Nat) := [
    [3, 5, 6, 7, 7, 7, 7, 31],
    [3, 5, 6, 7, 7, 7, 15, 15],
    [3, 5, 6, 7, 7, 7, 15, 31],
    [3, 5, 6, 7, 7, 7, 31, 31],
    [3, 5, 6, 7, 7, 15, 15, 15],
    [3, 5, 6, 7, 7, 15, 15, 31],
    [3, 5, 6, 7, 7, 15, 31, 31],
    [3, 5, 6, 7, 7, 31, 31, 31],
    [3, 5, 6, 7, 15, 15, 15, 15],
    [3, 5, 6, 7, 15, 15, 15, 31],
    [3, 5, 6, 7, 15, 15, 31, 31],
    [3, 5, 6, 7, 15, 31, 31, 31],
    [3, 5, 6, 7, 31, 31, 31, 31],
    [3, 5, 6, 15, 15, 15, 15, 15],
    [3, 5, 6, 15, 15, 15, 15, 31],
    [3, 5, 6, 15, 15, 15, 31, 31],
    [3, 5, 6, 15, 15, 31, 31, 31],
    [3, 5, 6, 15, 31, 31, 31, 31],
    [3, 5, 6, 31, 31, 31, 31, 31],
    [5, 5, 5, 5, 6, 6, 6, 6],
    [5, 5, 5, 6, 6, 6, 6, 6],
    [5, 5, 5, 6, 6, 6, 6, 7],
    [5, 5, 5, 6, 6, 6, 6, 15],
    [5, 5, 5, 6, 6, 6, 6, 31]]

theorem original328Donor13Tops072To096_checked :
    original328Donor13Tops072To096.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 6, 7] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor13Tops072To096_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
