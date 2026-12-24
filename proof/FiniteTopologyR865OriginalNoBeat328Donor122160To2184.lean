module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor12Tops2160To2184 : List (List Nat) := [
    [15, 15, 30, 30, 30, 31, 31, 31],
    [15, 15, 30, 30, 31, 31, 31, 31],
    [15, 15, 30, 31, 31, 31, 31, 31],
    [15, 15, 31, 31, 31, 31, 31, 31],
    [15, 23, 30, 30, 30, 30, 30, 30],
    [15, 23, 30, 30, 30, 30, 30, 31],
    [15, 23, 30, 30, 30, 30, 31, 31],
    [15, 23, 30, 30, 30, 31, 31, 31],
    [15, 23, 30, 30, 31, 31, 31, 31],
    [15, 23, 30, 31, 31, 31, 31, 31],
    [15, 23, 31, 31, 31, 31, 31, 31],
    [15, 30, 30, 30, 30, 30, 30, 30],
    [15, 30, 30, 30, 30, 30, 30, 31],
    [15, 30, 30, 30, 30, 30, 31, 31],
    [15, 30, 30, 30, 30, 31, 31, 31],
    [15, 30, 30, 30, 31, 31, 31, 31],
    [15, 30, 30, 31, 31, 31, 31, 31],
    [15, 30, 31, 31, 31, 31, 31, 31],
    [15, 31, 31, 31, 31, 31, 31, 31],
    [30, 30, 30, 30, 30, 30, 30, 30],
    [30, 30, 30, 30, 30, 30, 30, 31],
    [30, 30, 30, 30, 30, 30, 31, 31],
    [30, 30, 30, 30, 30, 31, 31, 31],
    [30, 30, 30, 30, 31, 31, 31, 31]]

theorem original328Donor12Tops2160To2184_checked :
    original328Donor12Tops2160To2184.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 6, 6] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor12Tops2160To2184_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
