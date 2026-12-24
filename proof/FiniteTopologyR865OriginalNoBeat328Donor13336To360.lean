module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor13Tops336To360 : List (List Nat) := [
    [6, 15, 15, 15, 15, 31, 31, 31],
    [6, 15, 15, 15, 31, 31, 31, 31],
    [6, 15, 15, 31, 31, 31, 31, 31],
    [6, 15, 31, 31, 31, 31, 31, 31],
    [6, 31, 31, 31, 31, 31, 31, 31],
    [7, 7, 7, 7, 7, 7, 7, 7],
    [7, 7, 7, 7, 7, 7, 7, 15],
    [7, 7, 7, 7, 7, 7, 7, 31],
    [7, 7, 7, 7, 7, 7, 15, 15],
    [7, 7, 7, 7, 7, 7, 15, 31],
    [7, 7, 7, 7, 7, 7, 31, 31],
    [7, 7, 7, 7, 7, 15, 15, 15],
    [7, 7, 7, 7, 7, 15, 15, 31],
    [7, 7, 7, 7, 7, 15, 31, 31],
    [7, 7, 7, 7, 7, 31, 31, 31],
    [7, 7, 7, 7, 15, 15, 15, 15],
    [7, 7, 7, 7, 15, 15, 15, 31],
    [7, 7, 7, 7, 15, 15, 31, 31],
    [7, 7, 7, 7, 15, 31, 31, 31],
    [7, 7, 7, 7, 31, 31, 31, 31],
    [7, 7, 7, 15, 15, 15, 15, 15],
    [7, 7, 7, 15, 15, 15, 15, 31],
    [7, 7, 7, 15, 15, 15, 31, 31],
    [7, 7, 7, 15, 15, 31, 31, 31]]

theorem original328Donor13Tops336To360_checked :
    original328Donor13Tops336To360.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 6, 7] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor13Tops336To360_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
