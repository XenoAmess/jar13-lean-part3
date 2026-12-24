module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor07Tops576To600 : List (List Nat) := [
    [6, 6, 7, 31, 31, 31, 31, 31],
    [6, 6, 15, 15, 15, 15, 15, 15],
    [6, 6, 15, 15, 15, 15, 15, 23],
    [6, 6, 15, 15, 15, 15, 15, 31],
    [6, 6, 15, 15, 15, 15, 23, 23],
    [6, 6, 15, 15, 15, 15, 23, 31],
    [6, 6, 15, 15, 15, 15, 31, 31],
    [6, 6, 15, 15, 15, 23, 23, 23],
    [6, 6, 15, 15, 15, 23, 23, 31],
    [6, 6, 15, 15, 15, 23, 31, 31],
    [6, 6, 15, 15, 15, 31, 31, 31],
    [6, 6, 15, 15, 23, 23, 23, 23],
    [6, 6, 15, 15, 23, 23, 23, 31],
    [6, 6, 15, 15, 23, 23, 31, 31],
    [6, 6, 15, 15, 23, 31, 31, 31],
    [6, 6, 15, 15, 31, 31, 31, 31],
    [6, 6, 15, 23, 23, 23, 23, 23],
    [6, 6, 15, 23, 23, 23, 23, 31],
    [6, 6, 15, 23, 23, 23, 31, 31],
    [6, 6, 15, 23, 23, 31, 31, 31],
    [6, 6, 15, 23, 31, 31, 31, 31],
    [6, 6, 15, 31, 31, 31, 31, 31],
    [6, 6, 23, 23, 23, 23, 23, 23],
    [6, 6, 23, 23, 23, 23, 23, 31]]

theorem original328Donor07Tops576To600_checked :
    original328Donor07Tops576To600.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 5, 6] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor07Tops576To600_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
