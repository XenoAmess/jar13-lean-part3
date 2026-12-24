module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor07Tops216To240 : List (List Nat) := [
    [5, 5, 6, 6, 15, 23, 31, 31],
    [5, 5, 6, 6, 15, 31, 31, 31],
    [5, 5, 6, 6, 31, 31, 31, 31],
    [5, 6, 6, 6, 6, 6, 6, 6],
    [5, 6, 6, 6, 6, 6, 6, 7],
    [5, 6, 6, 6, 6, 6, 6, 15],
    [5, 6, 6, 6, 6, 6, 6, 23],
    [5, 6, 6, 6, 6, 6, 6, 31],
    [5, 6, 6, 6, 6, 6, 7, 7],
    [5, 6, 6, 6, 6, 6, 7, 15],
    [5, 6, 6, 6, 6, 6, 7, 23],
    [5, 6, 6, 6, 6, 6, 7, 31],
    [5, 6, 6, 6, 6, 6, 15, 15],
    [5, 6, 6, 6, 6, 6, 15, 23],
    [5, 6, 6, 6, 6, 6, 15, 31],
    [5, 6, 6, 6, 6, 6, 23, 23],
    [5, 6, 6, 6, 6, 6, 23, 31],
    [5, 6, 6, 6, 6, 6, 31, 31],
    [5, 6, 6, 6, 6, 7, 7, 7],
    [5, 6, 6, 6, 6, 7, 7, 15],
    [5, 6, 6, 6, 6, 7, 7, 23],
    [5, 6, 6, 6, 6, 7, 7, 31],
    [5, 6, 6, 6, 6, 7, 15, 15],
    [5, 6, 6, 6, 6, 7, 15, 23]]

theorem original328Donor07Tops216To240_checked :
    original328Donor07Tops216To240.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 5, 6] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor07Tops216To240_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
