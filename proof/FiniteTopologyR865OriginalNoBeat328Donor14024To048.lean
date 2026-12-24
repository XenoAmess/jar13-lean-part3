module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor14Tops024To048 : List (List Nat) := [
    [3, 5, 6, 6, 6, 6, 7, 15],
    [3, 5, 6, 6, 6, 6, 15, 15],
    [3, 5, 6, 6, 6, 7, 7, 7],
    [3, 5, 6, 6, 6, 7, 7, 15],
    [3, 5, 6, 6, 6, 7, 15, 15],
    [3, 5, 6, 6, 6, 15, 15, 15],
    [3, 5, 6, 6, 7, 7, 7, 7],
    [3, 5, 6, 6, 7, 7, 7, 15],
    [3, 5, 6, 6, 7, 7, 15, 15],
    [3, 5, 6, 6, 7, 15, 15, 15],
    [3, 5, 6, 6, 15, 15, 15, 15],
    [3, 5, 6, 7, 7, 7, 7, 7],
    [3, 5, 6, 7, 7, 7, 7, 15],
    [3, 5, 6, 7, 7, 7, 15, 15],
    [3, 5, 6, 7, 7, 15, 15, 15],
    [3, 5, 6, 7, 15, 15, 15, 15],
    [3, 5, 6, 15, 15, 15, 15, 15],
    [5, 5, 5, 5, 6, 6, 6, 6],
    [5, 5, 5, 6, 6, 6, 6, 6],
    [5, 5, 5, 6, 6, 6, 6, 7],
    [5, 5, 5, 6, 6, 6, 6, 15],
    [5, 5, 5, 6, 6, 6, 7, 7],
    [5, 5, 5, 6, 6, 6, 7, 15],
    [5, 5, 5, 6, 6, 6, 15, 15]]

theorem original328Donor14Tops024To048_checked :
    original328Donor14Tops024To048.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 6, 15] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor14Tops024To048_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
