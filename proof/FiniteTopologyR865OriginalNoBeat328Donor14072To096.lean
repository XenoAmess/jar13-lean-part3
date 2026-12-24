module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor14Tops072To096 : List (List Nat) := [
    [5, 6, 6, 6, 6, 15, 15, 15],
    [5, 6, 6, 6, 7, 7, 7, 7],
    [5, 6, 6, 6, 7, 7, 7, 15],
    [5, 6, 6, 6, 7, 7, 15, 15],
    [5, 6, 6, 6, 7, 15, 15, 15],
    [5, 6, 6, 6, 15, 15, 15, 15],
    [5, 6, 6, 7, 7, 7, 7, 7],
    [5, 6, 6, 7, 7, 7, 7, 15],
    [5, 6, 6, 7, 7, 7, 15, 15],
    [5, 6, 6, 7, 7, 15, 15, 15],
    [5, 6, 6, 7, 15, 15, 15, 15],
    [5, 6, 6, 15, 15, 15, 15, 15],
    [5, 6, 7, 7, 7, 7, 7, 7],
    [5, 6, 7, 7, 7, 7, 7, 15],
    [5, 6, 7, 7, 7, 7, 15, 15],
    [5, 6, 7, 7, 7, 15, 15, 15],
    [5, 6, 7, 7, 15, 15, 15, 15],
    [5, 6, 7, 15, 15, 15, 15, 15],
    [5, 6, 15, 15, 15, 15, 15, 15],
    [6, 6, 6, 6, 6, 6, 6, 6],
    [6, 6, 6, 6, 6, 6, 6, 7],
    [6, 6, 6, 6, 6, 6, 6, 15],
    [6, 6, 6, 6, 6, 6, 7, 7],
    [6, 6, 6, 6, 6, 6, 7, 15]]

theorem original328Donor14Tops072To096_checked :
    original328Donor14Tops072To096.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 6, 15] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor14Tops072To096_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
