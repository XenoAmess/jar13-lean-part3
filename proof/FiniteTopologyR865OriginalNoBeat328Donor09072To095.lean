module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor09Tops072To095 : List (List Nat) := [
    [6, 6, 6, 6, 7, 15, 15, 15],
    [6, 6, 6, 6, 15, 15, 15, 15],
    [6, 6, 6, 7, 7, 7, 7, 7],
    [6, 6, 6, 7, 7, 7, 7, 15],
    [6, 6, 6, 7, 7, 7, 15, 15],
    [6, 6, 6, 7, 7, 15, 15, 15],
    [6, 6, 6, 7, 15, 15, 15, 15],
    [6, 6, 6, 15, 15, 15, 15, 15],
    [6, 6, 7, 7, 7, 7, 7, 7],
    [6, 6, 7, 7, 7, 7, 7, 15],
    [6, 6, 7, 7, 7, 7, 15, 15],
    [6, 6, 7, 7, 7, 15, 15, 15],
    [6, 6, 7, 7, 15, 15, 15, 15],
    [6, 6, 7, 15, 15, 15, 15, 15],
    [6, 6, 15, 15, 15, 15, 15, 15],
    [6, 7, 7, 7, 7, 7, 7, 7],
    [6, 7, 7, 7, 7, 7, 7, 15],
    [6, 7, 7, 7, 7, 7, 15, 15],
    [6, 7, 7, 7, 7, 15, 15, 15],
    [6, 7, 7, 7, 15, 15, 15, 15],
    [6, 7, 7, 15, 15, 15, 15, 15],
    [6, 7, 15, 15, 15, 15, 15, 15],
    [6, 15, 15, 15, 15, 15, 15, 15]]

theorem original328Donor09Tops072To095_checked :
    original328Donor09Tops072To095.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 5, 15] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor09Tops072To095_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
