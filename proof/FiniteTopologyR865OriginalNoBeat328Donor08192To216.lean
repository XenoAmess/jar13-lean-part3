module

public import FiniteTopologyR865OriginalNoBeat328Prefix4

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor08Tops192To216 : List (List Nat) := [
    [6, 6, 7, 7, 7, 15, 15, 15],
    [6, 6, 7, 7, 7, 15, 15, 31],
    [6, 6, 7, 7, 7, 15, 31, 31],
    [6, 6, 7, 7, 7, 31, 31, 31],
    [6, 6, 7, 7, 15, 15, 15, 15],
    [6, 6, 7, 7, 15, 15, 15, 31],
    [6, 6, 7, 7, 15, 15, 31, 31],
    [6, 6, 7, 7, 15, 31, 31, 31],
    [6, 6, 7, 7, 31, 31, 31, 31],
    [6, 6, 7, 15, 15, 15, 15, 15],
    [6, 6, 7, 15, 15, 15, 15, 31],
    [6, 6, 7, 15, 15, 15, 31, 31],
    [6, 6, 7, 15, 15, 31, 31, 31],
    [6, 6, 7, 15, 31, 31, 31, 31],
    [6, 6, 7, 31, 31, 31, 31, 31],
    [6, 6, 15, 15, 15, 15, 15, 15],
    [6, 6, 15, 15, 15, 15, 15, 31],
    [6, 6, 15, 15, 15, 15, 31, 31],
    [6, 6, 15, 15, 15, 31, 31, 31],
    [6, 6, 15, 15, 31, 31, 31, 31],
    [6, 6, 15, 31, 31, 31, 31, 31],
    [6, 6, 31, 31, 31, 31, 31, 31],
    [6, 7, 7, 7, 7, 7, 7, 7],
    [6, 7, 7, 7, 7, 7, 7, 15]]

theorem original328Donor08Tops192To216_checked :
    original328Donor08Tops192To216.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 5, 7] ++ tops))) = true := by
  decide +kernel

#print axioms original328Donor08Tops192To216_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
