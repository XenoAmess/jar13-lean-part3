module

public import FiniteTopologyR865OriginalNoBeat328Donor14000To024
public import FiniteTopologyR865OriginalNoBeat328Donor14024To048
public import FiniteTopologyR865OriginalNoBeat328Donor14048To072
public import FiniteTopologyR865OriginalNoBeat328Donor14072To096
public import FiniteTopologyR865OriginalNoBeat328Donor14096To120
public import FiniteTopologyR865OriginalNoBeat328Donor14120To136

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor14Tops : List (List Nat) := original328Donor14Tops000To024 ++ original328Donor14Tops024To048 ++ original328Donor14Tops048To072 ++ original328Donor14Tops072To096 ++ original328Donor14Tops096To120 ++ original328Donor14Tops120To136

theorem original328Donor14Tops_checked :
    original328Donor14Tops.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 6, 15] ++ tops))) = true := by
  simp only [original328Donor14Tops, List.all_append, original328Donor14Tops000To024_checked, original328Donor14Tops024To048_checked, original328Donor14Tops048To072_checked, original328Donor14Tops072To096_checked, original328Donor14Tops096To120_checked, original328Donor14Tops120To136_checked, Bool.and_self]

#print axioms original328Donor14Tops_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
