module

public import FiniteTopologyR865OriginalNoBeat328Donor18000To024
public import FiniteTopologyR865OriginalNoBeat328Donor18024To048
public import FiniteTopologyR865OriginalNoBeat328Donor18048To072
public import FiniteTopologyR865OriginalNoBeat328Donor18072To096
public import FiniteTopologyR865OriginalNoBeat328Donor18096To120
public import FiniteTopologyR865OriginalNoBeat328Donor18120To136

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor18Tops : List (List Nat) := original328Donor18Tops000To024 ++ original328Donor18Tops024To048 ++ original328Donor18Tops048To072 ++ original328Donor18Tops072To096 ++ original328Donor18Tops096To120 ++ original328Donor18Tops120To136

theorem original328Donor18Tops_checked :
    original328Donor18Tops.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 7, 7] ++ tops))) = true := by
  simp only [original328Donor18Tops, List.all_append, original328Donor18Tops000To024_checked, original328Donor18Tops024To048_checked, original328Donor18Tops048To072_checked, original328Donor18Tops072To096_checked, original328Donor18Tops096To120_checked, original328Donor18Tops120To136_checked, Bool.and_self]

#print axioms original328Donor18Tops_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
