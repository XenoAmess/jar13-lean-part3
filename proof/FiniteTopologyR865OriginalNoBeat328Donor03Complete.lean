module

public import FiniteTopologyR865OriginalNoBeat328Donor03000To024
public import FiniteTopologyR865OriginalNoBeat328Donor03024To048
public import FiniteTopologyR865OriginalNoBeat328Donor03048To072
public import FiniteTopologyR865OriginalNoBeat328Donor03072To096
public import FiniteTopologyR865OriginalNoBeat328Donor03096To120
public import FiniteTopologyR865OriginalNoBeat328Donor03120To144
public import FiniteTopologyR865OriginalNoBeat328Donor03144To155

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor03Tops : List (List Nat) := original328Donor03Tops000To024 ++ original328Donor03Tops024To048 ++ original328Donor03Tops048To072 ++ original328Donor03Tops072To096 ++ original328Donor03Tops096To120 ++ original328Donor03Tops120To144 ++ original328Donor03Tops144To155

theorem original328Donor03Tops_checked :
    original328Donor03Tops.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 3, 7] ++ tops))) = true := by
  simp only [original328Donor03Tops, List.all_append, original328Donor03Tops000To024_checked, original328Donor03Tops024To048_checked, original328Donor03Tops048To072_checked, original328Donor03Tops072To096_checked, original328Donor03Tops096To120_checked, original328Donor03Tops120To144_checked, original328Donor03Tops144To155_checked, Bool.and_self]

#print axioms original328Donor03Tops_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
