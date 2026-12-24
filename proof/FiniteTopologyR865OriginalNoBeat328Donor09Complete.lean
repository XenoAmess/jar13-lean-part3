module

public import FiniteTopologyR865OriginalNoBeat328Donor09000To024
public import FiniteTopologyR865OriginalNoBeat328Donor09024To048
public import FiniteTopologyR865OriginalNoBeat328Donor09048To072
public import FiniteTopologyR865OriginalNoBeat328Donor09072To095

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original328Donor09Tops : List (List Nat) := original328Donor09Tops000To024 ++ original328Donor09Tops024To048 ++ original328Donor09Tops048To072 ++ original328Donor09Tops072To095

theorem original328Donor09Tops_checked :
    original328Donor09Tops.all (fun tops => noBeatCheckFast 12 3 8 7 originalNoBeat13SmallSourceKeys
    originalNoBeat13SmallTargetRows (rowsFromLowerFast 13 ([0, 0, 0, 5, 15] ++ tops))) = true := by
  simp only [original328Donor09Tops, List.all_append, original328Donor09Tops000To024_checked, original328Donor09Tops024To048_checked, original328Donor09Tops048To072_checked, original328Donor09Tops072To095_checked, Bool.and_self]

#print axioms original328Donor09Tops_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
