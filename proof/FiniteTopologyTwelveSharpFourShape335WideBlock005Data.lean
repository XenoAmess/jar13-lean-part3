module

public import FiniteTopologySortedLayerWideSupportBanks

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock005

set_option maxRecDepth 35000
set_option maxHeartbeats 0

def initial : Rows := [0, 0, 0, 3, 3, 31]
def rows : Array Rows := #[]
def direct : PackedRelabelIndex := .empty
def bank : RelabelBank := ⟨rows, .empty, none, direct⟩
def options : List Nat := [3, 5, 6, 7, 15, 23, 27, 31]
theorem choices_exact : upperChoices initial = options := by decide +kernel
theorem legal : bank.representatives.all (orderCheck 11) = true := by
  have checked : rows.toList.all (orderCheck 11) = true := by decide +kernel
  apply Array.all_eq_true'.mpr
  intro row mem
  exact List.all_eq_true.mp checked row (Array.mem_toList_iff.mpr mem)
def leaf (upper : Rows) : Bool := doubleSupportLeaf 6 11 bank (prepare 3 3 initial) initial upper

#print axioms legal

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock005
