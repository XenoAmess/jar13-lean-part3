module

public import FiniteTopologyLSWeakDeletionDoubleSupportAbsentLabel

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim345OldEmptyLowerBlocks : List Rows := [[0, 0, 0, 3, 3, 3, 63], [0, 0, 0, 3, 3, 5, 63], [0, 0, 0, 3, 3, 7, 63], [0, 0, 0, 3, 3, 15, 63], [0, 0, 0, 3, 3, 27, 63], [0, 0, 0, 3, 5, 6, 63], [0, 0, 0, 3, 5, 7, 63], [0, 0, 0, 3, 5, 15, 63], [0, 0, 0, 3, 7, 7, 63], [0, 0, 0, 3, 7, 15, 63], [0, 0, 0, 3, 15, 15, 63], [0, 0, 0, 7, 7, 7, 63]]

theorem lowDim345Scan_of_old_empty_lower {initial : Rows}
    (listed : initial ∈ lowDim345OldEmptyLowerBlocks)
    (direct : Rows → Bool) (bank : RelabelBank) (prep : RelabelLower) :
    scanMasks (upperChoices initial) 5 0 (doubleSupportMixedLeaf 7 12 direct bank prep initial) = true := by
  have props : initial.length = 7 ∧ (upperChoices initial).all (fun m => !m.testBit 6) = true := by
    simp only [lowDim345OldEmptyLowerBlocks, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals constructor <;> decide +kernel
  simpa only [props.1] using
    (scanMasks_doubleSupportMixedLeaf_of_absent_label (initial := initial) (count := 5)
      (size := 12) (direct := direct) (bank := bank) (prep := prep) (label := 6)
      (by rw [props.1]; decide) props.2)

#print axioms lowDim345Scan_of_old_empty_lower

end FiniteTopology.SortedLayerCatalogue
