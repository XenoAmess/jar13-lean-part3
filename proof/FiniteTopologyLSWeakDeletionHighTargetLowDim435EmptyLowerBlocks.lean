module

public import FiniteTopologyLSWeakDeletionDoubleSupportAbsentLabel

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def lowDim435OldEmptyLowerBlocks : List Rows := [[0, 0, 0, 0, 3, 3, 63], [0, 0, 0, 0, 3, 5, 63], [0, 0, 0, 0, 3, 7, 63], [0, 0, 0, 0, 3, 12, 63], [0, 0, 0, 0, 3, 13, 63], [0, 0, 0, 0, 3, 15, 63], [0, 0, 0, 0, 3, 23, 63], [0, 0, 0, 0, 7, 7, 63], [0, 0, 0, 0, 7, 11, 63], [0, 0, 0, 0, 7, 15, 63], [0, 0, 0, 0, 15, 15, 63]]

theorem lowDim435Scan_of_old_empty_lower {initial : Rows}
    (listed : initial ∈ lowDim435OldEmptyLowerBlocks)
    (direct : Rows → Bool) (bank : RelabelBank) (prep : RelabelLower) :
    scanMasks (upperChoices initial) 5 0 (doubleSupportMixedLeaf 7 12 direct bank prep initial) = true := by
  have props : initial.length = 7 ∧ (upperChoices initial).all (fun m => !m.testBit 6) = true := by
    simp only [lowDim435OldEmptyLowerBlocks, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals constructor <;> decide +kernel
  simpa only [props.1] using
    (scanMasks_doubleSupportMixedLeaf_of_absent_label (initial := initial) (count := 5)
      (size := 12) (direct := direct) (bank := bank) (prep := prep) (label := 6)
      (by rw [props.1]; decide) props.2)

#print axioms lowDim435Scan_of_old_empty_lower

end FiniteTopology.SortedLayerCatalogue
