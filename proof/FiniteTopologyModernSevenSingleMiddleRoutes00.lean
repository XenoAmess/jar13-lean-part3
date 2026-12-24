module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

def middleParentGroup00 : List Rows := [[3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 5], [3, 3, 3, 3, 3, 3, 6], [3, 3, 3, 3, 3, 3, 7], [3, 3, 3, 3, 3, 3, 15], [3, 3, 3, 3, 3, 5, 5], [3, 3, 3, 3, 3, 5, 6], [3, 3, 3, 3, 3, 5, 7], [3, 3, 3, 3, 3, 5, 15], [3, 3, 3, 3, 3, 6, 6], [3, 3, 3, 3, 3, 6, 7]]

theorem screenedMiddleParentGroup00 (masks : List Nat) (member : masks ∈ middleParentGroup00) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup00,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)

#print axioms screenedMiddleParentGroup00

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
