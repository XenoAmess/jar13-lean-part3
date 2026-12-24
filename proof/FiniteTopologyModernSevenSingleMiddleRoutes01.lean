module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes014 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,1008⟩⟩,0,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1520⟩⟩,0,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,1008⟩⟩,0,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1520⟩⟩,0,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,1,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,1,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,1,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,1,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent014 : ScreenedMiddleParent [3, 3, 3, 3, 3, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 3, 3, 3, 15, 15] = [2040, 2040, 1536, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes014) (by decide +kernel) (by decide +kernel)

def middleParentGroup01 : List Rows := [[3, 3, 3, 3, 3, 6, 15], [3, 3, 3, 3, 3, 7, 7], [3, 3, 3, 3, 3, 7, 15], [3, 3, 3, 3, 3, 15, 15], [3, 3, 3, 3, 5, 5, 5], [3, 3, 3, 3, 5, 5, 6], [3, 3, 3, 3, 5, 5, 7], [3, 3, 3, 3, 5, 5, 15], [3, 3, 3, 3, 5, 6, 6], [3, 3, 3, 3, 5, 6, 7], [3, 3, 3, 3, 5, 6, 15]]

theorem screenedMiddleParentGroup01 (masks : List Nat) (member : masks ∈ middleParentGroup01) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup01,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent014
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)

#print axioms screenedMiddleParentGroup01

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
