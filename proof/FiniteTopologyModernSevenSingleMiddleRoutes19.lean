module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes209 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,48⟩⟩,190,![0, 1, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,80⟩⟩,190,![0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,144⟩⟩,190,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,272⟩⟩,190,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,528⟩⟩,190,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1040⟩⟩,190,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,48⟩⟩,190,![1, 0, 2, 3, 4, 10, 5, 6, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,80⟩⟩,190,![1, 0, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,144⟩⟩,190,![1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,272⟩⟩,190,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,528⟩⟩,190,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1040⟩⟩,190,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨5,⟨5,32⟩⟩,191,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨5,⟨6,32⟩⟩,191,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨6,⟨5,64⟩⟩,191,![1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨6,⟨6,64⟩⟩,191,![0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,191,![1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,191,![0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,191,![1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,191,![0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,191,![1, 0, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,191,![0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,191,![1, 0, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,191,![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5, 11]⟩
]

private theorem checkedParent209 : ScreenedMiddleParent [3, 15, 15, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 15, 15, 15, 15, 15, 15] = [2040, 2040, 2016, 2016, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes209) (by decide +kernel) (by decide +kernel)

def middleParentGroup19 : List Rows := [[3, 15, 15, 15, 15, 15, 15], [5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 6], [5, 5, 5, 5, 5, 5, 7], [5, 5, 5, 5, 5, 5, 15], [5, 5, 5, 5, 5, 6, 6], [5, 5, 5, 5, 5, 6, 7], [5, 5, 5, 5, 5, 6, 15], [5, 5, 5, 5, 5, 7, 7], [5, 5, 5, 5, 5, 7, 15], [5, 5, 5, 5, 5, 15, 15]]

theorem screenedMiddleParentGroup19 (masks : List Nat) (member : masks ∈ middleParentGroup19) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup19,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkedParent209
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

#print axioms screenedMiddleParentGroup19

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
