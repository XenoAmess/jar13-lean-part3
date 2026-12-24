module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes033 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,1008⟩⟩,8,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1520⟩⟩,8,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,1008⟩⟩,8,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1520⟩⟩,8,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,9,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,9,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,9,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,9,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent033 : ScreenedMiddleParent [3, 3, 3, 3, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 3, 3, 7, 15, 15] = [2040, 2040, 1792, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes033) (by decide +kernel) (by decide +kernel)

private def routes034 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,496⟩⟩,11,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,752⟩⟩,11,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1264⟩⟩,11,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,496⟩⟩,11,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,752⟩⟩,11,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1264⟩⟩,11,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,12,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,12,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,12,![1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,12,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,12,![1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,12,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent034 : ScreenedMiddleParent [3, 3, 3, 3, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 3, 3, 15, 15, 15] = [2040, 2040, 1792, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes034) (by decide +kernel) (by decide +kernel)

def middleParentGroup03 : List Rows := [[3, 3, 3, 3, 7, 15, 15], [3, 3, 3, 3, 15, 15, 15], [3, 3, 3, 5, 5, 5, 5], [3, 3, 3, 5, 5, 5, 6], [3, 3, 3, 5, 5, 5, 7], [3, 3, 3, 5, 5, 5, 15], [3, 3, 3, 5, 5, 6, 6], [3, 3, 3, 5, 5, 6, 7], [3, 3, 3, 5, 5, 6, 15], [3, 3, 3, 5, 5, 7, 7], [3, 3, 3, 5, 5, 7, 15]]

theorem screenedMiddleParentGroup03 (masks : List Nat) (member : masks ∈ middleParentGroup03) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup03,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkedParent033
  · exact checkedParent034
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)

#print axioms screenedMiddleParentGroup03

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
