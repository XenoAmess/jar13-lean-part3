module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes079 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,1008⟩⟩,48,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1520⟩⟩,48,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,560⟩⟩,49,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1072⟩⟩,49,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,23,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,50,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,23,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,50,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent079 : ScreenedMiddleParent [3, 3, 5, 5, 5, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 5, 5, 5, 15, 15] = [2040, 1592, 1984, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes079) (by decide +kernel) (by decide +kernel)

private def routes085 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,752⟩⟩,53,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1264⟩⟩,53,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,816⟩⟩,55,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1328⟩⟩,55,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,51,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,57,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,51,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,57,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent085 : ScreenedMiddleParent [3, 3, 5, 5, 6, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 5, 5, 6, 15, 15] = [1784, 1848, 1984, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes085) (by decide +kernel) (by decide +kernel)

def middleParentGroup07 : List Rows := [[3, 3, 5, 5, 5, 7, 7], [3, 3, 5, 5, 5, 7, 15], [3, 3, 5, 5, 5, 15, 15], [3, 3, 5, 5, 6, 6, 6], [3, 3, 5, 5, 6, 6, 7], [3, 3, 5, 5, 6, 6, 15], [3, 3, 5, 5, 6, 7, 7], [3, 3, 5, 5, 6, 7, 15], [3, 3, 5, 5, 6, 15, 15], [3, 3, 5, 5, 7, 7, 7], [3, 3, 5, 5, 7, 7, 15]]

theorem screenedMiddleParentGroup07 (masks : List Nat) (member : masks ∈ middleParentGroup07) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup07,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent079
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent085
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)

#print axioms screenedMiddleParentGroup07

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
