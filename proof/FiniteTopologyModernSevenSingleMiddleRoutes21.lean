module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes235 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,624⟩⟩,56,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1136⟩⟩,56,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,896⟩⟩,119,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1408⟩⟩,119,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,21,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,52,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,21,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,52,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent235 : ScreenedMiddleParent [5, 5, 5, 6, 6, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 5, 6, 6, 15, 15] = [1656, 1928, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes235) (by decide +kernel) (by decide +kernel)

private def routes238 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,880⟩⟩,81,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1392⟩⟩,81,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,896⟩⟩,194,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1408⟩⟩,194,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,31,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,67,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,31,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,67,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent238 : ScreenedMiddleParent [5, 5, 5, 6, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 5, 6, 7, 15, 15] = [1912, 1928, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes238) (by decide +kernel) (by decide +kernel)

private def routes239 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,368⟩⟩,83,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,624⟩⟩,83,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1136⟩⟩,83,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,384⟩⟩,195,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,640⟩⟩,195,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1152⟩⟩,195,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,37,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,77,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,37,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,77,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,37,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,77,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent239 : ScreenedMiddleParent [5, 5, 5, 6, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 5, 6, 15, 15, 15] = [1912, 1928, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes239) (by decide +kernel) (by decide +kernel)

def middleParentGroup21 : List Rows := [[5, 5, 5, 6, 6, 6, 7], [5, 5, 5, 6, 6, 6, 15], [5, 5, 5, 6, 6, 7, 7], [5, 5, 5, 6, 6, 7, 15], [5, 5, 5, 6, 6, 15, 15], [5, 5, 5, 6, 7, 7, 7], [5, 5, 5, 6, 7, 7, 15], [5, 5, 5, 6, 7, 15, 15], [5, 5, 5, 6, 15, 15, 15], [5, 5, 5, 7, 7, 7, 7], [5, 5, 5, 7, 7, 7, 15]]

theorem screenedMiddleParentGroup21 (masks : List Nat) (member : masks ∈ middleParentGroup21) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup21,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent235
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent238
  · exact checkedParent239
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)

#print axioms screenedMiddleParentGroup21

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
