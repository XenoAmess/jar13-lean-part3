module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes264 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,240⟩⟩,167,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,368⟩⟩,167,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,624⟩⟩,167,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1136⟩⟩,167,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,192⟩⟩,203,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,320⟩⟩,203,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,576⟩⟩,203,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1088⟩⟩,203,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,114,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,170,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,114,![0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,170,![0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,114,![0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,170,![0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,114,![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,170,![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩
]

private theorem checkedParent264 : ScreenedMiddleParent [5, 5, 7, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 7, 15, 15, 15, 15] = [2040, 1992, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes264) (by decide +kernel) (by decide +kernel)

private def routes271 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,528⟩⟩,192,![1, 0, 2, 3, 8, 4, 5, 6, 7, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1040⟩⟩,192,![1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,992⟩⟩,25,![1, 0, 2, 3, 8, 4, 5, 6, 7, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1504⟩⟩,25,![1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,20,![1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,5,![1, 0, 2, 3, 8, 4, 5, 6, 7, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,20,![1, 0, 2, 3, 8, 4, 5, 6, 7, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,5,![1, 0, 2, 3, 8, 4, 5, 6, 7, 10, 9, 11]⟩
]

private theorem checkedParent271 : ScreenedMiddleParent [5, 6, 6, 6, 6, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 6, 6, 6, 6, 15, 15] = [1560, 2024, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes271) (by decide +kernel) (by decide +kernel)

private def routes274 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,784⟩⟩,194,![1, 0, 2, 3, 7, 4, 5, 6, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1296⟩⟩,194,![1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,992⟩⟩,81,![1, 0, 2, 3, 7, 4, 5, 6, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1504⟩⟩,81,![1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,67,![1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,31,![1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,67,![1, 0, 2, 3, 7, 4, 5, 6, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,31,![1, 0, 2, 3, 7, 4, 5, 6, 8, 10, 9, 11]⟩
]

private theorem checkedParent274 : ScreenedMiddleParent [5, 6, 6, 6, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 6, 6, 6, 7, 15, 15] = [1816, 2024, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes274) (by decide +kernel) (by decide +kernel)

def middleParentGroup24 : List Rows := [[5, 5, 7, 15, 15, 15, 15], [5, 5, 15, 15, 15, 15, 15], [5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 7], [5, 6, 6, 6, 6, 6, 15], [5, 6, 6, 6, 6, 7, 7], [5, 6, 6, 6, 6, 7, 15], [5, 6, 6, 6, 6, 15, 15], [5, 6, 6, 6, 7, 7, 7], [5, 6, 6, 6, 7, 7, 15], [5, 6, 6, 6, 7, 15, 15]]

theorem screenedMiddleParentGroup24 (masks : List Nat) (member : masks ∈ middleParentGroup24) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup24,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkedParent264
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent271
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent274

#print axioms screenedMiddleParentGroup24

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
