module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes067 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,1008⟩⟩,40,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1520⟩⟩,40,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,1008⟩⟩,40,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1520⟩⟩,40,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,41,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,41,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,41,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,41,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent067 : ScreenedMiddleParent [3, 3, 3, 7, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 3, 7, 7, 15, 15] = [2040, 2040, 1920, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes067) (by decide +kernel) (by decide +kernel)

private def routes068 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,496⟩⟩,43,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,752⟩⟩,43,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1264⟩⟩,43,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,496⟩⟩,43,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,752⟩⟩,43,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1264⟩⟩,43,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,44,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,44,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,44,![1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,44,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,44,![1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,44,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent068 : ScreenedMiddleParent [3, 3, 3, 7, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 3, 7, 15, 15, 15] = [2040, 2040, 1920, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes068) (by decide +kernel) (by decide +kernel)

private def routes069 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,240⟩⟩,46,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,368⟩⟩,46,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,624⟩⟩,46,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1136⟩⟩,46,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,240⟩⟩,46,![1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,368⟩⟩,46,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,624⟩⟩,46,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1136⟩⟩,46,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,47,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,47,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,47,![1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,47,![0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,47,![1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,47,![0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,47,![1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,47,![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩
]

private theorem checkedParent069 : ScreenedMiddleParent [3, 3, 3, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 3, 15, 15, 15, 15] = [2040, 2040, 1920, 1920, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes069) (by decide +kernel) (by decide +kernel)

def middleParentGroup06 : List Rows := [[3, 3, 3, 7, 7, 7, 15], [3, 3, 3, 7, 7, 15, 15], [3, 3, 3, 7, 15, 15, 15], [3, 3, 3, 15, 15, 15, 15], [3, 3, 5, 5, 5, 5, 5], [3, 3, 5, 5, 5, 5, 6], [3, 3, 5, 5, 5, 5, 7], [3, 3, 5, 5, 5, 5, 15], [3, 3, 5, 5, 5, 6, 6], [3, 3, 5, 5, 5, 6, 7], [3, 3, 5, 5, 5, 6, 15]]

theorem screenedMiddleParentGroup06 (masks : List Nat) (member : masks ∈ middleParentGroup06) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup06,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent067
  · exact checkedParent068
  · exact checkedParent069
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)

#print axioms screenedMiddleParentGroup06

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
