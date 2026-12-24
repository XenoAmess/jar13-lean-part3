module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes311 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,960⟩⟩,201,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1472⟩⟩,201,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,1008⟩⟩,153,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1520⟩⟩,153,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,156,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,108,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,156,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,108,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent311 : ScreenedMiddleParent [6, 6, 7, 7, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [6, 6, 7, 7, 7, 15, 15] = [1992, 2040, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes311) (by decide +kernel) (by decide +kernel)

private def routes312 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,448⟩⟩,202,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,704⟩⟩,202,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1216⟩⟩,202,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,496⟩⟩,160,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,752⟩⟩,160,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1264⟩⟩,160,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,163,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,111,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,163,![1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,111,![1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,163,![1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,111,![1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent312 : ScreenedMiddleParent [6, 6, 7, 7, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [6, 6, 7, 7, 15, 15, 15] = [1992, 2040, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes312) (by decide +kernel) (by decide +kernel)

private def routes313 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,192⟩⟩,203,![1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,320⟩⟩,203,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,576⟩⟩,203,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1088⟩⟩,203,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,240⟩⟩,167,![1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,368⟩⟩,167,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,624⟩⟩,167,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1136⟩⟩,167,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,170,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,114,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,170,![1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,114,![1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,170,![1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,114,![1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,170,![1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,114,![1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩
]

private theorem checkedParent313 : ScreenedMiddleParent [6, 6, 7, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [6, 6, 7, 15, 15, 15, 15] = [1992, 2040, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes313) (by decide +kernel) (by decide +kernel)

private def routes317 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,992⟩⟩,209,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1504⟩⟩,209,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,1008⟩⟩,208,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1520⟩⟩,208,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,210,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,180,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,210,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,180,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent317 : ScreenedMiddleParent [6, 7, 7, 7, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [6, 7, 7, 7, 7, 15, 15] = [2024, 2040, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes317) (by decide +kernel) (by decide +kernel)

private def routes318 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,480⟩⟩,212,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,736⟩⟩,212,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1248⟩⟩,212,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,496⟩⟩,211,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,752⟩⟩,211,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1264⟩⟩,211,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,213,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,183,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,213,![1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,183,![1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,213,![1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,183,![1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent318 : ScreenedMiddleParent [6, 7, 7, 7, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [6, 7, 7, 7, 15, 15, 15] = [2024, 2040, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes318) (by decide +kernel) (by decide +kernel)

def middleParentGroup28 : List Rows := [[6, 6, 6, 15, 15, 15, 15], [6, 6, 7, 7, 7, 7, 7], [6, 6, 7, 7, 7, 7, 15], [6, 6, 7, 7, 7, 15, 15], [6, 6, 7, 7, 15, 15, 15], [6, 6, 7, 15, 15, 15, 15], [6, 6, 15, 15, 15, 15, 15], [6, 7, 7, 7, 7, 7, 7], [6, 7, 7, 7, 7, 7, 15], [6, 7, 7, 7, 7, 15, 15], [6, 7, 7, 7, 15, 15, 15]]

theorem screenedMiddleParentGroup28 (masks : List Nat) (member : masks ∈ middleParentGroup28) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup28,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent311
  · exact checkedParent312
  · exact checkedParent313
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent317
  · exact checkedParent318

#print axioms screenedMiddleParentGroup28

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
