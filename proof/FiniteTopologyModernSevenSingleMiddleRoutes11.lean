module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes122 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,1008⟩⟩,106,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1520⟩⟩,106,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,1008⟩⟩,106,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1520⟩⟩,106,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,107,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,107,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,107,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,107,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent122 : ScreenedMiddleParent [3, 3, 7, 7, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 7, 7, 7, 15, 15] = [2040, 2040, 1984, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes122) (by decide +kernel) (by decide +kernel)

private def routes123 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,496⟩⟩,109,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,752⟩⟩,109,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1264⟩⟩,109,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,496⟩⟩,109,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,752⟩⟩,109,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1264⟩⟩,109,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,110,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,110,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,110,![1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,110,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,110,![1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,110,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent123 : ScreenedMiddleParent [3, 3, 7, 7, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 7, 7, 15, 15, 15] = [2040, 2040, 1984, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes123) (by decide +kernel) (by decide +kernel)

private def routes124 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,240⟩⟩,112,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,368⟩⟩,112,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,624⟩⟩,112,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1136⟩⟩,112,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,240⟩⟩,112,![1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,368⟩⟩,112,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,624⟩⟩,112,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1136⟩⟩,112,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,113,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,113,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,113,![1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,113,![0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,113,![1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,113,![0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,113,![1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,113,![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩
]

private theorem checkedParent124 : ScreenedMiddleParent [3, 3, 7, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 7, 15, 15, 15, 15] = [2040, 2040, 1984, 1920, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes124) (by decide +kernel) (by decide +kernel)

private def routes125 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,112⟩⟩,115,![0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,176⟩⟩,115,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,304⟩⟩,115,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,560⟩⟩,115,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1072⟩⟩,115,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,112⟩⟩,115,![1, 0, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,176⟩⟩,115,![1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,304⟩⟩,115,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,560⟩⟩,115,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1072⟩⟩,115,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨6,⟨5,64⟩⟩,116,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨6,⟨6,64⟩⟩,116,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,116,![1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,116,![0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,116,![1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,116,![0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,116,![1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,116,![0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,116,![1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,116,![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩
]

private theorem checkedParent125 : ScreenedMiddleParent [3, 3, 15, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 15, 15, 15, 15, 15] = [2040, 2040, 1984, 1984, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes125) (by decide +kernel) (by decide +kernel)

def middleParentGroup11 : List Rows := [[3, 3, 7, 7, 7, 7, 15], [3, 3, 7, 7, 7, 15, 15], [3, 3, 7, 7, 15, 15, 15], [3, 3, 7, 15, 15, 15, 15], [3, 3, 15, 15, 15, 15, 15], [3, 5, 5, 5, 5, 5, 5], [3, 5, 5, 5, 5, 5, 6], [3, 5, 5, 5, 5, 5, 7], [3, 5, 5, 5, 5, 5, 15], [3, 5, 5, 5, 5, 6, 6], [3, 5, 5, 5, 5, 6, 7]]

theorem screenedMiddleParentGroup11 (masks : List Nat) (member : masks ∈ middleParentGroup11) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup11,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent122
  · exact checkedParent123
  · exact checkedParent124
  · exact checkedParent125
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)

#print axioms screenedMiddleParentGroup11

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
