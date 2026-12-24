module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes178 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,1008⟩⟩,152,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1520⟩⟩,152,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,976⟩⟩,154,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1488⟩⟩,154,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,158,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,155,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,158,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,155,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent178 : ScreenedMiddleParent [3, 5, 7, 7, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 5, 7, 7, 7, 15, 15] = [2040, 2008, 2016, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes178) (by decide +kernel) (by decide +kernel)

private def routes179 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,496⟩⟩,159,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,752⟩⟩,159,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1264⟩⟩,159,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,464⟩⟩,161,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,720⟩⟩,161,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1232⟩⟩,161,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,165,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,162,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,165,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,162,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,165,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,162,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent179 : ScreenedMiddleParent [3, 5, 7, 7, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 5, 7, 7, 15, 15, 15] = [2040, 2008, 2016, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes179) (by decide +kernel) (by decide +kernel)

private def routes180 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,240⟩⟩,166,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,368⟩⟩,166,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,624⟩⟩,166,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1136⟩⟩,166,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,208⟩⟩,168,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,336⟩⟩,168,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,592⟩⟩,168,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1104⟩⟩,168,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,172,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,169,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,172,![0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,169,![0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,172,![0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,169,![0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,172,![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,169,![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩
]

private theorem checkedParent180 : ScreenedMiddleParent [3, 5, 7, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 5, 7, 15, 15, 15, 15] = [2040, 2008, 2016, 1920, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes180) (by decide +kernel) (by decide +kernel)

private def routes181 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,112⟩⟩,173,![0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,176⟩⟩,173,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,304⟩⟩,173,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,560⟩⟩,173,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1072⟩⟩,173,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,80⟩⟩,174,![0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,144⟩⟩,174,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,272⟩⟩,174,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,528⟩⟩,174,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1040⟩⟩,174,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨6,⟨5,64⟩⟩,177,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨6,⟨6,64⟩⟩,175,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,177,![0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,175,![0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,177,![0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,175,![0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,177,![0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,175,![0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,177,![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,175,![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩
]

private theorem checkedParent181 : ScreenedMiddleParent [3, 5, 15, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 5, 15, 15, 15, 15, 15] = [2040, 2008, 2016, 1984, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes181) (by decide +kernel) (by decide +kernel)

def middleParentGroup16 : List Rows := [[3, 5, 7, 7, 7, 7, 7], [3, 5, 7, 7, 7, 7, 15], [3, 5, 7, 7, 7, 15, 15], [3, 5, 7, 7, 15, 15, 15], [3, 5, 7, 15, 15, 15, 15], [3, 5, 15, 15, 15, 15, 15], [3, 6, 6, 6, 6, 6, 6], [3, 6, 6, 6, 6, 6, 7], [3, 6, 6, 6, 6, 6, 15], [3, 6, 6, 6, 6, 7, 7], [3, 6, 6, 6, 6, 7, 15]]

theorem screenedMiddleParentGroup16 (masks : List Nat) (member : masks ∈ middleParentGroup16) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup16,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent178
  · exact checkedParent179
  · exact checkedParent180
  · exact checkedParent181
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)

#print axioms screenedMiddleParentGroup16

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
