module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes166 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,560⟩⟩,118,![1, 0, 2, 3, 4, 8, 5, 6, 7, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1072⟩⟩,118,![1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,976⟩⟩,54,![1, 0, 2, 3, 4, 8, 5, 6, 7, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1488⟩⟩,54,![1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,58,![1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,19,![1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,58,![1, 0, 2, 3, 4, 8, 5, 6, 7, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,19,![1, 0, 2, 3, 4, 8, 5, 6, 7, 10, 9, 11]⟩
]

private theorem checkedParent166 : ScreenedMiddleParent [3, 5, 6, 6, 6, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 5, 6, 6, 6, 15, 15] = [1592, 2008, 2016, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes166) (by decide +kernel) (by decide +kernel)

private def routes169 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,816⟩⟩,124,![1, 0, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1328⟩⟩,124,![1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,976⟩⟩,123,![1, 0, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1488⟩⟩,123,![1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,126,![1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,66,![1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,126,![1, 0, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,66,![1, 0, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩
]

private theorem checkedParent169 : ScreenedMiddleParent [3, 5, 6, 6, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 5, 6, 6, 7, 15, 15] = [1848, 2008, 2016, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes169) (by decide +kernel) (by decide +kernel)

private def routes170 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,304⟩⟩,128,![1, 0, 2, 3, 4, 7, 5, 6, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,560⟩⟩,128,![1, 0, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1072⟩⟩,128,![1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,464⟩⟩,127,![1, 0, 2, 3, 4, 7, 5, 6, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,720⟩⟩,127,![1, 0, 2, 3, 4, 7, 5, 6, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1232⟩⟩,127,![1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,130,![1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,76,![1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,130,![1, 0, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,76,![1, 0, 2, 3, 4, 7, 5, 6, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,130,![1, 0, 2, 3, 4, 7, 5, 6, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,76,![1, 0, 2, 3, 4, 7, 5, 6, 9, 10, 8, 11]⟩
]

private theorem checkedParent170 : ScreenedMiddleParent [3, 5, 6, 6, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 5, 6, 6, 15, 15, 15] = [1848, 2008, 2016, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes170) (by decide +kernel) (by decide +kernel)

private def routes173 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,944⟩⟩,146,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1456⟩⟩,146,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,976⟩⟩,146,![1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1488⟩⟩,146,![1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,134,![1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,134,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,134,![1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,134,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent173 : ScreenedMiddleParent [3, 5, 6, 7, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 5, 6, 7, 7, 15, 15] = [1976, 2008, 2016, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes173) (by decide +kernel) (by decide +kernel)

private def routes174 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,432⟩⟩,148,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,688⟩⟩,148,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1200⟩⟩,148,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,464⟩⟩,148,![1, 0, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,720⟩⟩,148,![1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1232⟩⟩,148,![1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,139,![1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,139,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,139,![1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,139,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,139,![1, 0, 2, 3, 4, 6, 5, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,139,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent174 : ScreenedMiddleParent [3, 5, 6, 7, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 5, 6, 7, 15, 15, 15] = [1976, 2008, 2016, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes174) (by decide +kernel) (by decide +kernel)

private def routes175 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,176⟩⟩,150,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,304⟩⟩,150,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,560⟩⟩,150,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1072⟩⟩,150,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,208⟩⟩,150,![1, 0, 2, 3, 4, 6, 5, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,336⟩⟩,150,![1, 0, 2, 3, 4, 6, 5, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,592⟩⟩,150,![1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1104⟩⟩,150,![1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,144,![1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,144,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,144,![1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,144,![0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,144,![1, 0, 2, 3, 4, 6, 5, 8, 9, 7, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,144,![0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,144,![1, 0, 2, 3, 4, 6, 5, 8, 9, 10, 7, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,144,![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩
]

private theorem checkedParent175 : ScreenedMiddleParent [3, 5, 6, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 5, 6, 15, 15, 15, 15] = [1976, 2008, 2016, 1920, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes175) (by decide +kernel) (by decide +kernel)

def middleParentGroup15 : List Rows := [[3, 5, 6, 6, 6, 7, 15], [3, 5, 6, 6, 6, 15, 15], [3, 5, 6, 6, 7, 7, 7], [3, 5, 6, 6, 7, 7, 15], [3, 5, 6, 6, 7, 15, 15], [3, 5, 6, 6, 15, 15, 15], [3, 5, 6, 7, 7, 7, 7], [3, 5, 6, 7, 7, 7, 15], [3, 5, 6, 7, 7, 15, 15], [3, 5, 6, 7, 15, 15, 15], [3, 5, 6, 15, 15, 15, 15]]

theorem screenedMiddleParentGroup15 (masks : List Nat) (member : masks ∈ middleParentGroup15) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup15,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent166
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent169
  · exact checkedParent170
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent173
  · exact checkedParent174
  · exact checkedParent175

#print axioms screenedMiddleParentGroup15

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
