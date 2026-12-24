module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes088 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,1008⟩⟩,60,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1520⟩⟩,60,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,816⟩⟩,62,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1328⟩⟩,62,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,69,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,63,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,69,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,63,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent088 : ScreenedMiddleParent [3, 3, 5, 5, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 5, 5, 7, 15, 15] = [2040, 1848, 1984, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes088) (by decide +kernel) (by decide +kernel)

private def routes089 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,496⟩⟩,70,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,752⟩⟩,70,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1264⟩⟩,70,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,304⟩⟩,72,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,560⟩⟩,72,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1072⟩⟩,72,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,79,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,73,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,79,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,73,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,79,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,73,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent089 : ScreenedMiddleParent [3, 3, 5, 5, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 5, 5, 15, 15, 15] = [2040, 1848, 1984, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes089) (by decide +kernel) (by decide +kernel)

private def routes095 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,624⟩⟩,55,![1, 0, 2, 3, 4, 5, 8, 6, 7, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1136⟩⟩,55,![1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,944⟩⟩,53,![1, 0, 2, 3, 4, 5, 8, 6, 7, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1456⟩⟩,53,![1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,57,![1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,51,![1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,57,![1, 0, 2, 3, 4, 5, 8, 6, 7, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,51,![1, 0, 2, 3, 4, 5, 8, 6, 7, 10, 9, 11]⟩
]

private theorem checkedParent095 : ScreenedMiddleParent [3, 3, 5, 6, 6, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 5, 6, 6, 15, 15] = [1656, 1976, 1984, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes095) (by decide +kernel) (by decide +kernel)

private def routes098 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,880⟩⟩,80,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1392⟩⟩,80,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,944⟩⟩,80,![1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1456⟩⟩,80,![1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,64,![1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,64,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,64,![1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,64,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent098 : ScreenedMiddleParent [3, 3, 5, 6, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 3, 5, 6, 7, 15, 15] = [1912, 1976, 1984, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes098) (by decide +kernel) (by decide +kernel)

def middleParentGroup08 : List Rows := [[3, 3, 5, 5, 7, 15, 15], [3, 3, 5, 5, 15, 15, 15], [3, 3, 5, 6, 6, 6, 6], [3, 3, 5, 6, 6, 6, 7], [3, 3, 5, 6, 6, 6, 15], [3, 3, 5, 6, 6, 7, 7], [3, 3, 5, 6, 6, 7, 15], [3, 3, 5, 6, 6, 15, 15], [3, 3, 5, 6, 7, 7, 7], [3, 3, 5, 6, 7, 7, 15], [3, 3, 5, 6, 7, 15, 15]]

theorem screenedMiddleParentGroup08 (masks : List Nat) (member : masks ∈ middleParentGroup08) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup08,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkedParent088
  · exact checkedParent089
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent095
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent098

#print axioms screenedMiddleParentGroup08

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
