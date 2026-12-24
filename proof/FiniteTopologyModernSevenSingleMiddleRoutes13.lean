module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes144 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,1008⟩⟩,61,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1520⟩⟩,61,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,784⟩⟩,120,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1296⟩⟩,120,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,33,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,65,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,33,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,65,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent144 : ScreenedMiddleParent [3, 5, 5, 5, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 5, 5, 5, 7, 15, 15] = [2040, 1816, 2016, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes144) (by decide +kernel) (by decide +kernel)

private def routes145 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,496⟩⟩,71,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,752⟩⟩,71,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1264⟩⟩,71,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,272⟩⟩,121,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,528⟩⟩,121,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1040⟩⟩,121,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,39,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,75,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,39,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,75,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,39,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,75,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent145 : ScreenedMiddleParent [3, 5, 5, 5, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 5, 5, 5, 15, 15, 15] = [2040, 1816, 2016, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes145) (by decide +kernel) (by decide +kernel)

private def routes151 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,624⟩⟩,122,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1136⟩⟩,122,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,912⟩⟩,122,![1, 0, 2, 3, 4, 7, 8, 5, 6, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1424⟩⟩,122,![1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,59,![1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,59,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,59,![1, 0, 2, 3, 4, 7, 8, 5, 6, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,59,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent151 : ScreenedMiddleParent [3, 5, 5, 6, 6, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 5, 5, 6, 6, 15, 15] = [1656, 1944, 2016, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes151) (by decide +kernel) (by decide +kernel)

def middleParentGroup13 : List Rows := [[3, 5, 5, 5, 7, 7, 15], [3, 5, 5, 5, 7, 15, 15], [3, 5, 5, 5, 15, 15, 15], [3, 5, 5, 6, 6, 6, 6], [3, 5, 5, 6, 6, 6, 7], [3, 5, 5, 6, 6, 6, 15], [3, 5, 5, 6, 6, 7, 7], [3, 5, 5, 6, 6, 7, 15], [3, 5, 5, 6, 6, 15, 15], [3, 5, 5, 6, 7, 7, 7], [3, 5, 5, 6, 7, 7, 15]]

theorem screenedMiddleParentGroup13 (masks : List Nat) (member : masks ∈ middleParentGroup13) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup13,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent144
  · exact checkedParent145
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent151
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)

#print axioms screenedMiddleParentGroup13

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
