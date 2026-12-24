module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes242 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,1008⟩⟩,85,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1520⟩⟩,85,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,896⟩⟩,196,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1408⟩⟩,196,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,42,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,88,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,42,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,88,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent242 : ScreenedMiddleParent [5, 5, 5, 7, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 5, 7, 7, 15, 15] = [2040, 1928, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes242) (by decide +kernel) (by decide +kernel)

private def routes243 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,496⟩⟩,93,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,752⟩⟩,93,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1264⟩⟩,93,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,384⟩⟩,197,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,640⟩⟩,197,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1152⟩⟩,197,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,45,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,96,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,45,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,96,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,45,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,96,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent243 : ScreenedMiddleParent [5, 5, 5, 7, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 5, 7, 15, 15, 15] = [2040, 1928, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes243) (by decide +kernel) (by decide +kernel)

private def routes250 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,560⟩⟩,119,![1, 0, 2, 3, 7, 8, 4, 5, 6, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1072⟩⟩,119,![1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,960⟩⟩,56,![1, 0, 2, 3, 7, 8, 4, 5, 6, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1472⟩⟩,56,![1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,52,![1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,21,![1, 0, 2, 3, 7, 8, 4, 5, 6, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,52,![1, 0, 2, 3, 7, 8, 4, 5, 6, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,21,![1, 0, 2, 3, 7, 8, 4, 5, 6, 10, 9, 11]⟩
]

private theorem checkedParent250 : ScreenedMiddleParent [5, 5, 6, 6, 6, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 6, 6, 6, 15, 15] = [1592, 1992, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes250) (by decide +kernel) (by decide +kernel)

def middleParentGroup22 : List Rows := [[5, 5, 5, 7, 7, 15, 15], [5, 5, 5, 7, 15, 15, 15], [5, 5, 5, 15, 15, 15, 15], [5, 5, 6, 6, 6, 6, 6], [5, 5, 6, 6, 6, 6, 7], [5, 5, 6, 6, 6, 6, 15], [5, 5, 6, 6, 6, 7, 7], [5, 5, 6, 6, 6, 7, 15], [5, 5, 6, 6, 6, 15, 15], [5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 15]]

theorem screenedMiddleParentGroup22 (masks : List Nat) (member : masks ∈ middleParentGroup22) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup22,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkedParent242
  · exact checkedParent243
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent250
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)

#print axioms screenedMiddleParentGroup22

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
