module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes225 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,752⟩⟩,25,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1264⟩⟩,25,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,768⟩⟩,192,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1280⟩⟩,192,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,5,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,20,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,5,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,20,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent225 : ScreenedMiddleParent [5, 5, 5, 5, 6, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 5, 5, 6, 15, 15] = [1784, 1800, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes225) (by decide +kernel) (by decide +kernel)

private def routes228 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,1008⟩⟩,27,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1520⟩⟩,27,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,768⟩⟩,193,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1280⟩⟩,193,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,10,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,30,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,10,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,30,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent228 : ScreenedMiddleParent [5, 5, 5, 5, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 5, 5, 7, 15, 15] = [2040, 1800, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes228) (by decide +kernel) (by decide +kernel)

def middleParentGroup20 : List Rows := [[5, 5, 5, 5, 6, 6, 6], [5, 5, 5, 5, 6, 6, 7], [5, 5, 5, 5, 6, 6, 15], [5, 5, 5, 5, 6, 7, 7], [5, 5, 5, 5, 6, 7, 15], [5, 5, 5, 5, 6, 15, 15], [5, 5, 5, 5, 7, 7, 7], [5, 5, 5, 5, 7, 7, 15], [5, 5, 5, 5, 7, 15, 15], [5, 5, 5, 5, 15, 15, 15], [5, 5, 5, 6, 6, 6, 6]]

theorem screenedMiddleParentGroup20 (masks : List Nat) (member : masks ∈ middleParentGroup20) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup20,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent225
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent228
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)

#print axioms screenedMiddleParentGroup20

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
