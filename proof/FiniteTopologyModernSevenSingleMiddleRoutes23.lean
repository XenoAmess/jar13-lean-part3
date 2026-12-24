module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes253 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,816⟩⟩,125,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1328⟩⟩,125,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,960⟩⟩,125,![1, 0, 2, 3, 6, 7, 4, 5, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1472⟩⟩,125,![1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,68,![1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,68,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,68,![1, 0, 2, 3, 6, 7, 4, 5, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,68,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent253 : ScreenedMiddleParent [5, 5, 6, 6, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 6, 6, 7, 15, 15] = [1848, 1992, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes253) (by decide +kernel) (by decide +kernel)

private def routes254 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,304⟩⟩,129,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,560⟩⟩,129,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1072⟩⟩,129,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,448⟩⟩,129,![1, 0, 2, 3, 6, 7, 4, 5, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,704⟩⟩,129,![1, 0, 2, 3, 6, 7, 4, 5, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1216⟩⟩,129,![1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,78,![1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,78,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,78,![1, 0, 2, 3, 6, 7, 4, 5, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,78,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,78,![1, 0, 2, 3, 6, 7, 4, 5, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,78,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent254 : ScreenedMiddleParent [5, 5, 6, 6, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 6, 6, 15, 15, 15] = [1848, 1992, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes254) (by decide +kernel) (by decide +kernel)

private def routes257 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,944⟩⟩,147,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1456⟩⟩,147,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,960⟩⟩,198,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1472⟩⟩,198,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,89,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,135,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,89,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,135,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent257 : ScreenedMiddleParent [5, 5, 6, 7, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 6, 7, 7, 15, 15] = [1976, 1992, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes257) (by decide +kernel) (by decide +kernel)

private def routes258 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,432⟩⟩,149,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,688⟩⟩,149,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1200⟩⟩,149,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,448⟩⟩,199,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,704⟩⟩,199,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1216⟩⟩,199,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,97,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,140,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,97,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,140,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,97,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,140,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent258 : ScreenedMiddleParent [5, 5, 6, 7, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 6, 7, 15, 15, 15] = [1976, 1992, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes258) (by decide +kernel) (by decide +kernel)

private def routes259 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,176⟩⟩,151,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,304⟩⟩,151,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,560⟩⟩,151,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1072⟩⟩,151,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,192⟩⟩,200,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,320⟩⟩,200,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,576⟩⟩,200,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1088⟩⟩,200,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,103,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,145,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,103,![0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,145,![0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,103,![0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,145,![0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,103,![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,145,![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩
]

private theorem checkedParent259 : ScreenedMiddleParent [5, 5, 6, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 6, 15, 15, 15, 15] = [1976, 1992, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes259) (by decide +kernel) (by decide +kernel)

private def routes262 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,1008⟩⟩,153,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1520⟩⟩,153,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,960⟩⟩,201,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1472⟩⟩,201,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,108,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,156,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,108,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,156,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent262 : ScreenedMiddleParent [5, 5, 7, 7, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 7, 7, 7, 15, 15] = [2040, 1992, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes262) (by decide +kernel) (by decide +kernel)

private def routes263 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,496⟩⟩,160,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,752⟩⟩,160,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1264⟩⟩,160,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,448⟩⟩,202,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,704⟩⟩,202,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1216⟩⟩,202,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,111,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,163,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,111,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,163,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,111,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,163,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent263 : ScreenedMiddleParent [5, 5, 7, 7, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 5, 7, 7, 15, 15, 15] = [2040, 1992, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes263) (by decide +kernel) (by decide +kernel)

def middleParentGroup23 : List Rows := [[5, 5, 6, 6, 7, 15, 15], [5, 5, 6, 6, 15, 15, 15], [5, 5, 6, 7, 7, 7, 7], [5, 5, 6, 7, 7, 7, 15], [5, 5, 6, 7, 7, 15, 15], [5, 5, 6, 7, 15, 15, 15], [5, 5, 6, 15, 15, 15, 15], [5, 5, 7, 7, 7, 7, 7], [5, 5, 7, 7, 7, 7, 15], [5, 5, 7, 7, 7, 15, 15], [5, 5, 7, 7, 15, 15, 15]]

theorem screenedMiddleParentGroup23 (masks : List Nat) (member : masks ∈ middleParentGroup23) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup23,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkedParent253
  · exact checkedParent254
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent257
  · exact checkedParent258
  · exact checkedParent259
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent262
  · exact checkedParent263

#print axioms screenedMiddleParentGroup23

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
