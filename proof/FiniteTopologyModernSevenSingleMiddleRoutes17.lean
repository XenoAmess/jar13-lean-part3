module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes187 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,528⟩⟩,117,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1040⟩⟩,117,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,1008⟩⟩,14,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1520⟩⟩,14,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,18,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,7,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,18,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,7,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent187 : ScreenedMiddleParent [3, 6, 6, 6, 6, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 6, 6, 6, 6, 15, 15] = [1560, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes187) (by decide +kernel) (by decide +kernel)

private def routes190 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,784⟩⟩,120,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1296⟩⟩,120,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,1008⟩⟩,61,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1520⟩⟩,61,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,65,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,33,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,65,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,33,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent190 : ScreenedMiddleParent [3, 6, 6, 6, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 6, 6, 6, 7, 15, 15] = [1816, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes190) (by decide +kernel) (by decide +kernel)

private def routes191 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,272⟩⟩,121,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,528⟩⟩,121,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1040⟩⟩,121,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,496⟩⟩,71,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,752⟩⟩,71,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1264⟩⟩,71,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,75,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,39,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,75,![1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,39,![1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,75,![1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,39,![1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent191 : ScreenedMiddleParent [3, 6, 6, 6, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 6, 6, 6, 15, 15, 15] = [1816, 2040, 2016, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes191) (by decide +kernel) (by decide +kernel)

private def routes194 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,912⟩⟩,132,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1424⟩⟩,132,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,1008⟩⟩,131,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1520⟩⟩,131,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,133,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,91,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,133,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,91,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent194 : ScreenedMiddleParent [3, 6, 6, 7, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 6, 6, 7, 7, 15, 15] = [1944, 2040, 2016, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes194) (by decide +kernel) (by decide +kernel)

private def routes195 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,400⟩⟩,137,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,656⟩⟩,137,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1168⟩⟩,137,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,496⟩⟩,136,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,752⟩⟩,136,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1264⟩⟩,136,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,138,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,99,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,138,![1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,99,![1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,138,![1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,99,![1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent195 : ScreenedMiddleParent [3, 6, 6, 7, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 6, 6, 7, 15, 15, 15] = [1944, 2040, 2016, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes195) (by decide +kernel) (by decide +kernel)

private def routes196 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,144⟩⟩,142,![1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,272⟩⟩,142,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,528⟩⟩,142,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1040⟩⟩,142,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,240⟩⟩,141,![1, 0, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,368⟩⟩,141,![1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,624⟩⟩,141,![1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1136⟩⟩,141,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,143,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,105,![1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,143,![1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,105,![1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,143,![1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,105,![1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,143,![1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,105,![1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩
]

private theorem checkedParent196 : ScreenedMiddleParent [3, 6, 6, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [3, 6, 6, 15, 15, 15, 15] = [1944, 2040, 2016, 1920, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes196) (by decide +kernel) (by decide +kernel)

def middleParentGroup17 : List Rows := [[3, 6, 6, 6, 6, 15, 15], [3, 6, 6, 6, 7, 7, 7], [3, 6, 6, 6, 7, 7, 15], [3, 6, 6, 6, 7, 15, 15], [3, 6, 6, 6, 15, 15, 15], [3, 6, 6, 7, 7, 7, 7], [3, 6, 6, 7, 7, 7, 15], [3, 6, 6, 7, 7, 15, 15], [3, 6, 6, 7, 15, 15, 15], [3, 6, 6, 15, 15, 15, 15], [3, 6, 7, 7, 7, 7, 7]]

theorem screenedMiddleParentGroup17 (masks : List Nat) (member : masks ∈ middleParentGroup17) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup17,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkedParent187
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent190
  · exact checkedParent191
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent194
  · exact checkedParent195
  · exact checkedParent196
  · exact middleParentExcludedByShape _ (by decide +kernel)

#print axioms screenedMiddleParentGroup17

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
