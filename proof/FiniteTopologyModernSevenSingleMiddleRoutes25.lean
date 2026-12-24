module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes275 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,272⟩⟩,195,![1, 0, 2, 3, 7, 4, 5, 6, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,528⟩⟩,195,![1, 0, 2, 3, 7, 4, 5, 6, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1040⟩⟩,195,![1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,480⟩⟩,83,![1, 0, 2, 3, 7, 4, 5, 6, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,736⟩⟩,83,![1, 0, 2, 3, 7, 4, 5, 6, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1248⟩⟩,83,![1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,77,![1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,37,![1, 0, 2, 3, 7, 4, 5, 6, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,77,![1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,37,![1, 0, 2, 3, 7, 4, 5, 6, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,77,![1, 0, 2, 3, 7, 4, 5, 6, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,37,![1, 0, 2, 3, 7, 4, 5, 6, 9, 10, 8, 11]⟩
]

private theorem checkedParent275 : ScreenedMiddleParent [5, 6, 6, 6, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 6, 6, 6, 15, 15, 15] = [1816, 2024, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes275) (by decide +kernel) (by decide +kernel)

private def routes278 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,912⟩⟩,198,![1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1424⟩⟩,198,![1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,992⟩⟩,147,![1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1504⟩⟩,147,![1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,135,![1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,89,![1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,135,![1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,89,![1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent278 : ScreenedMiddleParent [5, 6, 6, 7, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 6, 6, 7, 7, 15, 15] = [1944, 2024, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes278) (by decide +kernel) (by decide +kernel)

private def routes279 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,400⟩⟩,199,![1, 0, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,656⟩⟩,199,![1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1168⟩⟩,199,![1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,480⟩⟩,149,![1, 0, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,736⟩⟩,149,![1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1248⟩⟩,149,![1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,140,![1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,97,![1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,140,![1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,97,![1, 0, 2, 3, 6, 4, 5, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,140,![1, 0, 2, 3, 6, 4, 5, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,97,![1, 0, 2, 3, 6, 4, 5, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent279 : ScreenedMiddleParent [5, 6, 6, 7, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 6, 6, 7, 15, 15, 15] = [1944, 2024, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes279) (by decide +kernel) (by decide +kernel)

private def routes280 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,144⟩⟩,200,![1, 0, 2, 3, 6, 4, 5, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,272⟩⟩,200,![1, 0, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,528⟩⟩,200,![1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1040⟩⟩,200,![1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,224⟩⟩,151,![1, 0, 2, 3, 6, 4, 5, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,352⟩⟩,151,![1, 0, 2, 3, 6, 4, 5, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,608⟩⟩,151,![1, 0, 2, 3, 6, 4, 5, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1120⟩⟩,151,![1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,145,![1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,103,![1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,145,![1, 0, 2, 3, 6, 4, 5, 8, 7, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,103,![1, 0, 2, 3, 6, 4, 5, 8, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,145,![1, 0, 2, 3, 6, 4, 5, 8, 9, 7, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,103,![1, 0, 2, 3, 6, 4, 5, 8, 9, 7, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,145,![1, 0, 2, 3, 6, 4, 5, 8, 9, 10, 7, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,103,![1, 0, 2, 3, 6, 4, 5, 8, 9, 10, 7, 11]⟩
]

private theorem checkedParent280 : ScreenedMiddleParent [5, 6, 6, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 6, 6, 15, 15, 15, 15] = [1944, 2024, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes280) (by decide +kernel) (by decide +kernel)

private def routes283 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,976⟩⟩,204,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1488⟩⟩,204,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,992⟩⟩,204,![1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1504⟩⟩,204,![1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,157,![1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,157,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,157,![1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,157,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent283 : ScreenedMiddleParent [5, 6, 7, 7, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 6, 7, 7, 7, 15, 15] = [2008, 2024, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes283) (by decide +kernel) (by decide +kernel)

private def routes284 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,464⟩⟩,205,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,720⟩⟩,205,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1232⟩⟩,205,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,480⟩⟩,205,![1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,736⟩⟩,205,![1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1248⟩⟩,205,![1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,164,![1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,164,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,164,![1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,164,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,164,![1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,164,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent284 : ScreenedMiddleParent [5, 6, 7, 7, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 6, 7, 7, 15, 15, 15] = [2008, 2024, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes284) (by decide +kernel) (by decide +kernel)

private def routes285 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,208⟩⟩,206,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,336⟩⟩,206,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,592⟩⟩,206,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1104⟩⟩,206,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,224⟩⟩,206,![1, 0, 2, 3, 5, 4, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,352⟩⟩,206,![1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,608⟩⟩,206,![1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1120⟩⟩,206,![1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,171,![1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,171,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,171,![1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,171,![0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,171,![1, 0, 2, 3, 5, 4, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,171,![0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,171,![1, 0, 2, 3, 5, 4, 6, 8, 9, 10, 7, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,171,![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩
]

private theorem checkedParent285 : ScreenedMiddleParent [5, 6, 7, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 6, 7, 15, 15, 15, 15] = [2008, 2024, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes285) (by decide +kernel) (by decide +kernel)

def middleParentGroup25 : List Rows := [[5, 6, 6, 6, 15, 15, 15], [5, 6, 6, 7, 7, 7, 7], [5, 6, 6, 7, 7, 7, 15], [5, 6, 6, 7, 7, 15, 15], [5, 6, 6, 7, 15, 15, 15], [5, 6, 6, 15, 15, 15, 15], [5, 6, 7, 7, 7, 7, 7], [5, 6, 7, 7, 7, 7, 15], [5, 6, 7, 7, 7, 15, 15], [5, 6, 7, 7, 15, 15, 15], [5, 6, 7, 15, 15, 15, 15]]

theorem screenedMiddleParentGroup25 (masks : List Nat) (member : masks ∈ middleParentGroup25) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup25,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkedParent275
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent278
  · exact checkedParent279
  · exact checkedParent280
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent283
  · exact checkedParent284
  · exact checkedParent285

#print axioms screenedMiddleParentGroup25

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
