module

public import FiniteTopologyModernSevenSingleMiddleRoutes

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def routes286 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,80⟩⟩,207,![0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,144⟩⟩,207,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,272⟩⟩,207,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,528⟩⟩,207,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1040⟩⟩,207,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,96⟩⟩,207,![1, 0, 2, 3, 5, 4, 10, 6, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,160⟩⟩,207,![1, 0, 2, 3, 5, 4, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,288⟩⟩,207,![1, 0, 2, 3, 5, 4, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,544⟩⟩,207,![1, 0, 2, 3, 5, 4, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1056⟩⟩,207,![1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨6,⟨5,64⟩⟩,176,![1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨6,⟨6,64⟩⟩,176,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,176,![1, 0, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,176,![0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,176,![1, 0, 2, 3, 5, 4, 7, 8, 6, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,176,![0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,176,![1, 0, 2, 3, 5, 4, 7, 8, 9, 6, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,176,![0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,176,![1, 0, 2, 3, 5, 4, 7, 8, 9, 10, 6, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,176,![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩
]

private theorem checkedParent286 : ScreenedMiddleParent [5, 6, 15, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 6, 15, 15, 15, 15, 15] = [2008, 2024, 2032, 1984, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes286) (by decide +kernel) (by decide +kernel)

private def routes289 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,1008⟩⟩,208,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1520⟩⟩,208,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,992⟩⟩,209,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1504⟩⟩,209,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,180,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,210,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,180,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,210,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩
]

private theorem checkedParent289 : ScreenedMiddleParent [5, 7, 7, 7, 7, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 7, 7, 7, 7, 15, 15] = [2040, 2024, 2032, 1536, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes289) (by decide +kernel) (by decide +kernel)

private def routes290 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,496⟩⟩,211,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,752⟩⟩,211,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1264⟩⟩,211,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,480⟩⟩,212,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,736⟩⟩,212,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1248⟩⟩,212,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,183,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,213,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,183,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,213,![0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,183,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,213,![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 11]⟩
]

private theorem checkedParent290 : ScreenedMiddleParent [5, 7, 7, 7, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 7, 7, 7, 15, 15, 15] = [2040, 2024, 2032, 1792, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes290) (by decide +kernel) (by decide +kernel)

private def routes291 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,240⟩⟩,214,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,368⟩⟩,214,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,624⟩⟩,214,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1136⟩⟩,214,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,224⟩⟩,215,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,352⟩⟩,215,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,608⟩⟩,215,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1120⟩⟩,215,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,186,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,216,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,186,![0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,216,![0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,186,![0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,216,![0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,186,![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,216,![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7, 11]⟩
]

private theorem checkedParent291 : ScreenedMiddleParent [5, 7, 7, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 7, 7, 15, 15, 15, 15] = [2040, 2024, 2032, 1920, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes291) (by decide +kernel) (by decide +kernel)

private def routes292 : List OneMiddleRoute := [
  ⟨⟨0,⟨1,112⟩⟩,217,![0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,176⟩⟩,217,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,304⟩⟩,217,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨0,⟨1,560⟩⟩,217,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨0,⟨1,1072⟩⟩,217,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨1,⟨2,96⟩⟩,218,![0, 1, 2, 3, 4, 5, 10, 6, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,160⟩⟩,218,![0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,288⟩⟩,218,![0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9, 11]⟩,
  ⟨⟨1,⟨2,544⟩⟩,218,![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 11]⟩,
  ⟨⟨1,⟨2,1056⟩⟩,218,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨6,⟨5,64⟩⟩,189,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨6,⟨6,64⟩⟩,219,![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨5,128⟩⟩,189,![0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩,
  ⟨⟨7,⟨6,128⟩⟩,219,![0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]⟩,
  ⟨⟨8,⟨5,256⟩⟩,189,![0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩,
  ⟨⟨8,⟨6,256⟩⟩,219,![0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11]⟩,
  ⟨⟨9,⟨5,512⟩⟩,189,![0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩,
  ⟨⟨9,⟨6,512⟩⟩,219,![0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11]⟩,
  ⟨⟨10,⟨5,1024⟩⟩,189,![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩,
  ⟨⟨10,⟨6,1024⟩⟩,219,![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6, 11]⟩
]

private theorem checkedParent292 : ScreenedMiddleParent [5, 7, 15, 15, 15, 15, 15] := by
  intro _
  unfold ScreenedMiddleInputs
  rw [show oneMiddleParent [5, 7, 15, 15, 15, 15, 15] = [2040, 2024, 2032, 1984, 0, 0, 0, 0, 0, 0, 0] from by decide +kernel]
  exact checkedMiddleInputs (entries := routes292) (by decide +kernel) (by decide +kernel)

def middleParentGroup26 : List Rows := [[5, 6, 15, 15, 15, 15, 15], [5, 7, 7, 7, 7, 7, 7], [5, 7, 7, 7, 7, 7, 15], [5, 7, 7, 7, 7, 15, 15], [5, 7, 7, 7, 15, 15, 15], [5, 7, 7, 15, 15, 15, 15], [5, 7, 15, 15, 15, 15, 15], [5, 15, 15, 15, 15, 15, 15], [6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 7], [6, 6, 6, 6, 6, 6, 15]]

theorem screenedMiddleParentGroup26 (masks : List Nat) (member : masks ∈ middleParentGroup26) :
    ScreenedMiddleParent masks := by
  simp only [middleParentGroup26,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkedParent286
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact checkedParent289
  · exact checkedParent290
  · exact checkedParent291
  · exact checkedParent292
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)
  · exact middleParentExcludedByShape _ (by decide +kernel)

#print axioms screenedMiddleParentGroup26

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
