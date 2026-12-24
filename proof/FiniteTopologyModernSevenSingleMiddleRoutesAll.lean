module

public import FiniteTopologyModernSevenSingleMiddleRoutes00
public import FiniteTopologyModernSevenSingleMiddleRoutes01
public import FiniteTopologyModernSevenSingleMiddleRoutes02
public import FiniteTopologyModernSevenSingleMiddleRoutes03
public import FiniteTopologyModernSevenSingleMiddleRoutes04
public import FiniteTopologyModernSevenSingleMiddleRoutes05
public import FiniteTopologyModernSevenSingleMiddleRoutes06
public import FiniteTopologyModernSevenSingleMiddleRoutes07
public import FiniteTopologyModernSevenSingleMiddleRoutes08
public import FiniteTopologyModernSevenSingleMiddleRoutes09
public import FiniteTopologyModernSevenSingleMiddleRoutes10
public import FiniteTopologyModernSevenSingleMiddleRoutes11
public import FiniteTopologyModernSevenSingleMiddleRoutes12
public import FiniteTopologyModernSevenSingleMiddleRoutes13
public import FiniteTopologyModernSevenSingleMiddleRoutes14
public import FiniteTopologyModernSevenSingleMiddleRoutes15
public import FiniteTopologyModernSevenSingleMiddleRoutes16
public import FiniteTopologyModernSevenSingleMiddleRoutes17
public import FiniteTopologyModernSevenSingleMiddleRoutes18
public import FiniteTopologyModernSevenSingleMiddleRoutes19
public import FiniteTopologyModernSevenSingleMiddleRoutes20
public import FiniteTopologyModernSevenSingleMiddleRoutes21
public import FiniteTopologyModernSevenSingleMiddleRoutes22
public import FiniteTopologyModernSevenSingleMiddleRoutes23
public import FiniteTopologyModernSevenSingleMiddleRoutes24
public import FiniteTopologyModernSevenSingleMiddleRoutes25
public import FiniteTopologyModernSevenSingleMiddleRoutes26
public import FiniteTopologyModernSevenSingleMiddleRoutes27
public import FiniteTopologyModernSevenSingleMiddleRoutes28
public import FiniteTopologyModernSevenSingleMiddleRoutes29

@[expose] public section

set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenSame

private def allMiddleParentGroups : List (List Rows) := [
    middleParentGroup00,
    middleParentGroup01,
    middleParentGroup02,
    middleParentGroup03,
    middleParentGroup04,
    middleParentGroup05,
    middleParentGroup06,
    middleParentGroup07,
    middleParentGroup08,
    middleParentGroup09,
    middleParentGroup10,
    middleParentGroup11,
    middleParentGroup12,
    middleParentGroup13,
    middleParentGroup14,
    middleParentGroup15,
    middleParentGroup16,
    middleParentGroup17,
    middleParentGroup18,
    middleParentGroup19,
    middleParentGroup20,
    middleParentGroup21,
    middleParentGroup22,
    middleParentGroup23,
    middleParentGroup24,
    middleParentGroup25,
    middleParentGroup26,
    middleParentGroup27,
    middleParentGroup28,
    middleParentGroup29
]

private theorem oneMiddleAllParentGroup :
    allMiddleParentGroups.flatten = maskMultisets singleMiddlePeaks 7 0 := by
  decide +kernel

theorem screenedMiddleParent {masks : List Nat}
    (member : masks ∈ maskMultisets singleMiddlePeaks 7 0) :
    ScreenedMiddleParent masks := by
  rw [← oneMiddleAllParentGroup] at member
  obtain ⟨group,listed,covers⟩ := List.mem_flatten.mp member
  simp only [allMiddleParentGroups,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact screenedMiddleParentGroup00 masks covers
  · exact screenedMiddleParentGroup01 masks covers
  · exact screenedMiddleParentGroup02 masks covers
  · exact screenedMiddleParentGroup03 masks covers
  · exact screenedMiddleParentGroup04 masks covers
  · exact screenedMiddleParentGroup05 masks covers
  · exact screenedMiddleParentGroup06 masks covers
  · exact screenedMiddleParentGroup07 masks covers
  · exact screenedMiddleParentGroup08 masks covers
  · exact screenedMiddleParentGroup09 masks covers
  · exact screenedMiddleParentGroup10 masks covers
  · exact screenedMiddleParentGroup11 masks covers
  · exact screenedMiddleParentGroup12 masks covers
  · exact screenedMiddleParentGroup13 masks covers
  · exact screenedMiddleParentGroup14 masks covers
  · exact screenedMiddleParentGroup15 masks covers
  · exact screenedMiddleParentGroup16 masks covers
  · exact screenedMiddleParentGroup17 masks covers
  · exact screenedMiddleParentGroup18 masks covers
  · exact screenedMiddleParentGroup19 masks covers
  · exact screenedMiddleParentGroup20 masks covers
  · exact screenedMiddleParentGroup21 masks covers
  · exact screenedMiddleParentGroup22 masks covers
  · exact screenedMiddleParentGroup23 masks covers
  · exact screenedMiddleParentGroup24 masks covers
  · exact screenedMiddleParentGroup25 masks covers
  · exact screenedMiddleParentGroup26 masks covers
  · exact screenedMiddleParentGroup27 masks covers
  · exact screenedMiddleParentGroup28 masks covers
  · exact screenedMiddleParentGroup29 masks covers

#print axioms screenedMiddleParent

end FiniteTopology.MarkedOrder.TwelveDeepSevenSame
