module

public import FiniteTopologyR865OrdinaryFour245SplitCaps
public import FiniteTopologyR865OrdinaryFour245GeometryData07
public import FiniteTopologyR865OrdinaryFour245Geometry07Third00
public import FiniteTopologyR865OrdinaryFour245Geometry07Third01
public import FiniteTopologyR865OrdinaryFour245Geometry07Third02

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem types0 : pilotTypes 0 = [3, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by
  decide +kernel

theorem verified_p0x15y23 : (pilotCapsFrom (pilotTypes 0) 3 23).all
    (fun suffix => pilotRelabelMatches hints_p0x15y23 0 (15 :: 23 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · exact checked_p0x15y23z23
  · exact checked_p0x15y23z27
  · exact checked_p0x15y23z31
  · exact checked_p0x15y23z39
  · exact checked_p0x15y23z43
  · exact checked_p0x15y23z47
  · exact checked_p0x15y23z51
  · exact checked_p0x15y23z55
  · exact checked_p0x15y23z59
  · exact checked_p0x15y23z63

#print axioms verified_p0x15y23

end FiniteTopology.HighTarget.R865OrdinaryFour245
