module

public import FiniteTopologyR865OrdinaryFour245SplitCaps
public import FiniteTopologyR865OrdinaryFour245GeometryData06
public import FiniteTopologyR865OrdinaryFour245Geometry06Third00
public import FiniteTopologyR865OrdinaryFour245Geometry06Third01
public import FiniteTopologyR865OrdinaryFour245Geometry06Third02
public import FiniteTopologyR865OrdinaryFour245Geometry06Third03

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem types0 : pilotTypes 0 = [3, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by
  decide +kernel

theorem verified_p0x15y15 : (pilotCapsFrom (pilotTypes 0) 3 15).all
    (fun suffix => pilotRelabelMatches hints_p0x15y15 0 (15 :: 15 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact checked_p0x15y15z15
  · exact checked_p0x15y15z23
  · exact checked_p0x15y15z27
  · exact checked_p0x15y15z31
  · exact checked_p0x15y15z39
  · exact checked_p0x15y15z43
  · exact checked_p0x15y15z47
  · exact checked_p0x15y15z51
  · exact checked_p0x15y15z55
  · exact checked_p0x15y15z59
  · exact checked_p0x15y15z63

#print axioms verified_p0x15y15

end FiniteTopology.HighTarget.R865OrdinaryFour245
