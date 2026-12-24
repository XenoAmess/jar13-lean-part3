module

public import FiniteTopologyR865OrdinaryFour245SplitCaps
public import FiniteTopologyR865OrdinaryFour245GeometryData10
public import FiniteTopologyR865OrdinaryFour245Geometry10Third00
public import FiniteTopologyR865OrdinaryFour245Geometry10Third01
public import FiniteTopologyR865OrdinaryFour245Geometry10Third02
public import FiniteTopologyR865OrdinaryFour245Geometry10Third03

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem types0 : pilotTypes 0 = [3, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by
  decide +kernel

theorem verified_p0x23y27 : (pilotCapsFrom (pilotTypes 0) 3 27).all
    (fun suffix => pilotRelabelMatches hints_p0x23y27 0 (23 :: 27 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · exact checked_p0x23y27z27
  · exact checked_p0x23y27z31
  · exact checked_p0x23y27z39
  · exact checked_p0x23y27z43
  · exact checked_p0x23y27z47
  · exact checked_p0x23y27z51
  · exact checked_p0x23y27z55
  · exact checked_p0x23y27z59
  · exact checked_p0x23y27z63

theorem verified_p0x23y31 : (pilotCapsFrom (pilotTypes 0) 3 31).all
    (fun suffix => pilotRelabelMatches hints_p0x23y31 0 (23 :: 31 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · exact checked_p0x23y31z31
  · exact checked_p0x23y31z39
  · exact checked_p0x23y31z43
  · exact checked_p0x23y31z47
  · exact checked_p0x23y31z51
  · exact checked_p0x23y31z55
  · exact checked_p0x23y31z59
  · exact checked_p0x23y31z63

theorem verified_p0x23y39 : (pilotCapsFrom (pilotTypes 0) 3 39).all
    (fun suffix => pilotRelabelMatches hints_p0x23y39 0 (23 :: 39 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact checked_p0x23y39z39
  · exact checked_p0x23y39z43
  · exact checked_p0x23y39z47
  · exact checked_p0x23y39z51
  · exact checked_p0x23y39z55
  · exact checked_p0x23y39z59
  · exact checked_p0x23y39z63

#print axioms verified_p0x23y27
#print axioms verified_p0x23y31
#print axioms verified_p0x23y39

end FiniteTopology.HighTarget.R865OrdinaryFour245
