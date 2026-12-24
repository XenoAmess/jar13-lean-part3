module

public import FiniteTopologyR865OrdinaryFour245SplitCaps
public import FiniteTopologyR865OrdinaryFour245GeometryData11
public import FiniteTopologyR865OrdinaryFour245Geometry11Third00
public import FiniteTopologyR865OrdinaryFour245Geometry11Third01
public import FiniteTopologyR865OrdinaryFour245Geometry11Third02

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem types0 : pilotTypes 0 = [3, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by
  decide +kernel

theorem verified_p0x23y43 : (pilotCapsFrom (pilotTypes 0) 3 43).all
    (fun suffix => pilotRelabelMatches hints_p0x23y43 0 (23 :: 43 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact checked_p0x23y43z43
  · exact checked_p0x23y43z47
  · exact checked_p0x23y43z51
  · exact checked_p0x23y43z55
  · exact checked_p0x23y43z59
  · exact checked_p0x23y43z63

theorem verified_p0x23y47 : (pilotCapsFrom (pilotTypes 0) 3 47).all
    (fun suffix => pilotRelabelMatches hints_p0x23y47 0 (23 :: 47 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact checked_p0x23y47z47
  · exact checked_p0x23y47z51
  · exact checked_p0x23y47z55
  · exact checked_p0x23y47z59
  · exact checked_p0x23y47z63

theorem verified_p0x23y51 : (pilotCapsFrom (pilotTypes 0) 3 51).all
    (fun suffix => pilotRelabelMatches hints_p0x23y51 0 (23 :: 51 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact checked_p0x23y51z51
  · exact checked_p0x23y51z55
  · exact checked_p0x23y51z59
  · exact checked_p0x23y51z63

theorem verified_p0x23y55 : (pilotCapsFrom (pilotTypes 0) 3 55).all
    (fun suffix => pilotRelabelMatches hints_p0x23y55 0 (23 :: 55 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact checked_p0x23y55z55
  · exact checked_p0x23y55z59
  · exact checked_p0x23y55z63

theorem verified_p0x23y59 : (pilotCapsFrom (pilotTypes 0) 3 59).all
    (fun suffix => pilotRelabelMatches hints_p0x23y59 0 (23 :: 59 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact checked_p0x23y59z59
  · exact checked_p0x23y59z63

theorem verified_p0x23y63 : (pilotCapsFrom (pilotTypes 0) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p0x23y63 0 (23 :: 63 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact checked_p0x23y63z63

theorem verified_p0x27y27 : (pilotCapsFrom (pilotTypes 0) 3 27).all
    (fun suffix => pilotRelabelMatches hints_p0x27y27 0 (27 :: 27 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · exact checked_p0x27y27z27
  · exact checked_p0x27y27z31
  · exact checked_p0x27y27z39
  · exact checked_p0x27y27z43
  · exact checked_p0x27y27z47
  · exact checked_p0x27y27z51
  · exact checked_p0x27y27z55
  · exact checked_p0x27y27z59
  · exact checked_p0x27y27z63

#print axioms verified_p0x23y43
#print axioms verified_p0x23y47
#print axioms verified_p0x23y51
#print axioms verified_p0x23y55
#print axioms verified_p0x23y59
#print axioms verified_p0x23y63
#print axioms verified_p0x27y27

end FiniteTopology.HighTarget.R865OrdinaryFour245
