module

public import FiniteTopologyR865OrdinaryFour245SplitCaps
public import FiniteTopologyR865OrdinaryFour245GeometryData09
public import FiniteTopologyR865OrdinaryFour245Geometry09Third00
public import FiniteTopologyR865OrdinaryFour245Geometry09Third01
public import FiniteTopologyR865OrdinaryFour245Geometry09Third02
public import FiniteTopologyR865OrdinaryFour245Geometry09Third03

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem types0 : pilotTypes 0 = [3, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by
  decide +kernel

theorem verified_p0x15y43 : (pilotCapsFrom (pilotTypes 0) 3 43).all
    (fun suffix => pilotRelabelMatches hints_p0x15y43 0 (15 :: 43 :: suffix)) = true := by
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
  · exact checked_p0x15y43z43
  · exact checked_p0x15y43z47
  · exact checked_p0x15y43z51
  · exact checked_p0x15y43z55
  · exact checked_p0x15y43z59
  · exact checked_p0x15y43z63

theorem verified_p0x15y47 : (pilotCapsFrom (pilotTypes 0) 3 47).all
    (fun suffix => pilotRelabelMatches hints_p0x15y47 0 (15 :: 47 :: suffix)) = true := by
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
  · exact checked_p0x15y47z47
  · exact checked_p0x15y47z51
  · exact checked_p0x15y47z55
  · exact checked_p0x15y47z59
  · exact checked_p0x15y47z63

theorem verified_p0x15y51 : (pilotCapsFrom (pilotTypes 0) 3 51).all
    (fun suffix => pilotRelabelMatches hints_p0x15y51 0 (15 :: 51 :: suffix)) = true := by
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
  · exact checked_p0x15y51z51
  · exact checked_p0x15y51z55
  · exact checked_p0x15y51z59
  · exact checked_p0x15y51z63

theorem verified_p0x15y55 : (pilotCapsFrom (pilotTypes 0) 3 55).all
    (fun suffix => pilotRelabelMatches hints_p0x15y55 0 (15 :: 55 :: suffix)) = true := by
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
  · exact checked_p0x15y55z55
  · exact checked_p0x15y55z59
  · exact checked_p0x15y55z63

theorem verified_p0x15y59 : (pilotCapsFrom (pilotTypes 0) 3 59).all
    (fun suffix => pilotRelabelMatches hints_p0x15y59 0 (15 :: 59 :: suffix)) = true := by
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
  · exact checked_p0x15y59z59
  · exact checked_p0x15y59z63

theorem verified_p0x15y63 : (pilotCapsFrom (pilotTypes 0) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p0x15y63 0 (15 :: 63 :: suffix)) = true := by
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
  · exact checked_p0x15y63z63

theorem verified_p0x23y23 : (pilotCapsFrom (pilotTypes 0) 3 23).all
    (fun suffix => pilotRelabelMatches hints_p0x23y23 0 (23 :: 23 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · exact checked_p0x23y23z23
  · exact checked_p0x23y23z27
  · exact checked_p0x23y23z31
  · exact checked_p0x23y23z39
  · exact checked_p0x23y23z43
  · exact checked_p0x23y23z47
  · exact checked_p0x23y23z51
  · exact checked_p0x23y23z55
  · exact checked_p0x23y23z59
  · exact checked_p0x23y23z63

#print axioms verified_p0x15y43
#print axioms verified_p0x15y47
#print axioms verified_p0x15y51
#print axioms verified_p0x15y55
#print axioms verified_p0x15y59
#print axioms verified_p0x15y63
#print axioms verified_p0x23y23

end FiniteTopology.HighTarget.R865OrdinaryFour245
