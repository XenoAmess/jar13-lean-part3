module

public import FiniteTopologyR865OrdinaryFour245SplitCaps
public import FiniteTopologyR865OrdinaryFour245GeometryData13
public import FiniteTopologyR865OrdinaryFour245Geometry13Third00
public import FiniteTopologyR865OrdinaryFour245Geometry13Third01
public import FiniteTopologyR865OrdinaryFour245Geometry13Third02
public import FiniteTopologyR865OrdinaryFour245Geometry13Third03

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem types0 : pilotTypes 0 = [3, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by
  decide +kernel

theorem verified_p0x31y31 : (pilotCapsFrom (pilotTypes 0) 3 31).all
    (fun suffix => pilotRelabelMatches hints_p0x31y31 0 (31 :: 31 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · exact checked_p0x31y31z31
  · exact checked_p0x31y31z39
  · exact checked_p0x31y31z43
  · exact checked_p0x31y31z47
  · exact checked_p0x31y31z51
  · exact checked_p0x31y31z55
  · exact checked_p0x31y31z59
  · exact checked_p0x31y31z63

theorem verified_p0x31y39 : (pilotCapsFrom (pilotTypes 0) 3 39).all
    (fun suffix => pilotRelabelMatches hints_p0x31y39 0 (31 :: 39 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact checked_p0x31y39z39
  · exact checked_p0x31y39z43
  · exact checked_p0x31y39z47
  · exact checked_p0x31y39z51
  · exact checked_p0x31y39z55
  · exact checked_p0x31y39z59
  · exact checked_p0x31y39z63

theorem verified_p0x31y43 : (pilotCapsFrom (pilotTypes 0) 3 43).all
    (fun suffix => pilotRelabelMatches hints_p0x31y43 0 (31 :: 43 :: suffix)) = true := by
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
  · exact checked_p0x31y43z43
  · exact checked_p0x31y43z47
  · exact checked_p0x31y43z51
  · exact checked_p0x31y43z55
  · exact checked_p0x31y43z59
  · exact checked_p0x31y43z63

theorem verified_p0x31y47 : (pilotCapsFrom (pilotTypes 0) 3 47).all
    (fun suffix => pilotRelabelMatches hints_p0x31y47 0 (31 :: 47 :: suffix)) = true := by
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
  · exact checked_p0x31y47z47
  · exact checked_p0x31y47z51
  · exact checked_p0x31y47z55
  · exact checked_p0x31y47z59
  · exact checked_p0x31y47z63

theorem verified_p0x31y51 : (pilotCapsFrom (pilotTypes 0) 3 51).all
    (fun suffix => pilotRelabelMatches hints_p0x31y51 0 (31 :: 51 :: suffix)) = true := by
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
  · exact checked_p0x31y51z51
  · exact checked_p0x31y51z55
  · exact checked_p0x31y51z59
  · exact checked_p0x31y51z63

theorem verified_p0x31y55 : (pilotCapsFrom (pilotTypes 0) 3 55).all
    (fun suffix => pilotRelabelMatches hints_p0x31y55 0 (31 :: 55 :: suffix)) = true := by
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
  · exact checked_p0x31y55z55
  · exact checked_p0x31y55z59
  · exact checked_p0x31y55z63

theorem verified_p0x31y59 : (pilotCapsFrom (pilotTypes 0) 3 59).all
    (fun suffix => pilotRelabelMatches hints_p0x31y59 0 (31 :: 59 :: suffix)) = true := by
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
  · exact checked_p0x31y59z59
  · exact checked_p0x31y59z63

theorem verified_p0x31y63 : (pilotCapsFrom (pilotTypes 0) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p0x31y63 0 (31 :: 63 :: suffix)) = true := by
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
  · exact checked_p0x31y63z63

#print axioms verified_p0x31y31
#print axioms verified_p0x31y39
#print axioms verified_p0x31y43
#print axioms verified_p0x31y47
#print axioms verified_p0x31y51
#print axioms verified_p0x31y55
#print axioms verified_p0x31y59
#print axioms verified_p0x31y63

end FiniteTopology.HighTarget.R865OrdinaryFour245
