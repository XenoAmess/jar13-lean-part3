module

public import FiniteTopologyR865OrdinaryFour245SplitCaps
public import FiniteTopologyR865OrdinaryFour245GeometryData12
public import FiniteTopologyR865OrdinaryFour245Geometry12Third00
public import FiniteTopologyR865OrdinaryFour245Geometry12Third01
public import FiniteTopologyR865OrdinaryFour245Geometry12Third02
public import FiniteTopologyR865OrdinaryFour245Geometry12Third03

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem types0 : pilotTypes 0 = [3, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by
  decide +kernel

theorem verified_p0x27y31 : (pilotCapsFrom (pilotTypes 0) 3 31).all
    (fun suffix => pilotRelabelMatches hints_p0x27y31 0 (27 :: 31 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · exact checked_p0x27y31z31
  · exact checked_p0x27y31z39
  · exact checked_p0x27y31z43
  · exact checked_p0x27y31z47
  · exact checked_p0x27y31z51
  · exact checked_p0x27y31z55
  · exact checked_p0x27y31z59
  · exact checked_p0x27y31z63

theorem verified_p0x27y39 : (pilotCapsFrom (pilotTypes 0) 3 39).all
    (fun suffix => pilotRelabelMatches hints_p0x27y39 0 (27 :: 39 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact checked_p0x27y39z39
  · exact checked_p0x27y39z43
  · exact checked_p0x27y39z47
  · exact checked_p0x27y39z51
  · exact checked_p0x27y39z55
  · exact checked_p0x27y39z59
  · exact checked_p0x27y39z63

theorem verified_p0x27y43 : (pilotCapsFrom (pilotTypes 0) 3 43).all
    (fun suffix => pilotRelabelMatches hints_p0x27y43 0 (27 :: 43 :: suffix)) = true := by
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
  · exact checked_p0x27y43z43
  · exact checked_p0x27y43z47
  · exact checked_p0x27y43z51
  · exact checked_p0x27y43z55
  · exact checked_p0x27y43z59
  · exact checked_p0x27y43z63

theorem verified_p0x27y47 : (pilotCapsFrom (pilotTypes 0) 3 47).all
    (fun suffix => pilotRelabelMatches hints_p0x27y47 0 (27 :: 47 :: suffix)) = true := by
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
  · exact checked_p0x27y47z47
  · exact checked_p0x27y47z51
  · exact checked_p0x27y47z55
  · exact checked_p0x27y47z59
  · exact checked_p0x27y47z63

theorem verified_p0x27y51 : (pilotCapsFrom (pilotTypes 0) 3 51).all
    (fun suffix => pilotRelabelMatches hints_p0x27y51 0 (27 :: 51 :: suffix)) = true := by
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
  · exact checked_p0x27y51z51
  · exact checked_p0x27y51z55
  · exact checked_p0x27y51z59
  · exact checked_p0x27y51z63

theorem verified_p0x27y55 : (pilotCapsFrom (pilotTypes 0) 3 55).all
    (fun suffix => pilotRelabelMatches hints_p0x27y55 0 (27 :: 55 :: suffix)) = true := by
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
  · exact checked_p0x27y55z55
  · exact checked_p0x27y55z59
  · exact checked_p0x27y55z63

theorem verified_p0x27y59 : (pilotCapsFrom (pilotTypes 0) 3 59).all
    (fun suffix => pilotRelabelMatches hints_p0x27y59 0 (27 :: 59 :: suffix)) = true := by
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
  · exact checked_p0x27y59z59
  · exact checked_p0x27y59z63

theorem verified_p0x27y63 : (pilotCapsFrom (pilotTypes 0) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p0x27y63 0 (27 :: 63 :: suffix)) = true := by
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
  · exact checked_p0x27y63z63

#print axioms verified_p0x27y31
#print axioms verified_p0x27y39
#print axioms verified_p0x27y43
#print axioms verified_p0x27y47
#print axioms verified_p0x27y51
#print axioms verified_p0x27y55
#print axioms verified_p0x27y59
#print axioms verified_p0x27y63

end FiniteTopology.HighTarget.R865OrdinaryFour245
