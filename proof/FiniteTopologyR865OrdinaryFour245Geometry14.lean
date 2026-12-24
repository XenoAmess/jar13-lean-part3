module

public import FiniteTopologyR865OrdinaryFour245SplitCaps
public import FiniteTopologyR865OrdinaryFour245GeometryData14
public import FiniteTopologyR865OrdinaryFour245Geometry14Third00
public import FiniteTopologyR865OrdinaryFour245Geometry14Third01
public import FiniteTopologyR865OrdinaryFour245Geometry14Third02
public import FiniteTopologyR865OrdinaryFour245Geometry14Third03

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem types0 : pilotTypes 0 = [3, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by
  decide +kernel

theorem verified_p0x39y39 : (pilotCapsFrom (pilotTypes 0) 3 39).all
    (fun suffix => pilotRelabelMatches hints_p0x39y39 0 (39 :: 39 :: suffix)) = true := by
  apply pilotCapsFrom_all_of_children
  intro third allowed bound
  simp only [types0, List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact checked_p0x39y39z39
  · exact checked_p0x39y39z43
  · exact checked_p0x39y39z47
  · exact checked_p0x39y39z51
  · exact checked_p0x39y39z55
  · exact checked_p0x39y39z59
  · exact checked_p0x39y39z63

theorem verified_p0x39y43 : (pilotCapsFrom (pilotTypes 0) 3 43).all
    (fun suffix => pilotRelabelMatches hints_p0x39y43 0 (39 :: 43 :: suffix)) = true := by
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
  · exact checked_p0x39y43z43
  · exact checked_p0x39y43z47
  · exact checked_p0x39y43z51
  · exact checked_p0x39y43z55
  · exact checked_p0x39y43z59
  · exact checked_p0x39y43z63

theorem verified_p0x39y47 : (pilotCapsFrom (pilotTypes 0) 3 47).all
    (fun suffix => pilotRelabelMatches hints_p0x39y47 0 (39 :: 47 :: suffix)) = true := by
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
  · exact checked_p0x39y47z47
  · exact checked_p0x39y47z51
  · exact checked_p0x39y47z55
  · exact checked_p0x39y47z59
  · exact checked_p0x39y47z63

theorem verified_p0x39y51 : (pilotCapsFrom (pilotTypes 0) 3 51).all
    (fun suffix => pilotRelabelMatches hints_p0x39y51 0 (39 :: 51 :: suffix)) = true := by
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
  · exact checked_p0x39y51z51
  · exact checked_p0x39y51z55
  · exact checked_p0x39y51z59
  · exact checked_p0x39y51z63

theorem verified_p0x39y55 : (pilotCapsFrom (pilotTypes 0) 3 55).all
    (fun suffix => pilotRelabelMatches hints_p0x39y55 0 (39 :: 55 :: suffix)) = true := by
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
  · exact checked_p0x39y55z55
  · exact checked_p0x39y55z59
  · exact checked_p0x39y55z63

theorem verified_p0x39y59 : (pilotCapsFrom (pilotTypes 0) 3 59).all
    (fun suffix => pilotRelabelMatches hints_p0x39y59 0 (39 :: 59 :: suffix)) = true := by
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
  · exact checked_p0x39y59z59
  · exact checked_p0x39y59z63

theorem verified_p0x39y63 : (pilotCapsFrom (pilotTypes 0) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p0x39y63 0 (39 :: 63 :: suffix)) = true := by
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
  · exact checked_p0x39y63z63

theorem verified_p0x43y43 : (pilotCapsFrom (pilotTypes 0) 3 43).all
    (fun suffix => pilotRelabelMatches hints_p0x43y43 0 (43 :: 43 :: suffix)) = true := by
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
  · exact checked_p0x43y43z43
  · exact checked_p0x43y43z47
  · exact checked_p0x43y43z51
  · exact checked_p0x43y43z55
  · exact checked_p0x43y43z59
  · exact checked_p0x43y43z63

theorem verified_p0x43y47 : (pilotCapsFrom (pilotTypes 0) 3 47).all
    (fun suffix => pilotRelabelMatches hints_p0x43y47 0 (43 :: 47 :: suffix)) = true := by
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
  · exact checked_p0x43y47z47
  · exact checked_p0x43y47z51
  · exact checked_p0x43y47z55
  · exact checked_p0x43y47z59
  · exact checked_p0x43y47z63

theorem verified_p0x43y51 : (pilotCapsFrom (pilotTypes 0) 3 51).all
    (fun suffix => pilotRelabelMatches hints_p0x43y51 0 (43 :: 51 :: suffix)) = true := by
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
  · exact checked_p0x43y51z51
  · exact checked_p0x43y51z55
  · exact checked_p0x43y51z59
  · exact checked_p0x43y51z63

theorem verified_p0x43y55 : (pilotCapsFrom (pilotTypes 0) 3 55).all
    (fun suffix => pilotRelabelMatches hints_p0x43y55 0 (43 :: 55 :: suffix)) = true := by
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
  · exact checked_p0x43y55z55
  · exact checked_p0x43y55z59
  · exact checked_p0x43y55z63

theorem verified_p0x43y59 : (pilotCapsFrom (pilotTypes 0) 3 59).all
    (fun suffix => pilotRelabelMatches hints_p0x43y59 0 (43 :: 59 :: suffix)) = true := by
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
  · exact checked_p0x43y59z59
  · exact checked_p0x43y59z63

theorem verified_p0x43y63 : (pilotCapsFrom (pilotTypes 0) 3 63).all
    (fun suffix => pilotRelabelMatches hints_p0x43y63 0 (43 :: 63 :: suffix)) = true := by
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
  · exact checked_p0x43y63z63

theorem verified_p0x47y47 : (pilotCapsFrom (pilotTypes 0) 3 47).all
    (fun suffix => pilotRelabelMatches hints_p0x47y47 0 (47 :: 47 :: suffix)) = true := by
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
  · exact checked_p0x47y47z47
  · exact checked_p0x47y47z51
  · exact checked_p0x47y47z55
  · exact checked_p0x47y47z59
  · exact checked_p0x47y47z63

#print axioms verified_p0x39y39
#print axioms verified_p0x39y43
#print axioms verified_p0x39y47
#print axioms verified_p0x39y51
#print axioms verified_p0x39y55
#print axioms verified_p0x39y59
#print axioms verified_p0x39y63
#print axioms verified_p0x43y43
#print axioms verified_p0x43y47
#print axioms verified_p0x43y51
#print axioms verified_p0x43y55
#print axioms verified_p0x43y59
#print axioms verified_p0x43y63
#print axioms verified_p0x47y47

end FiniteTopology.HighTarget.R865OrdinaryFour245
