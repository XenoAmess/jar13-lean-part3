module

public import FiniteTopologyR865OrdinaryFour245GeometryData09

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem checked_p0x15y51z63 : (pilotCapsFrom (pilotTypes 0) 2 63).all
    (fun suffix => pilotRelabelMatches hints_p0x15y51 0
      (15 :: 51 :: 63 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x15y55z55 : (pilotCapsFrom (pilotTypes 0) 2 55).all
    (fun suffix => pilotRelabelMatches hints_p0x15y55 0
      (15 :: 55 :: 55 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x15y55z59 : (pilotCapsFrom (pilotTypes 0) 2 59).all
    (fun suffix => pilotRelabelMatches hints_p0x15y55 0
      (15 :: 55 :: 59 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x15y55z63 : (pilotCapsFrom (pilotTypes 0) 2 63).all
    (fun suffix => pilotRelabelMatches hints_p0x15y55 0
      (15 :: 55 :: 63 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x15y59z59 : (pilotCapsFrom (pilotTypes 0) 2 59).all
    (fun suffix => pilotRelabelMatches hints_p0x15y59 0
      (15 :: 59 :: 59 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x15y59z63 : (pilotCapsFrom (pilotTypes 0) 2 63).all
    (fun suffix => pilotRelabelMatches hints_p0x15y59 0
      (15 :: 59 :: 63 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x15y63z63 : (pilotCapsFrom (pilotTypes 0) 2 63).all
    (fun suffix => pilotRelabelMatches hints_p0x15y63 0
      (15 :: 63 :: 63 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y23z23 : (pilotCapsFrom (pilotTypes 0) 2 23).all
    (fun suffix => pilotRelabelMatches hints_p0x23y23 0
      (23 :: 23 :: 23 :: suffix)) = true := by
  decide +kernel

#print axioms checked_p0x15y51z63
#print axioms checked_p0x15y55z55
#print axioms checked_p0x15y55z59
#print axioms checked_p0x15y55z63
#print axioms checked_p0x15y59z59
#print axioms checked_p0x15y59z63
#print axioms checked_p0x15y63z63
#print axioms checked_p0x23y23z23

end FiniteTopology.HighTarget.R865OrdinaryFour245
