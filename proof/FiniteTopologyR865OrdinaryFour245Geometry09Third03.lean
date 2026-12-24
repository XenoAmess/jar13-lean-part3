module

public import FiniteTopologyR865OrdinaryFour245GeometryData09

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem checked_p0x23y23z43 : (pilotCapsFrom (pilotTypes 0) 2 43).all
    (fun suffix => pilotRelabelMatches hints_p0x23y23 0
      (23 :: 23 :: 43 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y23z47 : (pilotCapsFrom (pilotTypes 0) 2 47).all
    (fun suffix => pilotRelabelMatches hints_p0x23y23 0
      (23 :: 23 :: 47 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y23z51 : (pilotCapsFrom (pilotTypes 0) 2 51).all
    (fun suffix => pilotRelabelMatches hints_p0x23y23 0
      (23 :: 23 :: 51 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y23z55 : (pilotCapsFrom (pilotTypes 0) 2 55).all
    (fun suffix => pilotRelabelMatches hints_p0x23y23 0
      (23 :: 23 :: 55 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y23z59 : (pilotCapsFrom (pilotTypes 0) 2 59).all
    (fun suffix => pilotRelabelMatches hints_p0x23y23 0
      (23 :: 23 :: 59 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y23z63 : (pilotCapsFrom (pilotTypes 0) 2 63).all
    (fun suffix => pilotRelabelMatches hints_p0x23y23 0
      (23 :: 23 :: 63 :: suffix)) = true := by
  decide +kernel

#print axioms checked_p0x23y23z43
#print axioms checked_p0x23y23z47
#print axioms checked_p0x23y23z51
#print axioms checked_p0x23y23z55
#print axioms checked_p0x23y23z59
#print axioms checked_p0x23y23z63

end FiniteTopology.HighTarget.R865OrdinaryFour245
