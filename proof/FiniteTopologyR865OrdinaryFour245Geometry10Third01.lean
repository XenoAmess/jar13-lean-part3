module

public import FiniteTopologyR865OrdinaryFour245GeometryData10

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem checked_p0x23y27z43 : (pilotCapsFrom (pilotTypes 0) 2 43).all
    (fun suffix => pilotRelabelMatches hints_p0x23y27 0
      (23 :: 27 :: 43 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y27z47 : (pilotCapsFrom (pilotTypes 0) 2 47).all
    (fun suffix => pilotRelabelMatches hints_p0x23y27 0
      (23 :: 27 :: 47 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y27z51 : (pilotCapsFrom (pilotTypes 0) 2 51).all
    (fun suffix => pilotRelabelMatches hints_p0x23y27 0
      (23 :: 27 :: 51 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y27z55 : (pilotCapsFrom (pilotTypes 0) 2 55).all
    (fun suffix => pilotRelabelMatches hints_p0x23y27 0
      (23 :: 27 :: 55 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y27z59 : (pilotCapsFrom (pilotTypes 0) 2 59).all
    (fun suffix => pilotRelabelMatches hints_p0x23y27 0
      (23 :: 27 :: 59 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y27z63 : (pilotCapsFrom (pilotTypes 0) 2 63).all
    (fun suffix => pilotRelabelMatches hints_p0x23y27 0
      (23 :: 27 :: 63 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y31z31 : (pilotCapsFrom (pilotTypes 0) 2 31).all
    (fun suffix => pilotRelabelMatches hints_p0x23y31 0
      (23 :: 31 :: 31 :: suffix)) = true := by
  decide +kernel

#print axioms checked_p0x23y27z43
#print axioms checked_p0x23y27z47
#print axioms checked_p0x23y27z51
#print axioms checked_p0x23y27z55
#print axioms checked_p0x23y27z59
#print axioms checked_p0x23y27z63
#print axioms checked_p0x23y31z31

end FiniteTopology.HighTarget.R865OrdinaryFour245
