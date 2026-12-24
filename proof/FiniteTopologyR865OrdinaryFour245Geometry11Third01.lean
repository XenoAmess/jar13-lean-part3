module

public import FiniteTopologyR865OrdinaryFour245GeometryData11

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem checked_p0x23y51z63 : (pilotCapsFrom (pilotTypes 0) 2 63).all
    (fun suffix => pilotRelabelMatches hints_p0x23y51 0
      (23 :: 51 :: 63 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y55z55 : (pilotCapsFrom (pilotTypes 0) 2 55).all
    (fun suffix => pilotRelabelMatches hints_p0x23y55 0
      (23 :: 55 :: 55 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y55z59 : (pilotCapsFrom (pilotTypes 0) 2 59).all
    (fun suffix => pilotRelabelMatches hints_p0x23y55 0
      (23 :: 55 :: 59 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y55z63 : (pilotCapsFrom (pilotTypes 0) 2 63).all
    (fun suffix => pilotRelabelMatches hints_p0x23y55 0
      (23 :: 55 :: 63 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y59z59 : (pilotCapsFrom (pilotTypes 0) 2 59).all
    (fun suffix => pilotRelabelMatches hints_p0x23y59 0
      (23 :: 59 :: 59 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y59z63 : (pilotCapsFrom (pilotTypes 0) 2 63).all
    (fun suffix => pilotRelabelMatches hints_p0x23y59 0
      (23 :: 59 :: 63 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x23y63z63 : (pilotCapsFrom (pilotTypes 0) 2 63).all
    (fun suffix => pilotRelabelMatches hints_p0x23y63 0
      (23 :: 63 :: 63 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x27y27z27 : (pilotCapsFrom (pilotTypes 0) 2 27).all
    (fun suffix => pilotRelabelMatches hints_p0x27y27 0
      (27 :: 27 :: 27 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x27y27z31 : (pilotCapsFrom (pilotTypes 0) 2 31).all
    (fun suffix => pilotRelabelMatches hints_p0x27y27 0
      (27 :: 27 :: 31 :: suffix)) = true := by
  decide +kernel

#print axioms checked_p0x23y51z63
#print axioms checked_p0x23y55z55
#print axioms checked_p0x23y55z59
#print axioms checked_p0x23y55z63
#print axioms checked_p0x23y59z59
#print axioms checked_p0x23y59z63
#print axioms checked_p0x23y63z63
#print axioms checked_p0x27y27z27
#print axioms checked_p0x27y27z31

end FiniteTopology.HighTarget.R865OrdinaryFour245
