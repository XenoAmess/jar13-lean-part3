module

public import FiniteTopologyR865OrdinaryFour245GeometryData06

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem checked_p0x15y15z55 : (pilotCapsFrom (pilotTypes 0) 2 55).all
    (fun suffix => pilotRelabelMatches hints_p0x15y15 0
      (15 :: 15 :: 55 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x15y15z59 : (pilotCapsFrom (pilotTypes 0) 2 59).all
    (fun suffix => pilotRelabelMatches hints_p0x15y15 0
      (15 :: 15 :: 59 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x15y15z63 : (pilotCapsFrom (pilotTypes 0) 2 63).all
    (fun suffix => pilotRelabelMatches hints_p0x15y15 0
      (15 :: 15 :: 63 :: suffix)) = true := by
  decide +kernel

#print axioms checked_p0x15y15z55
#print axioms checked_p0x15y15z59
#print axioms checked_p0x15y15z63

end FiniteTopology.HighTarget.R865OrdinaryFour245
