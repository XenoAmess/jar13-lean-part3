module

public import FiniteTopologyR865OrdinaryFour245GeometryData06

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem checked_p0x15y15z31 : (pilotCapsFrom (pilotTypes 0) 2 31).all
    (fun suffix => pilotRelabelMatches hints_p0x15y15 0
      (15 :: 15 :: 31 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x15y15z39 : (pilotCapsFrom (pilotTypes 0) 2 39).all
    (fun suffix => pilotRelabelMatches hints_p0x15y15 0
      (15 :: 15 :: 39 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x15y15z43 : (pilotCapsFrom (pilotTypes 0) 2 43).all
    (fun suffix => pilotRelabelMatches hints_p0x15y15 0
      (15 :: 15 :: 43 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x15y15z47 : (pilotCapsFrom (pilotTypes 0) 2 47).all
    (fun suffix => pilotRelabelMatches hints_p0x15y15 0
      (15 :: 15 :: 47 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x15y15z51 : (pilotCapsFrom (pilotTypes 0) 2 51).all
    (fun suffix => pilotRelabelMatches hints_p0x15y15 0
      (15 :: 15 :: 51 :: suffix)) = true := by
  decide +kernel

#print axioms checked_p0x15y15z31
#print axioms checked_p0x15y15z39
#print axioms checked_p0x15y15z43
#print axioms checked_p0x15y15z47
#print axioms checked_p0x15y15z51

end FiniteTopology.HighTarget.R865OrdinaryFour245
