module

public import FiniteTopologyR865OrdinaryFour245GeometryData08

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem checked_p0x15y27z27 : (pilotCapsFrom (pilotTypes 0) 2 27).all
    (fun suffix => pilotRelabelMatches hints_p0x15y27 0
      (15 :: 27 :: 27 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x15y27z31 : (pilotCapsFrom (pilotTypes 0) 2 31).all
    (fun suffix => pilotRelabelMatches hints_p0x15y27 0
      (15 :: 27 :: 31 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x15y27z39 : (pilotCapsFrom (pilotTypes 0) 2 39).all
    (fun suffix => pilotRelabelMatches hints_p0x15y27 0
      (15 :: 27 :: 39 :: suffix)) = true := by
  decide +kernel

#print axioms checked_p0x15y27z27
#print axioms checked_p0x15y27z31
#print axioms checked_p0x15y27z39

end FiniteTopology.HighTarget.R865OrdinaryFour245
