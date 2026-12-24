module

public import FiniteTopologyR865OrdinaryFour245GeometryData07

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem checked_p0x15y23z23 : (pilotCapsFrom (pilotTypes 0) 2 23).all
    (fun suffix => pilotRelabelMatches hints_p0x15y23 0
      (15 :: 23 :: 23 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x15y23z27 : (pilotCapsFrom (pilotTypes 0) 2 27).all
    (fun suffix => pilotRelabelMatches hints_p0x15y23 0
      (15 :: 23 :: 27 :: suffix)) = true := by
  decide +kernel

#print axioms checked_p0x15y23z23
#print axioms checked_p0x15y23z27

end FiniteTopology.HighTarget.R865OrdinaryFour245
