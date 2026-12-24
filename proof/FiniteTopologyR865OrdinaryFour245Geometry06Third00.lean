module

public import FiniteTopologyR865OrdinaryFour245GeometryData06

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem checked_p0x15y15z15 : (pilotCapsFrom (pilotTypes 0) 2 15).all
    (fun suffix => pilotRelabelMatches hints_p0x15y15 0
      (15 :: 15 :: 15 :: suffix)) = true := by
  decide +kernel

#print axioms checked_p0x15y15z15

end FiniteTopology.HighTarget.R865OrdinaryFour245
