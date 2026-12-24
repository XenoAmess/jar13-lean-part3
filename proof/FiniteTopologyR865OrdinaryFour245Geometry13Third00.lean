module

public import FiniteTopologyR865OrdinaryFour245GeometryData13

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour245

open SortedLayerCatalogue

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem checked_p0x31y31z31 : (pilotCapsFrom (pilotTypes 0) 2 31).all
    (fun suffix => pilotRelabelMatches hints_p0x31y31 0
      (31 :: 31 :: 31 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x31y31z39 : (pilotCapsFrom (pilotTypes 0) 2 39).all
    (fun suffix => pilotRelabelMatches hints_p0x31y31 0
      (31 :: 31 :: 39 :: suffix)) = true := by
  decide +kernel

theorem checked_p0x31y31z43 : (pilotCapsFrom (pilotTypes 0) 2 43).all
    (fun suffix => pilotRelabelMatches hints_p0x31y31 0
      (31 :: 31 :: 43 :: suffix)) = true := by
  decide +kernel

#print axioms checked_p0x31y31z31
#print axioms checked_p0x31y31z39
#print axioms checked_p0x31y31z43

end FiniteTopology.HighTarget.R865OrdinaryFour245
