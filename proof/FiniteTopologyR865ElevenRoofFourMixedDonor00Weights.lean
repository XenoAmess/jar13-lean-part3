module

public import FiniteTopologyR865ElevenRoofFourMixedDonor00Data
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 9) := [(7, 4, 0), (7, 4, 1), (8, 4, 0), (8, 4, 1)]

private theorem checkedTriangles : checkStrictTriangles 9 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 9 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00
