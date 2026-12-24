module

public import FiniteTopologyR865ElevenRoofFiveMixedModel4705Data
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4705

open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 5, 7), (2, 5, 8), (2, 5, 9), (2, 5, 10), (3, 5, 7), (3, 5, 8), (3, 5, 9), (3, 5, 10), (4, 5, 7), (4, 5, 8), (4, 5, 9), (4, 5, 10)]

private theorem triangle_roster : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem fixed_weights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster triangle_roster fixed_weights

#print axioms weights_checked

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4705
