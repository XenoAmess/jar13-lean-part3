module

public import FiniteTopologyR865ElevenRoofFiveMixedModel2182Data

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2182

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true := by decide +kernel

#print axioms weights_checked

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2182
