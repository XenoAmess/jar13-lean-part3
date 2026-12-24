module

public import FiniteTopologyR865ElevenRoofFiveMixedModel2275WeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2275

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_004 :
    witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_004 blocker listed)

#print axioms checked_004

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2275
