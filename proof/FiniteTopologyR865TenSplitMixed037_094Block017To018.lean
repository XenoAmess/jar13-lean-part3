module

public import FiniteTopologyR865TenSplitMixed037_094WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_094
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_017_checked_against_fixed_weights :
    witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_017_checked :
    witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_017_checked_against_fixed_weights blocker listed)

theorem block_018_checked_against_fixed_weights :
    witnesses018.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_018_checked :
    witnesses018.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_018_checked_against_fixed_weights blocker listed)

#print axioms block_017_checked_against_fixed_weights
#print axioms block_017_checked
#print axioms block_018_checked_against_fixed_weights
#print axioms block_018_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed037_094
