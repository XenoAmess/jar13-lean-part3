module

public import FiniteTopologyR865TenSplitMixed037_093WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_019_checked_against_fixed_weights :
    witnesses019.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_019_checked :
    witnesses019.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_019_checked_against_fixed_weights blocker listed)

theorem block_020_checked_against_fixed_weights :
    witnesses020.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_020_checked :
    witnesses020.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_020_checked_against_fixed_weights blocker listed)

#print axioms block_019_checked_against_fixed_weights
#print axioms block_019_checked
#print axioms block_020_checked_against_fixed_weights
#print axioms block_020_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
