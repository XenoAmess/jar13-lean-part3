module

public import FiniteTopologyR865TenSplitMixed025_108WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_108
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_020_checked_against_fixed_weights :
    witnesses020.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_020_checked :
    witnesses020.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_020_checked_against_fixed_weights blocker listed)

theorem block_021_checked_against_fixed_weights :
    witnesses021.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_021_checked :
    witnesses021.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_021_checked_against_fixed_weights blocker listed)

#print axioms block_020_checked_against_fixed_weights
#print axioms block_020_checked
#print axioms block_021_checked_against_fixed_weights
#print axioms block_021_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed025_108
