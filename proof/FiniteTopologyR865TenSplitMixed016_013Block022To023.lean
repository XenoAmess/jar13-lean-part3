module

public import FiniteTopologyR865TenSplitMixed016_013WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed016_013
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_022_checked_against_fixed_weights :
    witnesses022.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_022_checked :
    witnesses022.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_022_checked_against_fixed_weights blocker listed)

theorem block_023_checked_against_fixed_weights :
    witnesses023.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_023_checked :
    witnesses023.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_023_checked_against_fixed_weights blocker listed)

#print axioms block_022_checked_against_fixed_weights
#print axioms block_022_checked
#print axioms block_023_checked_against_fixed_weights
#print axioms block_023_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed016_013
