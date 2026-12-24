module

public import FiniteTopologyR865TenSplitMixed021_041WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_031_checked_against_fixed_weights :
    witnesses031.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_031_checked :
    witnesses031.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_031_checked_against_fixed_weights blocker listed)

theorem block_032_checked_against_fixed_weights :
    witnesses032.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_032_checked :
    witnesses032.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_032_checked_against_fixed_weights blocker listed)

#print axioms block_031_checked_against_fixed_weights
#print axioms block_031_checked
#print axioms block_032_checked_against_fixed_weights
#print axioms block_032_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
