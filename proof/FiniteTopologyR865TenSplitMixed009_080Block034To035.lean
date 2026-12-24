module

public import FiniteTopologyR865TenSplitMixed009_080WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_034_checked_against_fixed_weights :
    witnesses034.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_034_checked :
    witnesses034.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_034_checked_against_fixed_weights blocker listed)

theorem block_035_checked_against_fixed_weights :
    witnesses035.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_035_checked :
    witnesses035.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_035_checked_against_fixed_weights blocker listed)

#print axioms block_034_checked_against_fixed_weights
#print axioms block_034_checked
#print axioms block_035_checked_against_fixed_weights
#print axioms block_035_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
