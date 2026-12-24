module

public import FiniteTopologyR865TenSplitMixed025_022WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_022
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_012_checked_against_fixed_weights :
    witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_012_checked :
    witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_012_checked_against_fixed_weights blocker listed)

theorem block_013_checked_against_fixed_weights :
    witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_013_checked :
    witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_013_checked_against_fixed_weights blocker listed)

#print axioms block_012_checked_against_fixed_weights
#print axioms block_012_checked
#print axioms block_013_checked_against_fixed_weights
#print axioms block_013_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed025_022
