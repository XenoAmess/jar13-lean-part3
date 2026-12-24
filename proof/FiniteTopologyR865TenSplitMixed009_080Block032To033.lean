module

public import FiniteTopologyR865TenSplitMixed009_080WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_032_checked_against_fixed_weights :
    witnesses032.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_032_checked :
    witnesses032.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_032_checked_against_fixed_weights blocker listed)

theorem block_033_checked_against_fixed_weights :
    witnesses033.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_033_checked :
    witnesses033.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_033_checked_against_fixed_weights blocker listed)

#print axioms block_032_checked_against_fixed_weights
#print axioms block_032_checked
#print axioms block_033_checked_against_fixed_weights
#print axioms block_033_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
