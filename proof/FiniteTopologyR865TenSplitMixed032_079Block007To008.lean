module

public import FiniteTopologyR865TenSplitMixed032_079WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed032_079
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_007_checked_against_fixed_weights :
    witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_007_checked :
    witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_007_checked_against_fixed_weights blocker listed)

theorem block_008_checked_against_fixed_weights :
    witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_008_checked :
    witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_008_checked_against_fixed_weights blocker listed)

#print axioms block_007_checked_against_fixed_weights
#print axioms block_007_checked
#print axioms block_008_checked_against_fixed_weights
#print axioms block_008_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed032_079
