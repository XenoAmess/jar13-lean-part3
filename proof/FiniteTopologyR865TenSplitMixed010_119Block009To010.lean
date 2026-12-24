module

public import FiniteTopologyR865TenSplitMixed010_119WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed010_119
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_009_checked_against_fixed_weights :
    witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_009_checked :
    witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_009_checked_against_fixed_weights blocker listed)

theorem block_010_checked_against_fixed_weights :
    witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_010_checked :
    witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_010_checked_against_fixed_weights blocker listed)

#print axioms block_009_checked_against_fixed_weights
#print axioms block_009_checked
#print axioms block_010_checked_against_fixed_weights
#print axioms block_010_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed010_119
