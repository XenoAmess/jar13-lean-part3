module

public import FiniteTopologyR865TenSplitMixed028_043WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed028_043
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_024_checked_against_fixed_weights :
    witnesses024.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_024_checked :
    witnesses024.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_024_checked_against_fixed_weights blocker listed)

theorem block_025_checked_against_fixed_weights :
    witnesses025.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_025_checked :
    witnesses025.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_025_checked_against_fixed_weights blocker listed)

#print axioms block_024_checked_against_fixed_weights
#print axioms block_024_checked
#print axioms block_025_checked_against_fixed_weights
#print axioms block_025_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed028_043
