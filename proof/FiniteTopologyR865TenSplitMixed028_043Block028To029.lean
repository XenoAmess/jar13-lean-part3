module

public import FiniteTopologyR865TenSplitMixed028_043WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed028_043
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_028_checked_against_fixed_weights :
    witnesses028.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_028_checked :
    witnesses028.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_028_checked_against_fixed_weights blocker listed)

theorem block_029_checked_against_fixed_weights :
    witnesses029.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_029_checked :
    witnesses029.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_029_checked_against_fixed_weights blocker listed)

#print axioms block_028_checked_against_fixed_weights
#print axioms block_028_checked
#print axioms block_029_checked_against_fixed_weights
#print axioms block_029_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed028_043
