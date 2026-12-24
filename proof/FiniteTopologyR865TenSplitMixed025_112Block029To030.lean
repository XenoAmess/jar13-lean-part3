module

public import FiniteTopologyR865TenSplitMixed025_112WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_029_checked_against_fixed_weights :
    witnesses029.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_029_checked :
    witnesses029.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_029_checked_against_fixed_weights blocker listed)

theorem block_030_checked_against_fixed_weights :
    witnesses030.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_030_checked :
    witnesses030.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_030_checked_against_fixed_weights blocker listed)

#print axioms block_029_checked_against_fixed_weights
#print axioms block_029_checked
#print axioms block_030_checked_against_fixed_weights
#print axioms block_030_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
