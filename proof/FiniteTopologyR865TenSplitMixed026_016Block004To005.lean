module

public import FiniteTopologyR865TenSplitMixed026_016WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed026_016
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_004_checked_against_fixed_weights :
    witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_004_checked :
    witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_004_checked_against_fixed_weights blocker listed)

theorem block_005_checked_against_fixed_weights :
    witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_005_checked :
    witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_005_checked_against_fixed_weights blocker listed)

#print axioms block_004_checked_against_fixed_weights
#print axioms block_004_checked
#print axioms block_005_checked_against_fixed_weights
#print axioms block_005_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed026_016
