module

public import FiniteTopologyR865TenSplitMixed012_073WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed012_073
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_010_checked_against_fixed_weights :
    witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_010_checked :
    witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_010_checked_against_fixed_weights blocker listed)

theorem block_011_checked_against_fixed_weights :
    witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_011_checked :
    witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_011_checked_against_fixed_weights blocker listed)

#print axioms block_010_checked_against_fixed_weights
#print axioms block_010_checked
#print axioms block_011_checked_against_fixed_weights
#print axioms block_011_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed012_073
