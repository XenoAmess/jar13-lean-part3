module

public import FiniteTopologyR865TenSplitMixed028_056WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed028_056
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_014_checked_against_fixed_weights :
    witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_014_checked :
    witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_014_checked_against_fixed_weights blocker listed)

theorem block_015_checked_against_fixed_weights :
    witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_015_checked :
    witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_015_checked_against_fixed_weights blocker listed)

#print axioms block_014_checked_against_fixed_weights
#print axioms block_014_checked
#print axioms block_015_checked_against_fixed_weights
#print axioms block_015_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed028_056
