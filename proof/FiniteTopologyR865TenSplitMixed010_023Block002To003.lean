module

public import FiniteTopologyR865TenSplitMixed010_023WeightsChecked

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed010_023
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_002_checked_against_fixed_weights :
    witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_002_checked :
    witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_002_checked_against_fixed_weights blocker listed)

theorem block_003_checked_against_fixed_weights :
    witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets fixedEdgeWeights) = true := by
  decide +kernel

theorem block_003_checked :
    witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets fixedEdgeWeights blocker
    fixed_edge_weights_checked (List.all_eq_true.mp block_003_checked_against_fixed_weights blocker listed)

#print axioms block_002_checked_against_fixed_weights
#print axioms block_002_checked
#print axioms block_003_checked_against_fixed_weights
#print axioms block_003_checked
end FiniteTopology.R865TenTargetReplay.SplitMixed010_023
