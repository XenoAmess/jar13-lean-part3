module

public import FiniteTopologyR865TenSplitMixed031_109Block000To001
public import FiniteTopologyR865TenSplitMixed031_109Block002To003
public import FiniteTopologyR865TenSplitMixed031_109Block004To005

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed031_109
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, block_000_checked, block_001_checked, block_002_checked, block_003_checked, block_004_checked, block_005_checked]

#print axioms all_fixed_blockers
end FiniteTopology.R865TenTargetReplay.SplitMixed031_109
