module

public import FiniteTopologyR865TenSplitMixed010_119Block000To001
public import FiniteTopologyR865TenSplitMixed010_119Block002
public import FiniteTopologyR865TenSplitMixed010_119Block003To004
public import FiniteTopologyR865TenSplitMixed010_119Block005To006
public import FiniteTopologyR865TenSplitMixed010_119Block007To008
public import FiniteTopologyR865TenSplitMixed010_119Block009To010

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed010_119
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, block_000_checked, block_001_checked, block_002_checked, block_003_checked, block_004_checked, block_005_checked, block_006_checked, block_007_checked, block_008_checked, block_009_checked, block_010_checked]

#print axioms all_fixed_blockers
end FiniteTopology.R865TenTargetReplay.SplitMixed010_119
