module

public import FiniteTopologyR865ExceptionalNineMixedBlockData

@[expose] public section

namespace FiniteTopology.R865ExceptionalNineFirstLoss
open Topology

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem block_011_checked : witnesses011.all (FirstCoverCocycleBlocker.check order facets) = true := by
  decide +kernel

#print axioms block_011_checked

end FiniteTopology.R865ExceptionalNineFirstLoss
