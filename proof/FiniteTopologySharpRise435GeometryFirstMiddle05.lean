module

public import FiniteTopologySharpRise435InitialPartition
public import FiniteTopologySharpRise435GeometryBlock015
public import FiniteTopologySharpRise435GeometryBlock016

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FirstMiddle05

def initials : List Rows := [
  Block015.initial, Block016.initial
]

theorem initials_exact : initial435WithFirstMiddleMask 5 = initials := by decide +kernel

end FirstMiddle05

end FiniteTopology.SortedLayerCatalogue.Shape435
