module

public import FiniteTopologySharpRise435InitialPartition
public import FiniteTopologySharpRise435GeometryBlock017
public import FiniteTopologySharpRise435GeometryBlock018
public import FiniteTopologySharpRise435GeometryBlock019
public import FiniteTopologySharpRise435GeometryBlock020

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FirstMiddle06

def initials : List Rows := [
  Block017.initial, Block018.initial, Block019.initial, Block020.initial
]

theorem initials_exact : initial435WithFirstMiddleMask 6 = initials := by decide +kernel

end FirstMiddle06

end FiniteTopology.SortedLayerCatalogue.Shape435
