module

public import FiniteTopologySharpRise435InitialPartition
public import FiniteTopologySharpRise435GeometryBlock021
public import FiniteTopologySharpRise435GeometryBlock022
public import FiniteTopologySharpRise435GeometryBlock023

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FirstMiddle07

def initials : List Rows := [
  Block021.initial, Block022.initial, Block023.initial
]

theorem initials_exact : initial435WithFirstMiddleMask 7 = initials := by decide +kernel

end FirstMiddle07

end FiniteTopology.SortedLayerCatalogue.Shape435
