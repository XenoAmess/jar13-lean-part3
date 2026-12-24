module

public import FiniteTopologySharpRise435InitialPartition
public import FiniteTopologySharpRise435GeometryBlock115
public import FiniteTopologySharpRise435GeometryBlock116
public import FiniteTopologySharpRise435GeometryBlock117
public import FiniteTopologySharpRise435GeometryBlock118
public import FiniteTopologySharpRise435GeometryBlock119
public import FiniteTopologySharpRise435GeometryBlock120
public import FiniteTopologySharpRise435GeometryBlock121
public import FiniteTopologySharpRise435GeometryBlock122
public import FiniteTopologySharpRise435GeometryBlock123
public import FiniteTopologySharpRise435GeometryBlock124
public import FiniteTopologySharpRise435GeometryBlock125
public import FiniteTopologySharpRise435GeometryBlock126
public import FiniteTopologySharpRise435GeometryBlock127

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FirstMiddle13

def initials : List Rows := [
  Block115.initial, Block116.initial, Block117.initial, Block118.initial, Block119.initial, Block120.initial, Block121.initial, Block122.initial,
  Block123.initial, Block124.initial, Block125.initial, Block126.initial, Block127.initial
]

theorem initials_exact : initial435WithFirstMiddleMask 13 = initials := by decide +kernel

end FirstMiddle13

end FiniteTopology.SortedLayerCatalogue.Shape435
