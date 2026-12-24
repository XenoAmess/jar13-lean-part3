module

public import FiniteTopologySharpRise435InitialPartition
public import FiniteTopologySharpRise435GeometryBlock057
public import FiniteTopologySharpRise435GeometryBlock058
public import FiniteTopologySharpRise435GeometryBlock059
public import FiniteTopologySharpRise435GeometryBlock060
public import FiniteTopologySharpRise435GeometryBlock061
public import FiniteTopologySharpRise435GeometryBlock062
public import FiniteTopologySharpRise435GeometryBlock063
public import FiniteTopologySharpRise435GeometryBlock064
public import FiniteTopologySharpRise435GeometryBlock065
public import FiniteTopologySharpRise435GeometryBlock066
public import FiniteTopologySharpRise435GeometryBlock067
public import FiniteTopologySharpRise435GeometryBlock068
public import FiniteTopologySharpRise435GeometryBlock069
public import FiniteTopologySharpRise435GeometryBlock070

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FirstMiddle11

def initials : List Rows := [
  Block057.initial, Block058.initial, Block059.initial, Block060.initial, Block061.initial, Block062.initial, Block063.initial, Block064.initial,
  Block065.initial, Block066.initial, Block067.initial, Block068.initial, Block069.initial, Block070.initial
]

theorem initials_exact : initial435WithFirstMiddleMask 11 = initials := by decide +kernel

end FirstMiddle11

end FiniteTopology.SortedLayerCatalogue.Shape435
