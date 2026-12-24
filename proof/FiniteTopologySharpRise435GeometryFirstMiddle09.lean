module

public import FiniteTopologySharpRise435InitialPartition
public import FiniteTopologySharpRise435GeometryBlock024
public import FiniteTopologySharpRise435GeometryBlock025
public import FiniteTopologySharpRise435GeometryBlock026
public import FiniteTopologySharpRise435GeometryBlock027
public import FiniteTopologySharpRise435GeometryBlock028
public import FiniteTopologySharpRise435GeometryBlock029
public import FiniteTopologySharpRise435GeometryBlock030
public import FiniteTopologySharpRise435GeometryBlock031
public import FiniteTopologySharpRise435GeometryBlock032
public import FiniteTopologySharpRise435GeometryBlock033
public import FiniteTopologySharpRise435GeometryBlock034
public import FiniteTopologySharpRise435GeometryBlock035
public import FiniteTopologySharpRise435GeometryBlock036
public import FiniteTopologySharpRise435GeometryBlock037

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FirstMiddle09

def initials : List Rows := [
  Block024.initial, Block025.initial, Block026.initial, Block027.initial, Block028.initial, Block029.initial, Block030.initial, Block031.initial,
  Block032.initial, Block033.initial, Block034.initial, Block035.initial, Block036.initial, Block037.initial
]

theorem initials_exact : initial435WithFirstMiddleMask 9 = initials := by decide +kernel

end FirstMiddle09

end FiniteTopology.SortedLayerCatalogue.Shape435
