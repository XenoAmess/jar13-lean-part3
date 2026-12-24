module

public import FiniteTopologySharpRise435InitialPartition
public import FiniteTopologySharpRise435GeometryBlock000
public import FiniteTopologySharpRise435GeometryBlock001
public import FiniteTopologySharpRise435GeometryBlock002
public import FiniteTopologySharpRise435GeometryBlock003
public import FiniteTopologySharpRise435GeometryBlock004
public import FiniteTopologySharpRise435GeometryBlock005
public import FiniteTopologySharpRise435GeometryBlock006
public import FiniteTopologySharpRise435GeometryBlock007
public import FiniteTopologySharpRise435GeometryBlock008
public import FiniteTopologySharpRise435GeometryBlock009
public import FiniteTopologySharpRise435GeometryBlock010
public import FiniteTopologySharpRise435GeometryBlock011
public import FiniteTopologySharpRise435GeometryBlock012
public import FiniteTopologySharpRise435GeometryBlock013
public import FiniteTopologySharpRise435GeometryBlock014

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FirstMiddle03

def initials : List Rows := [
  Block000.initial, Block001.initial, Block002.initial, Block003.initial, Block004.initial, Block005.initial, Block006.initial, Block007.initial,
  Block008.initial, Block009.initial, Block010.initial, Block011.initial, Block012.initial, Block013.initial, Block014.initial
]

theorem initials_exact : initial435WithFirstMiddleMask 3 = initials := by decide +kernel

end FirstMiddle03

end FiniteTopology.SortedLayerCatalogue.Shape435
