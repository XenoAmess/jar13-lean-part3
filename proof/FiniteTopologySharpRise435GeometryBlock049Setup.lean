module

public import FiniteTopologySharpRise435GeometryPartition
public import FiniteTopologySharpRise435GeometryReps027

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block049

def initial : Rows := [0, 0, 0, 0, 10, 12, 63]

def direct : PackedRelabelIndex := .empty

def bank : RelabelBank := .chunked Reps027.family direct

def cache : Array Bool := #[
  false, true, true, false, true, false, false, false, true, false, false, false,
  false, false, false, false, true, false, true, false, false, false, false, false,
  true, false, true, false, false, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, true, false, false, false,
  false, false, false, false, false, false, false, false, true, false, true, false,
  true, false, true, false, true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true
]

theorem cache_exact : commonCache initial = cache := by decide +kernel

end Block049

end FiniteTopology.SortedLayerCatalogue.Shape435
