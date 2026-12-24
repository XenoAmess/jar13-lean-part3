module

public import FiniteTopologySharpRise435GeometryBlock003Tree001
public import FiniteTopologySharpRise435GeometryReps000

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block003

def initial : Rows := [0, 0, 0, 0, 3, 12, 12]

def direct : PackedRelabelIndex := tree00272

def bank : RelabelBank := .chunked Reps000.family direct

def cache : Array Bool := #[
  false, true, true, false, true, false, false, false, true, false, false, false,
  false, false, false, false, true, true, true, true, false, false, false, false,
  false, false, false, false, false, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, true, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, true, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, true, false, false, false, true, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false
]

theorem cache_exact : commonCache initial = cache := by decide +kernel

end Block003

end FiniteTopology.SortedLayerCatalogue.Shape435
