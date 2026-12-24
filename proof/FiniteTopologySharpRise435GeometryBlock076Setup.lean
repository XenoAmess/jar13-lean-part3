module

public import FiniteTopologySharpRise435GeometryBlock076Tree001
public import FiniteTopologySharpRise435GeometryReps029

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block076

def initial : Rows := [0, 0, 0, 0, 12, 12, 12]

def direct : PackedRelabelIndex := tree00272

def bank : RelabelBank := .chunked Reps029.family direct

def cache : Array Bool := #[
  false, true, true, false, true, false, false, false, true, false, false, false,
  false, false, false, false, true, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, true, false, false, false,
  false, false, false, false, true, false, false, false, true, false, false, false,
  false, false, false, false, true, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, false, false, false, false,
  true, false, false, false, true, false, false, false, false, false, false, false,
  false, false, false, false, true, false, false, false, true, false, false, false,
  false, false, false, false, false, false, false, false, true, false, false, false,
  true, false, false, false, false, false, false, false
]

theorem cache_exact : commonCache initial = cache := by decide +kernel

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
