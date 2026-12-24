module

public import FiniteTopologySharpRise435GeometryBlock094Tree000
public import FiniteTopologySharpRise435GeometryReps044

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block094

def initial : Rows := [0, 0, 0, 0, 12, 14, 62]

def direct : PackedRelabelIndex := tree00000

def bank : RelabelBank := .chunked Reps044.family direct

def cache : Array Bool := #[
  false, true, true, false, true, false, false, false, true, false, false, false,
  false, false, false, false, true, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, true, false, true, false,
  true, false, true, false, true, false, true, false, true, false, true, false,
  false, false, false, false, true, false, true, false, true, false, true, false,
  false, false, false, false, true, false, true, false, true, false, true, false,
  true, false, true, false, true, false, true, false, true, false, true, false,
  true, false, true, false, true, false, true, false, true, false, true, false,
  true, false, true, false, true, false, true, false, true, false, true, false,
  true, false, true, false, true, false, true, false, true, false, true, false,
  true, false, true, false, true, false, true, false
]

theorem cache_exact : commonCache initial = cache := by decide +kernel

end Block094

end FiniteTopology.SortedLayerCatalogue.Shape435
