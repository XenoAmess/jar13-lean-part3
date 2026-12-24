module

public import FiniteTopologySharpRise435GeometryBlock156Tree000
public import FiniteTopologySharpRise435GeometryReps067

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block156

def initial : Rows := [0, 0, 0, 0, 14, 31, 31]

def direct : PackedRelabelIndex := tree00000

def bank : RelabelBank := .chunked Reps067.family direct

def cache : Array Bool := #[
  false, true, true, false, true, false, false, false, true, false, false, false,
  false, false, false, false, true, false, true, false, true, false, true, false,
  true, false, true, false, true, false, true, false, true, true, true, true,
  true, true, true, true, true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true, true, true, true, true,
  true, true, true, true, true, true, true, true, true, true, true, true,
  false, true, true, false, true, false, false, false, true, false, false, false,
  false, false, false, false, true, false, true, false, true, false, true, false,
  true, false, true, false, true, false, true, false
]

theorem cache_exact : commonCache initial = cache := by decide +kernel

end Block156

end FiniteTopology.SortedLayerCatalogue.Shape435
