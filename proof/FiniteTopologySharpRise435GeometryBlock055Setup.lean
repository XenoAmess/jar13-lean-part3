module

public import FiniteTopologySharpRise435GeometryBlock055Tree000
public import FiniteTopologySharpRise435GeometryReps024

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block055

def initial : Rows := [0, 0, 0, 0, 10, 30, 12]

def direct : PackedRelabelIndex := tree00016

def bank : RelabelBank := .chunked Reps024.family direct

def cache : Array Bool := #[
  false, true, true, false, true, false, false, false, true, false, false, false,
  false, false, false, false, true, false, true, false, false, false, false, false,
  true, false, true, false, false, false, false, false, true, false, true, false,
  true, false, true, false, true, false, true, false, true, false, true, false,
  true, false, true, false, true, false, true, false, true, false, true, false,
  true, false, true, false, true, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, false, false, false, false,
  false, false, false, false, true, false, true, false, true, false, true, false,
  false, false, false, false, true, false, true, false, true, false, true, false,
  false, false, false, false, false, false, false, false, true, false, true, false,
  true, false, true, false, false, false, false, false
]

theorem cache_exact : commonCache initial = cache := by decide +kernel

end Block055

end FiniteTopology.SortedLayerCatalogue.Shape435
