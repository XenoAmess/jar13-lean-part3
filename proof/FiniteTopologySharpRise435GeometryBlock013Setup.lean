module

public import FiniteTopologySharpRise435GeometryBlock013Tree000
public import FiniteTopologySharpRise435GeometryReps005

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block013

def initial : Rows := [0, 0, 0, 0, 3, 27, 12]

def direct : PackedRelabelIndex := tree00000

def bank : RelabelBank := .chunked Reps005.family direct

def cache : Array Bool := #[
  false, true, true, false, true, false, false, false, true, false, false, false,
  false, false, false, false, true, true, true, true, false, false, false, false,
  false, false, false, false, false, false, false, false, true, true, true, true,
  false, false, false, false, true, true, true, true, false, false, false, false,
  true, true, true, true, false, false, false, false, true, true, true, true,
  false, false, false, false, true, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, true, true, true, true,
  true, true, true, true, false, false, false, false, false, false, false, false,
  true, true, true, true, true, true, true, true
]

theorem cache_exact : commonCache initial = cache := by decide +kernel

end Block013

end FiniteTopology.SortedLayerCatalogue.Shape435
