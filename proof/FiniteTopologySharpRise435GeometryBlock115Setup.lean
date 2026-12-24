module

public import FiniteTopologySharpRise435GeometryBlock115Tree000
public import FiniteTopologySharpRise435GeometryReps014

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block115

def initial : Rows := [0, 0, 0, 0, 13, 9, 14]

def direct : PackedRelabelIndex := tree00016

def bank : RelabelBank := .chunked Reps014.family direct

def cache : Array Bool := #[
  false, true, true, false, true, false, false, false, true, false, false, false,
  false, false, false, false, true, true, false, false, true, true, false, false,
  true, true, false, false, true, true, false, false, true, true, false, false,
  false, false, false, false, true, true, false, false, false, false, false, false,
  false, true, false, false, false, true, false, false, true, false, false, false,
  true, false, false, false, true, false, true, false, true, false, true, false,
  true, false, true, false, true, false, true, false, false, false, false, false,
  true, true, true, true, true, true, true, true, false, false, false, false,
  false, false, false, false, false, false, false, false, true, true, true, true,
  true, true, true, true, false, false, false, false, false, true, false, true,
  true, false, true, false, false, false, false, false
]

theorem cache_exact : commonCache initial = cache := by decide +kernel

end Block115

end FiniteTopology.SortedLayerCatalogue.Shape435
