module

public import FiniteTopologySharpRise435GeometryBlock012Tree000
public import FiniteTopologySharpRise435GeometryReps003

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block012

def initial : Rows := [0, 0, 0, 0, 3, 15, 12]

def direct : PackedRelabelIndex := tree00016

def bank : RelabelBank := .chunked Reps003.family direct

def cache : Array Bool := #[
  false, true, true, false, true, false, false, false, true, false, false, false,
  false, false, false, false, true, true, true, true, false, false, false, false,
  false, false, false, false, false, false, false, false, true, true, true, true,
  true, true, true, true, true, true, true, true, true, true, true, true,
  false, true, true, false, false, true, true, false, false, true, true, false,
  false, true, true, false, true, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, true, true, true, true, true, true, true, true,
  false, false, false, false, false, false, false, false, false, true, true, false,
  false, true, true, false, false, false, false, false
]

theorem cache_exact : commonCache initial = cache := by decide +kernel

end Block012

end FiniteTopology.SortedLayerCatalogue.Shape435
