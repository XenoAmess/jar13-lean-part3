module

public import FiniteTopologySharpRise435GeometryBlock042Tree001
public import FiniteTopologySharpRise435GeometryReps022

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block042

def initial : Rows := [0, 0, 0, 0, 10, 12, 14]

def direct : PackedRelabelIndex := tree00272

def bank : RelabelBank := .chunked Reps022.family direct

def cache : Array Bool := #[
  false, true, true, false, true, false, false, false, true, false, false, false,
  false, false, false, false, true, false, true, false, false, false, false, false,
  true, false, true, false, false, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, true, false, false, false,
  false, false, false, false, false, false, false, false, true, false, true, false,
  true, false, true, false, true, false, true, false, true, false, true, false,
  true, false, true, false, true, false, true, false, false, false, true, false,
  false, false, true, false, true, false, false, false, true, false, false, false,
  false, false, false, false, true, false, true, false, true, false, true, false,
  false, false, false, false, false, false, false, false, false, false, true, false,
  true, false, false, false, false, false, false, false
]

theorem cache_exact : commonCache initial = cache := by decide +kernel

end Block042

end FiniteTopology.SortedLayerCatalogue.Shape435
