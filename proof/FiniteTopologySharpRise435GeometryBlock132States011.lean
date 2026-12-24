module

public import FiniteTopologySharpRise435GeometryBlock132Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block132

private def lowerCached : Rows := [0, 16, 112, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state320 : FilteredScanState := ⟨[127], [127, 127]⟩
theorem state320_checked : filteredBlockTailCheck 4 3 5 3 bank initial state320 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block132

end FiniteTopology.SortedLayerCatalogue.Shape435
