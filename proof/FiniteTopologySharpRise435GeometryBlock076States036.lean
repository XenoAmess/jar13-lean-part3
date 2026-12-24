module

public import FiniteTopologySharpRise435GeometryBlock076Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block076

private def lowerCached : Rows := [0, 0, 112, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state337 : FilteredScanState := ⟨[47, 61, 62, 63, 77, 78, 79, 92, 93, 94, 95, 109, 110, 111, 125, 126, 127], [47, 47]⟩
theorem state337_checked : filteredBlockTailCheck 4 3 5 3 bank initial state337 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state338 : FilteredScanState := ⟨[61, 62, 63, 77, 78, 79, 93, 95, 109, 111, 125, 126, 127], [61, 47]⟩
theorem state338_checked : filteredBlockTailCheck 4 3 5 3 bank initial state338 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state339 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 110, 111, 125, 126, 127], [62, 47]⟩
theorem state339_checked : filteredBlockTailCheck 4 3 5 3 bank initial state339 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
