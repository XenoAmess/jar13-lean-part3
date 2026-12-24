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

def state117 : FilteredScanState := ⟨[13, 14, 15, 29, 30, 31, 45, 46, 47, 61, 62, 63, 77, 78, 79, 93, 94, 95, 109, 110, 111, 125, 126, 127], [13, 11]⟩
theorem state117_checked : filteredBlockTailCheck 4 3 5 3 bank initial state117 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state118 : FilteredScanState := ⟨[14, 15, 29, 30, 31, 45, 46, 47, 61, 62, 63, 77, 78, 79, 93, 94, 95, 109, 110, 111, 125, 126, 127], [14, 11]⟩
theorem state118_checked : filteredBlockTailCheck 4 3 5 3 bank initial state118 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state119 : FilteredScanState := ⟨[15, 29, 30, 31, 45, 46, 47, 61, 62, 63, 77, 78, 79, 93, 94, 95, 109, 110, 111, 125, 126, 127], [15, 11]⟩
theorem state119_checked : filteredBlockTailCheck 4 3 5 3 bank initial state119 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state120 : FilteredScanState := ⟨[29, 31, 45, 46, 47, 61, 63, 77, 78, 79, 93, 95, 109, 110, 111, 125, 127], [29, 11]⟩
theorem state120_checked : filteredBlockTailCheck 4 3 5 3 bank initial state120 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
