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

def state142 : FilteredScanState := ⟨[13, 14, 15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63, 77, 78, 79, 92, 93, 94, 95, 108, 109, 110, 111, 124, 125, 126, 127], [13, 12]⟩
theorem state142_checked : filteredBlockTailCheck 4 3 5 3 bank initial state142 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state143 : FilteredScanState := ⟨[14, 15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63, 77, 78, 79, 92, 93, 94, 95, 108, 109, 110, 111, 124, 125, 126, 127], [14, 12]⟩
theorem state143_checked : filteredBlockTailCheck 4 3 5 3 bank initial state143 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state144 : FilteredScanState := ⟨[15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63, 77, 78, 79, 92, 93, 94, 95, 108, 109, 110, 111, 124, 125, 126, 127], [15, 12]⟩
theorem state144_checked : filteredBlockTailCheck 4 3 5 3 bank initial state144 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state145 : FilteredScanState := ⟨[29, 31, 45, 46, 47, 61, 63, 77, 78, 79, 93, 95, 108, 109, 110, 111, 125, 127], [29, 12]⟩
theorem state145_checked : filteredBlockTailCheck 4 3 5 3 bank initial state145 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
