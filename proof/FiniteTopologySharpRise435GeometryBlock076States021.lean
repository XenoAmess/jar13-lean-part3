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

def state200 : FilteredScanState := ⟨[29, 31, 45, 46, 47, 61, 63, 77, 78, 79, 93, 95, 108, 109, 110, 111, 125, 127], [29, 14]⟩
theorem state200_checked : filteredBlockTailCheck 4 3 5 3 bank initial state200 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state201 : FilteredScanState := ⟨[30, 31, 45, 46, 47, 62, 63, 77, 78, 79, 94, 95, 108, 109, 110, 111, 126, 127], [30, 14]⟩
theorem state201_checked : filteredBlockTailCheck 4 3 5 3 bank initial state201 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state202 : FilteredScanState := ⟨[31, 45, 46, 47, 61, 62, 63, 77, 78, 79, 93, 94, 95, 108, 109, 110, 111, 125, 126, 127], [31, 14]⟩
theorem state202_checked : filteredBlockTailCheck 4 3 5 3 bank initial state202 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state203 : FilteredScanState := ⟨[45, 47, 61, 63, 77, 78, 79, 92, 93, 94, 95, 109, 111, 125, 127], [45, 14]⟩
theorem state203_checked : filteredBlockTailCheck 4 3 5 3 bank initial state203 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
