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

def state204 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 92, 93, 94, 95, 110, 111, 126, 127], [46, 14]⟩
theorem state204_checked : filteredBlockTailCheck 4 3 5 3 bank initial state204 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state205 : FilteredScanState := ⟨[47, 61, 62, 63, 77, 78, 79, 92, 93, 94, 95, 109, 110, 111, 125, 126, 127], [47, 14]⟩
theorem state205_checked : filteredBlockTailCheck 4 3 5 3 bank initial state205 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state206 : FilteredScanState := ⟨[60, 61, 62, 63, 77, 78, 79, 124, 125, 126, 127], [60, 14]⟩
theorem state206_checked : filteredBlockTailCheck 4 3 5 3 bank initial state206 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state207 : FilteredScanState := ⟨[61, 62, 63, 77, 78, 79, 93, 95, 109, 111, 124, 125, 126, 127], [61, 14]⟩
theorem state207_checked : filteredBlockTailCheck 4 3 5 3 bank initial state207 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state208 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 110, 111, 124, 125, 126, 127], [62, 14]⟩
theorem state208_checked : filteredBlockTailCheck 4 3 5 3 bank initial state208 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
