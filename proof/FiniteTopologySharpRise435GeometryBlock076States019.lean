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

def state179 : FilteredScanState := ⟨[60, 61, 62, 63, 77, 78, 79, 124, 125, 126, 127], [60, 13]⟩
theorem state179_checked : filteredBlockTailCheck 4 3 5 3 bank initial state179 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state180 : FilteredScanState := ⟨[61, 62, 63, 77, 78, 79, 93, 95, 109, 111, 124, 125, 126, 127], [61, 13]⟩
theorem state180_checked : filteredBlockTailCheck 4 3 5 3 bank initial state180 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state181 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 110, 111, 124, 125, 126, 127], [62, 13]⟩
theorem state181_checked : filteredBlockTailCheck 4 3 5 3 bank initial state181 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state182 : FilteredScanState := ⟨[63, 77, 78, 79, 93, 94, 95, 109, 110, 111, 124, 125, 126, 127], [63, 13]⟩
theorem state182_checked : filteredBlockTailCheck 4 3 5 3 bank initial state182 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state183 : FilteredScanState := ⟨[77, 79, 93, 95, 109, 111, 125, 127], [77, 13]⟩
theorem state183_checked : filteredBlockTailCheck 4 3 5 3 bank initial state183 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state184 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 13]⟩
theorem state184_checked : filteredBlockTailCheck 4 3 5 3 bank initial state184 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state185 : FilteredScanState := ⟨[79, 93, 94, 95, 109, 110, 111, 125, 126, 127], [79, 13]⟩
theorem state185_checked : filteredBlockTailCheck 4 3 5 3 bank initial state185 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state186 : FilteredScanState := ⟨[92, 93, 94, 95, 124, 125, 126, 127], [92, 13]⟩
theorem state186_checked : filteredBlockTailCheck 4 3 5 3 bank initial state186 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
