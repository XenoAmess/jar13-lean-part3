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

def state102 : FilteredScanState := ⟨[30, 31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [30, 10]⟩
theorem state102_checked : filteredBlockTailCheck 4 3 5 3 bank initial state102 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state103 : FilteredScanState := ⟨[31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [31, 10]⟩
theorem state103_checked : filteredBlockTailCheck 4 3 5 3 bank initial state103 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state104 : FilteredScanState := ⟨[46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [46, 10]⟩
theorem state104_checked : filteredBlockTailCheck 4 3 5 3 bank initial state104 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state105 : FilteredScanState := ⟨[47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [47, 10]⟩
theorem state105_checked : filteredBlockTailCheck 4 3 5 3 bank initial state105 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state106 : FilteredScanState := ⟨[62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [62, 10]⟩
theorem state106_checked : filteredBlockTailCheck 4 3 5 3 bank initial state106 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state107 : FilteredScanState := ⟨[63, 78, 79, 94, 95, 110, 111, 126, 127], [63, 10]⟩
theorem state107_checked : filteredBlockTailCheck 4 3 5 3 bank initial state107 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state108 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 10]⟩
theorem state108_checked : filteredBlockTailCheck 4 3 5 3 bank initial state108 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state109 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 10]⟩
theorem state109_checked : filteredBlockTailCheck 4 3 5 3 bank initial state109 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state110 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 10]⟩
theorem state110_checked : filteredBlockTailCheck 4 3 5 3 bank initial state110 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state111 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 10]⟩
theorem state111_checked : filteredBlockTailCheck 4 3 5 3 bank initial state111 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state112 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 10]⟩
theorem state112_checked : filteredBlockTailCheck 4 3 5 3 bank initial state112 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state113 : FilteredScanState := ⟨[111, 126, 127], [111, 10]⟩
theorem state113_checked : filteredBlockTailCheck 4 3 5 3 bank initial state113 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state114 : FilteredScanState := ⟨[126, 127], [126, 10]⟩
theorem state114_checked : filteredBlockTailCheck 4 3 5 3 bank initial state114 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state115 : FilteredScanState := ⟨[127], [127, 10]⟩
theorem state115_checked : filteredBlockTailCheck 4 3 5 3 bank initial state115 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state116 : FilteredScanState := ⟨[11, 13, 14, 15, 29, 30, 31, 45, 46, 47, 61, 62, 63, 77, 78, 79, 93, 94, 95, 109, 110, 111, 125, 126, 127], [11, 11]⟩
theorem state116_checked : filteredBlockTailCheck 4 3 5 3 bank initial state116 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
