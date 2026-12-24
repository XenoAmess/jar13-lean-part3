module

public import FiniteTopologySharpRise435GeometryBlock088Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block088

private def lowerCached : Rows := [0, 32, 112, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state105 : FilteredScanState := ⟨[47, 63, 77, 78, 79, 93, 94, 95, 111, 127], [47, 11]⟩
theorem state105_checked : filteredBlockTailCheck 4 3 5 3 bank initial state105 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state106 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 126, 127], [62, 11]⟩
theorem state106_checked : filteredBlockTailCheck 4 3 5 3 bank initial state106 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state107 : FilteredScanState := ⟨[63, 77, 78, 79, 93, 94, 95, 111, 126, 127], [63, 11]⟩
theorem state107_checked : filteredBlockTailCheck 4 3 5 3 bank initial state107 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state108 : FilteredScanState := ⟨[77, 79, 93, 95, 111, 127], [77, 11]⟩
theorem state108_checked : filteredBlockTailCheck 4 3 5 3 bank initial state108 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state109 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 11]⟩
theorem state109_checked : filteredBlockTailCheck 4 3 5 3 bank initial state109 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state110 : FilteredScanState := ⟨[79, 93, 94, 95, 110, 111, 126, 127], [79, 11]⟩
theorem state110_checked : filteredBlockTailCheck 4 3 5 3 bank initial state110 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state111 : FilteredScanState := ⟨[93, 94, 95, 111, 126, 127], [93, 11]⟩
theorem state111_checked : filteredBlockTailCheck 4 3 5 3 bank initial state111 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state112 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 11]⟩
theorem state112_checked : filteredBlockTailCheck 4 3 5 3 bank initial state112 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state113 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 11]⟩
theorem state113_checked : filteredBlockTailCheck 4 3 5 3 bank initial state113 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state114 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 11]⟩
theorem state114_checked : filteredBlockTailCheck 4 3 5 3 bank initial state114 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state115 : FilteredScanState := ⟨[111, 126, 127], [111, 11]⟩
theorem state115_checked : filteredBlockTailCheck 4 3 5 3 bank initial state115 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state116 : FilteredScanState := ⟨[126, 127], [126, 11]⟩
theorem state116_checked : filteredBlockTailCheck 4 3 5 3 bank initial state116 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state117 : FilteredScanState := ⟨[127], [127, 11]⟩
theorem state117_checked : filteredBlockTailCheck 4 3 5 3 bank initial state117 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state118 : FilteredScanState := ⟨[12, 13, 14, 15, 29, 30, 31, 47, 62, 63, 77, 78, 79, 92, 93, 94, 95, 110, 111, 126, 127], [12, 12]⟩
theorem state118_checked : filteredBlockTailCheck 4 3 5 3 bank initial state118 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state119 : FilteredScanState := ⟨[13, 14, 15, 29, 30, 31, 47, 62, 63, 77, 78, 79, 92, 93, 94, 95, 110, 111, 126, 127], [13, 12]⟩
theorem state119_checked : filteredBlockTailCheck 4 3 5 3 bank initial state119 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state120 : FilteredScanState := ⟨[14, 15, 29, 30, 31, 47, 62, 63, 77, 78, 79, 92, 93, 94, 95, 110, 111, 126, 127], [14, 12]⟩
theorem state120_checked : filteredBlockTailCheck 4 3 5 3 bank initial state120 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state121 : FilteredScanState := ⟨[15, 29, 30, 31, 47, 62, 63, 77, 78, 79, 92, 93, 94, 95, 110, 111, 126, 127], [15, 12]⟩
theorem state121_checked : filteredBlockTailCheck 4 3 5 3 bank initial state121 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state122 : FilteredScanState := ⟨[29, 31, 47, 63, 77, 78, 79, 93, 95, 110, 111, 127], [29, 12]⟩
theorem state122_checked : filteredBlockTailCheck 4 3 5 3 bank initial state122 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state123 : FilteredScanState := ⟨[30, 31, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [30, 12]⟩
theorem state123_checked : filteredBlockTailCheck 4 3 5 3 bank initial state123 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state124 : FilteredScanState := ⟨[31, 47, 62, 63, 77, 78, 79, 93, 94, 95, 110, 111, 126, 127], [31, 12]⟩
theorem state124_checked : filteredBlockTailCheck 4 3 5 3 bank initial state124 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state125 : FilteredScanState := ⟨[47, 63, 77, 78, 79, 92, 93, 94, 95, 111, 127], [47, 12]⟩
theorem state125_checked : filteredBlockTailCheck 4 3 5 3 bank initial state125 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state126 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 126, 127], [62, 12]⟩
theorem state126_checked : filteredBlockTailCheck 4 3 5 3 bank initial state126 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block088

end FiniteTopology.SortedLayerCatalogue.Shape435
