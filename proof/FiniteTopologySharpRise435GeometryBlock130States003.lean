module

public import FiniteTopologySharpRise435GeometryBlock130Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block130

private def lowerCached : Rows := [0, 48, 80, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state101 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [46, 11]⟩
theorem state101_checked : filteredBlockTailCheck 4 3 5 3 bank initial state101 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state102 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [47, 11]⟩
theorem state102_checked : filteredBlockTailCheck 4 3 5 3 bank initial state102 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state103 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 110, 111, 126, 127], [62, 11]⟩
theorem state103_checked : filteredBlockTailCheck 4 3 5 3 bank initial state103 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state104 : FilteredScanState := ⟨[63, 77, 78, 79, 95, 110, 111, 126, 127], [63, 11]⟩
theorem state104_checked : filteredBlockTailCheck 4 3 5 3 bank initial state104 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state105 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 11]⟩
theorem state105_checked : filteredBlockTailCheck 4 3 5 3 bank initial state105 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state106 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 11]⟩
theorem state106_checked : filteredBlockTailCheck 4 3 5 3 bank initial state106 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state107 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 11]⟩
theorem state107_checked : filteredBlockTailCheck 4 3 5 3 bank initial state107 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state108 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 11]⟩
theorem state108_checked : filteredBlockTailCheck 4 3 5 3 bank initial state108 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state109 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 11]⟩
theorem state109_checked : filteredBlockTailCheck 4 3 5 3 bank initial state109 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state110 : FilteredScanState := ⟨[], [110, 11]⟩
theorem state110_checked : filteredBlockTailCheck 4 3 5 3 bank initial state110 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state111 : FilteredScanState := ⟨[111, 127], [111, 11]⟩
theorem state111_checked : filteredBlockTailCheck 4 3 5 3 bank initial state111 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state112 : FilteredScanState := ⟨[126, 127], [126, 11]⟩
theorem state112_checked : filteredBlockTailCheck 4 3 5 3 bank initial state112 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state113 : FilteredScanState := ⟨[127], [127, 11]⟩
theorem state113_checked : filteredBlockTailCheck 4 3 5 3 bank initial state113 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state114 : FilteredScanState := ⟨[12, 13, 14, 15, 31, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [12, 12]⟩
theorem state114_checked : filteredBlockTailCheck 4 3 5 3 bank initial state114 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state115 : FilteredScanState := ⟨[13, 14, 15, 31, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [13, 12]⟩
theorem state115_checked : filteredBlockTailCheck 4 3 5 3 bank initial state115 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state116 : FilteredScanState := ⟨[14, 15, 31, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [14, 12]⟩
theorem state116_checked : filteredBlockTailCheck 4 3 5 3 bank initial state116 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state117 : FilteredScanState := ⟨[15, 31, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [15, 12]⟩
theorem state117_checked : filteredBlockTailCheck 4 3 5 3 bank initial state117 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state118 : FilteredScanState := ⟨[31, 46, 47, 63, 77, 78, 79, 95, 110, 111, 127], [31, 12]⟩
theorem state118_checked : filteredBlockTailCheck 4 3 5 3 bank initial state118 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state119 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [46, 12]⟩
theorem state119_checked : filteredBlockTailCheck 4 3 5 3 bank initial state119 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state120 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [47, 12]⟩
theorem state120_checked : filteredBlockTailCheck 4 3 5 3 bank initial state120 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state121 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 110, 111, 126, 127], [62, 12]⟩
theorem state121_checked : filteredBlockTailCheck 4 3 5 3 bank initial state121 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state122 : FilteredScanState := ⟨[63, 77, 78, 79, 95, 110, 111, 126, 127], [63, 12]⟩
theorem state122_checked : filteredBlockTailCheck 4 3 5 3 bank initial state122 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state123 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 12]⟩
theorem state123_checked : filteredBlockTailCheck 4 3 5 3 bank initial state123 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state124 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 12]⟩
theorem state124_checked : filteredBlockTailCheck 4 3 5 3 bank initial state124 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state125 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 12]⟩
theorem state125_checked : filteredBlockTailCheck 4 3 5 3 bank initial state125 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state126 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 12]⟩
theorem state126_checked : filteredBlockTailCheck 4 3 5 3 bank initial state126 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state127 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 12]⟩
theorem state127_checked : filteredBlockTailCheck 4 3 5 3 bank initial state127 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state128 : FilteredScanState := ⟨[], [110, 12]⟩
theorem state128_checked : filteredBlockTailCheck 4 3 5 3 bank initial state128 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state129 : FilteredScanState := ⟨[111, 127], [111, 12]⟩
theorem state129_checked : filteredBlockTailCheck 4 3 5 3 bank initial state129 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state130 : FilteredScanState := ⟨[126, 127], [126, 12]⟩
theorem state130_checked : filteredBlockTailCheck 4 3 5 3 bank initial state130 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state131 : FilteredScanState := ⟨[127], [127, 12]⟩
theorem state131_checked : filteredBlockTailCheck 4 3 5 3 bank initial state131 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state132 : FilteredScanState := ⟨[13, 14, 15, 31, 43, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [13, 13]⟩
theorem state132_checked : filteredBlockTailCheck 4 3 5 3 bank initial state132 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block130

end FiniteTopology.SortedLayerCatalogue.Shape435
