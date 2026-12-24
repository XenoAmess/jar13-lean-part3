module

public import FiniteTopologySharpRise435GeometryBlock041Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block041

private def lowerCached : Rows := [0, 16, 96, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state092 : FilteredScanState := ⟨[31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [31, 10]⟩
theorem state092_checked : filteredBlockTailCheck 4 3 5 3 bank initial state092 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state093 : FilteredScanState := ⟨[46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [46, 10]⟩
theorem state093_checked : filteredBlockTailCheck 4 3 5 3 bank initial state093 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state094 : FilteredScanState := ⟨[47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [47, 10]⟩
theorem state094_checked : filteredBlockTailCheck 4 3 5 3 bank initial state094 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state095 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111], [62, 10]⟩
theorem state095_checked : filteredBlockTailCheck 4 3 5 3 bank initial state095 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state096 : FilteredScanState := ⟨[63, 78, 79, 94, 95, 110, 111, 127], [63, 10]⟩
theorem state096_checked : filteredBlockTailCheck 4 3 5 3 bank initial state096 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state097 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 10]⟩
theorem state097_checked : filteredBlockTailCheck 4 3 5 3 bank initial state097 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state098 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 10]⟩
theorem state098_checked : filteredBlockTailCheck 4 3 5 3 bank initial state098 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state099 : FilteredScanState := ⟨[110, 111], [94, 10]⟩
theorem state099_checked : filteredBlockTailCheck 4 3 5 3 bank initial state099 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state100 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 10]⟩
theorem state100_checked : filteredBlockTailCheck 4 3 5 3 bank initial state100 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state101 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 10]⟩
theorem state101_checked : filteredBlockTailCheck 4 3 5 3 bank initial state101 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state102 : FilteredScanState := ⟨[111, 126, 127], [111, 10]⟩
theorem state102_checked : filteredBlockTailCheck 4 3 5 3 bank initial state102 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state103 : FilteredScanState := ⟨[126, 127], [126, 10]⟩
theorem state103_checked : filteredBlockTailCheck 4 3 5 3 bank initial state103 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state104 : FilteredScanState := ⟨[127], [127, 10]⟩
theorem state104_checked : filteredBlockTailCheck 4 3 5 3 bank initial state104 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state105 : FilteredScanState := ⟨[11, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63, 77, 78, 79, 94, 95, 109, 110, 111, 126, 127], [11, 11]⟩
theorem state105_checked : filteredBlockTailCheck 4 3 5 3 bank initial state105 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state106 : FilteredScanState := ⟨[13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63, 77, 78, 79, 94, 95, 109, 110, 111, 126, 127], [13, 11]⟩
theorem state106_checked : filteredBlockTailCheck 4 3 5 3 bank initial state106 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state107 : FilteredScanState := ⟨[14, 15, 27, 30, 31, 45, 46, 47, 62, 63, 77, 78, 79, 94, 95, 109, 110, 111, 126, 127], [14, 11]⟩
theorem state107_checked : filteredBlockTailCheck 4 3 5 3 bank initial state107 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state108 : FilteredScanState := ⟨[15, 27, 30, 31, 45, 46, 47, 62, 63, 77, 78, 79, 94, 95, 109, 110, 111, 126, 127], [15, 11]⟩
theorem state108_checked : filteredBlockTailCheck 4 3 5 3 bank initial state108 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state109 : FilteredScanState := ⟨[27, 31, 45, 46, 47, 63, 77, 78, 79, 95, 109, 110, 111, 127], [27, 11]⟩
theorem state109_checked : filteredBlockTailCheck 4 3 5 3 bank initial state109 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state110 : FilteredScanState := ⟨[30, 31, 45, 46, 47, 62, 63, 77, 78, 79, 94, 95, 109, 110, 111, 126, 127], [30, 11]⟩
theorem state110_checked : filteredBlockTailCheck 4 3 5 3 bank initial state110 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block041

end FiniteTopology.SortedLayerCatalogue.Shape435
