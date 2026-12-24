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

def state084 : FilteredScanState := ⟨[29, 31, 45, 47, 61, 63, 77, 79, 93, 95, 109, 111, 125, 127], [29, 9]⟩
theorem state084_checked : filteredBlockTailCheck 4 3 5 3 bank initial state084 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state085 : FilteredScanState := ⟨[31, 45, 47, 61, 63, 77, 79, 93, 95, 109, 111, 125, 127], [31, 9]⟩
theorem state085_checked : filteredBlockTailCheck 4 3 5 3 bank initial state085 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state086 : FilteredScanState := ⟨[45, 47, 61, 63, 77, 79, 93, 95, 109, 111, 125, 127], [45, 9]⟩
theorem state086_checked : filteredBlockTailCheck 4 3 5 3 bank initial state086 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state087 : FilteredScanState := ⟨[47, 61, 63, 77, 79, 93, 95, 109, 111, 125, 127], [47, 9]⟩
theorem state087_checked : filteredBlockTailCheck 4 3 5 3 bank initial state087 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state088 : FilteredScanState := ⟨[61, 63, 77, 79, 93, 95, 109, 111, 125, 127], [61, 9]⟩
theorem state088_checked : filteredBlockTailCheck 4 3 5 3 bank initial state088 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state089 : FilteredScanState := ⟨[63, 77, 79, 93, 95, 109, 111, 125, 127], [63, 9]⟩
theorem state089_checked : filteredBlockTailCheck 4 3 5 3 bank initial state089 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state090 : FilteredScanState := ⟨[77, 79, 93, 95, 109, 111, 125, 127], [77, 9]⟩
theorem state090_checked : filteredBlockTailCheck 4 3 5 3 bank initial state090 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state091 : FilteredScanState := ⟨[79, 93, 95, 109, 111, 125, 127], [79, 9]⟩
theorem state091_checked : filteredBlockTailCheck 4 3 5 3 bank initial state091 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state092 : FilteredScanState := ⟨[93, 95, 109, 111, 125, 127], [93, 9]⟩
theorem state092_checked : filteredBlockTailCheck 4 3 5 3 bank initial state092 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state093 : FilteredScanState := ⟨[95, 109, 111, 125, 127], [95, 9]⟩
theorem state093_checked : filteredBlockTailCheck 4 3 5 3 bank initial state093 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state094 : FilteredScanState := ⟨[109, 111, 125, 127], [109, 9]⟩
theorem state094_checked : filteredBlockTailCheck 4 3 5 3 bank initial state094 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state095 : FilteredScanState := ⟨[111, 125, 127], [111, 9]⟩
theorem state095_checked : filteredBlockTailCheck 4 3 5 3 bank initial state095 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state096 : FilteredScanState := ⟨[125, 127], [125, 9]⟩
theorem state096_checked : filteredBlockTailCheck 4 3 5 3 bank initial state096 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state097 : FilteredScanState := ⟨[127], [127, 9]⟩
theorem state097_checked : filteredBlockTailCheck 4 3 5 3 bank initial state097 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state098 : FilteredScanState := ⟨[10, 11, 14, 15, 30, 31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [10, 10]⟩
theorem state098_checked : filteredBlockTailCheck 4 3 5 3 bank initial state098 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state099 : FilteredScanState := ⟨[11, 14, 15, 30, 31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [11, 10]⟩
theorem state099_checked : filteredBlockTailCheck 4 3 5 3 bank initial state099 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state100 : FilteredScanState := ⟨[14, 15, 30, 31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [14, 10]⟩
theorem state100_checked : filteredBlockTailCheck 4 3 5 3 bank initial state100 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state101 : FilteredScanState := ⟨[15, 30, 31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [15, 10]⟩
theorem state101_checked : filteredBlockTailCheck 4 3 5 3 bank initial state101 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
