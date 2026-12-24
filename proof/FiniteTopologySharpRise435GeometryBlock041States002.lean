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

def state057 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [46, 7]⟩
theorem state057_checked : filteredBlockTailCheck 4 3 5 3 bank initial state057 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state058 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 94, 95, 109, 110, 111, 126, 127], [47, 7]⟩
theorem state058_checked : filteredBlockTailCheck 4 3 5 3 bank initial state058 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state059 : FilteredScanState := ⟨[77, 78, 79, 94, 95, 110, 111], [62, 7]⟩
theorem state059_checked : filteredBlockTailCheck 4 3 5 3 bank initial state059 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state060 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 109, 110, 111, 127], [63, 7]⟩
theorem state060_checked : filteredBlockTailCheck 4 3 5 3 bank initial state060 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state061 : FilteredScanState := ⟨[77, 79, 95, 109, 111, 127], [77, 7]⟩
theorem state061_checked : filteredBlockTailCheck 4 3 5 3 bank initial state061 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state062 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 7]⟩
theorem state062_checked : filteredBlockTailCheck 4 3 5 3 bank initial state062 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state063 : FilteredScanState := ⟨[79, 94, 95, 109, 110, 111, 126, 127], [79, 7]⟩
theorem state063_checked : filteredBlockTailCheck 4 3 5 3 bank initial state063 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state064 : FilteredScanState := ⟨[110, 111], [94, 7]⟩
theorem state064_checked : filteredBlockTailCheck 4 3 5 3 bank initial state064 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state065 : FilteredScanState := ⟨[95, 109, 110, 111, 127], [95, 7]⟩
theorem state065_checked : filteredBlockTailCheck 4 3 5 3 bank initial state065 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state066 : FilteredScanState := ⟨[109, 110, 111, 126, 127], [109, 7]⟩
theorem state066_checked : filteredBlockTailCheck 4 3 5 3 bank initial state066 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state067 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 7]⟩
theorem state067_checked : filteredBlockTailCheck 4 3 5 3 bank initial state067 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state068 : FilteredScanState := ⟨[111, 126, 127], [111, 7]⟩
theorem state068_checked : filteredBlockTailCheck 4 3 5 3 bank initial state068 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state069 : FilteredScanState := ⟨[126, 127], [126, 7]⟩
theorem state069_checked : filteredBlockTailCheck 4 3 5 3 bank initial state069 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state070 : FilteredScanState := ⟨[127], [127, 7]⟩
theorem state070_checked : filteredBlockTailCheck 4 3 5 3 bank initial state070 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state071 : FilteredScanState := ⟨[9, 11, 13, 15, 27, 31, 45, 47, 63, 77, 79, 95, 109, 111, 127], [9, 9]⟩
theorem state071_checked : filteredBlockTailCheck 4 3 5 3 bank initial state071 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state072 : FilteredScanState := ⟨[11, 13, 15, 27, 31, 45, 47, 63, 77, 79, 95, 109, 111, 127], [11, 9]⟩
theorem state072_checked : filteredBlockTailCheck 4 3 5 3 bank initial state072 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state073 : FilteredScanState := ⟨[13, 15, 27, 31, 45, 47, 63, 77, 79, 95, 109, 111, 127], [13, 9]⟩
theorem state073_checked : filteredBlockTailCheck 4 3 5 3 bank initial state073 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state074 : FilteredScanState := ⟨[15, 27, 31, 45, 47, 63, 77, 79, 95, 109, 111, 127], [15, 9]⟩
theorem state074_checked : filteredBlockTailCheck 4 3 5 3 bank initial state074 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state075 : FilteredScanState := ⟨[27, 31, 45, 47, 63, 77, 79, 95, 109, 111, 127], [27, 9]⟩
theorem state075_checked : filteredBlockTailCheck 4 3 5 3 bank initial state075 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state076 : FilteredScanState := ⟨[31, 45, 47, 63, 77, 79, 95, 109, 111, 127], [31, 9]⟩
theorem state076_checked : filteredBlockTailCheck 4 3 5 3 bank initial state076 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state077 : FilteredScanState := ⟨[45, 47, 63, 77, 79, 95, 109, 111, 127], [45, 9]⟩
theorem state077_checked : filteredBlockTailCheck 4 3 5 3 bank initial state077 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state078 : FilteredScanState := ⟨[47, 63, 77, 79, 95, 109, 111, 127], [47, 9]⟩
theorem state078_checked : filteredBlockTailCheck 4 3 5 3 bank initial state078 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state079 : FilteredScanState := ⟨[63, 77, 79, 95, 109, 111, 127], [63, 9]⟩
theorem state079_checked : filteredBlockTailCheck 4 3 5 3 bank initial state079 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state080 : FilteredScanState := ⟨[77, 79, 95, 109, 111, 127], [77, 9]⟩
theorem state080_checked : filteredBlockTailCheck 4 3 5 3 bank initial state080 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state081 : FilteredScanState := ⟨[79, 95, 109, 111, 127], [79, 9]⟩
theorem state081_checked : filteredBlockTailCheck 4 3 5 3 bank initial state081 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state082 : FilteredScanState := ⟨[95, 109, 111, 127], [95, 9]⟩
theorem state082_checked : filteredBlockTailCheck 4 3 5 3 bank initial state082 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state083 : FilteredScanState := ⟨[109, 111, 127], [109, 9]⟩
theorem state083_checked : filteredBlockTailCheck 4 3 5 3 bank initial state083 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state084 : FilteredScanState := ⟨[111, 127], [111, 9]⟩
theorem state084_checked : filteredBlockTailCheck 4 3 5 3 bank initial state084 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state085 : FilteredScanState := ⟨[127], [127, 9]⟩
theorem state085_checked : filteredBlockTailCheck 4 3 5 3 bank initial state085 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state086 : FilteredScanState := ⟨[10, 11, 14, 15, 27, 30, 31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [10, 10]⟩
theorem state086_checked : filteredBlockTailCheck 4 3 5 3 bank initial state086 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state087 : FilteredScanState := ⟨[11, 14, 15, 27, 30, 31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [11, 10]⟩
theorem state087_checked : filteredBlockTailCheck 4 3 5 3 bank initial state087 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state088 : FilteredScanState := ⟨[14, 15, 27, 30, 31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [14, 10]⟩
theorem state088_checked : filteredBlockTailCheck 4 3 5 3 bank initial state088 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state089 : FilteredScanState := ⟨[15, 27, 30, 31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [15, 10]⟩
theorem state089_checked : filteredBlockTailCheck 4 3 5 3 bank initial state089 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state090 : FilteredScanState := ⟨[27, 31, 46, 47, 63, 78, 79, 95, 110, 111, 127], [27, 10]⟩
theorem state090_checked : filteredBlockTailCheck 4 3 5 3 bank initial state090 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state091 : FilteredScanState := ⟨[30, 31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [30, 10]⟩
theorem state091_checked : filteredBlockTailCheck 4 3 5 3 bank initial state091 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block041

end FiniteTopology.SortedLayerCatalogue.Shape435
