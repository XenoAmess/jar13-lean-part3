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

def state071 : FilteredScanState := ⟨[63, 77, 79, 95, 111, 127], [63, 9]⟩
theorem state071_checked : filteredBlockTailCheck 4 3 5 3 bank initial state071 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state072 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 9]⟩
theorem state072_checked : filteredBlockTailCheck 4 3 5 3 bank initial state072 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state073 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 9]⟩
theorem state073_checked : filteredBlockTailCheck 4 3 5 3 bank initial state073 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state074 : FilteredScanState := ⟨[95, 111, 127], [95, 9]⟩
theorem state074_checked : filteredBlockTailCheck 4 3 5 3 bank initial state074 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state075 : FilteredScanState := ⟨[111, 127], [111, 9]⟩
theorem state075_checked : filteredBlockTailCheck 4 3 5 3 bank initial state075 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state076 : FilteredScanState := ⟨[127], [127, 9]⟩
theorem state076_checked : filteredBlockTailCheck 4 3 5 3 bank initial state076 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state077 : FilteredScanState := ⟨[10, 11, 14, 15, 31, 43, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [10, 10]⟩
theorem state077_checked : filteredBlockTailCheck 4 3 5 3 bank initial state077 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state078 : FilteredScanState := ⟨[11, 14, 15, 31, 43, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [11, 10]⟩
theorem state078_checked : filteredBlockTailCheck 4 3 5 3 bank initial state078 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state079 : FilteredScanState := ⟨[14, 15, 31, 43, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [14, 10]⟩
theorem state079_checked : filteredBlockTailCheck 4 3 5 3 bank initial state079 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state080 : FilteredScanState := ⟨[15, 31, 43, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [15, 10]⟩
theorem state080_checked : filteredBlockTailCheck 4 3 5 3 bank initial state080 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state081 : FilteredScanState := ⟨[31, 43, 46, 47, 63, 78, 79, 95, 110, 111, 127], [31, 10]⟩
theorem state081_checked : filteredBlockTailCheck 4 3 5 3 bank initial state081 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state082 : FilteredScanState := ⟨[43, 47, 63, 78, 79, 94, 95, 111, 127], [43, 10]⟩
theorem state082_checked : filteredBlockTailCheck 4 3 5 3 bank initial state082 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state083 : FilteredScanState := ⟨[46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [46, 10]⟩
theorem state083_checked : filteredBlockTailCheck 4 3 5 3 bank initial state083 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state084 : FilteredScanState := ⟨[47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [47, 10]⟩
theorem state084_checked : filteredBlockTailCheck 4 3 5 3 bank initial state084 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state085 : FilteredScanState := ⟨[62, 63, 78, 79, 110, 111, 126, 127], [62, 10]⟩
theorem state085_checked : filteredBlockTailCheck 4 3 5 3 bank initial state085 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state086 : FilteredScanState := ⟨[63, 78, 79, 95, 110, 111, 126, 127], [63, 10]⟩
theorem state086_checked : filteredBlockTailCheck 4 3 5 3 bank initial state086 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state087 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 10]⟩
theorem state087_checked : filteredBlockTailCheck 4 3 5 3 bank initial state087 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state088 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 10]⟩
theorem state088_checked : filteredBlockTailCheck 4 3 5 3 bank initial state088 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state089 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 10]⟩
theorem state089_checked : filteredBlockTailCheck 4 3 5 3 bank initial state089 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state090 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 10]⟩
theorem state090_checked : filteredBlockTailCheck 4 3 5 3 bank initial state090 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state091 : FilteredScanState := ⟨[], [110, 10]⟩
theorem state091_checked : filteredBlockTailCheck 4 3 5 3 bank initial state091 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state092 : FilteredScanState := ⟨[111, 127], [111, 10]⟩
theorem state092_checked : filteredBlockTailCheck 4 3 5 3 bank initial state092 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state093 : FilteredScanState := ⟨[126, 127], [126, 10]⟩
theorem state093_checked : filteredBlockTailCheck 4 3 5 3 bank initial state093 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state094 : FilteredScanState := ⟨[127], [127, 10]⟩
theorem state094_checked : filteredBlockTailCheck 4 3 5 3 bank initial state094 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state095 : FilteredScanState := ⟨[11, 13, 14, 15, 31, 43, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [11, 11]⟩
theorem state095_checked : filteredBlockTailCheck 4 3 5 3 bank initial state095 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state096 : FilteredScanState := ⟨[13, 14, 15, 31, 43, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [13, 11]⟩
theorem state096_checked : filteredBlockTailCheck 4 3 5 3 bank initial state096 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state097 : FilteredScanState := ⟨[14, 15, 31, 43, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [14, 11]⟩
theorem state097_checked : filteredBlockTailCheck 4 3 5 3 bank initial state097 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state098 : FilteredScanState := ⟨[15, 31, 43, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [15, 11]⟩
theorem state098_checked : filteredBlockTailCheck 4 3 5 3 bank initial state098 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state099 : FilteredScanState := ⟨[31, 43, 46, 47, 63, 77, 78, 79, 95, 110, 111, 127], [31, 11]⟩
theorem state099_checked : filteredBlockTailCheck 4 3 5 3 bank initial state099 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state100 : FilteredScanState := ⟨[43, 47, 63, 77, 78, 79, 94, 95, 111, 127], [43, 11]⟩
theorem state100_checked : filteredBlockTailCheck 4 3 5 3 bank initial state100 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block130

end FiniteTopology.SortedLayerCatalogue.Shape435
