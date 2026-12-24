module

public import FiniteTopologySharpRise435GeometryBlock133Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block133

private def lowerCached : Rows := [0, 80, 112, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state044 : FilteredScanState := ⟨[13, 14, 15, 31, 45, 46, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [13, 7]⟩
theorem state044_checked : filteredBlockTailCheck 4 3 5 3 bank initial state044 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state045 : FilteredScanState := ⟨[14, 15, 31, 45, 46, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [14, 7]⟩
theorem state045_checked : filteredBlockTailCheck 4 3 5 3 bank initial state045 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state046 : FilteredScanState := ⟨[15, 31, 45, 46, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [15, 7]⟩
theorem state046_checked : filteredBlockTailCheck 4 3 5 3 bank initial state046 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state047 : FilteredScanState := ⟨[31, 45, 46, 47, 63, 79, 95, 110, 111, 127], [31, 7]⟩
theorem state047_checked : filteredBlockTailCheck 4 3 5 3 bank initial state047 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state048 : FilteredScanState := ⟨[45, 47, 63, 79, 94, 95, 111, 127], [45, 7]⟩
theorem state048_checked : filteredBlockTailCheck 4 3 5 3 bank initial state048 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state049 : FilteredScanState := ⟨[46, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [46, 7]⟩
theorem state049_checked : filteredBlockTailCheck 4 3 5 3 bank initial state049 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state050 : FilteredScanState := ⟨[47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [47, 7]⟩
theorem state050_checked : filteredBlockTailCheck 4 3 5 3 bank initial state050 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state051 : FilteredScanState := ⟨[62, 63, 79, 110, 111, 126, 127], [62, 7]⟩
theorem state051_checked : filteredBlockTailCheck 4 3 5 3 bank initial state051 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state052 : FilteredScanState := ⟨[63, 79, 95, 110, 111, 126, 127], [63, 7]⟩
theorem state052_checked : filteredBlockTailCheck 4 3 5 3 bank initial state052 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state053 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 7]⟩
theorem state053_checked : filteredBlockTailCheck 4 3 5 3 bank initial state053 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state054 : FilteredScanState := ⟨[94, 95, 126, 127], [94, 7]⟩
theorem state054_checked : filteredBlockTailCheck 4 3 5 3 bank initial state054 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state055 : FilteredScanState := ⟨[95, 111, 126, 127], [95, 7]⟩
theorem state055_checked : filteredBlockTailCheck 4 3 5 3 bank initial state055 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state056 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 7]⟩
theorem state056_checked : filteredBlockTailCheck 4 3 5 3 bank initial state056 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state057 : FilteredScanState := ⟨[111, 126, 127], [111, 7]⟩
theorem state057_checked : filteredBlockTailCheck 4 3 5 3 bank initial state057 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state058 : FilteredScanState := ⟨[126, 127], [126, 7]⟩
theorem state058_checked : filteredBlockTailCheck 4 3 5 3 bank initial state058 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state059 : FilteredScanState := ⟨[127], [127, 7]⟩
theorem state059_checked : filteredBlockTailCheck 4 3 5 3 bank initial state059 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state060 : FilteredScanState := ⟨[9, 11, 13, 15, 31, 45, 47, 63, 79, 95, 111, 127], [9, 9]⟩
theorem state060_checked : filteredBlockTailCheck 4 3 5 3 bank initial state060 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state061 : FilteredScanState := ⟨[11, 13, 15, 31, 45, 47, 63, 79, 95, 111, 127], [11, 9]⟩
theorem state061_checked : filteredBlockTailCheck 4 3 5 3 bank initial state061 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state062 : FilteredScanState := ⟨[13, 15, 31, 45, 47, 63, 79, 95, 111, 127], [13, 9]⟩
theorem state062_checked : filteredBlockTailCheck 4 3 5 3 bank initial state062 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state063 : FilteredScanState := ⟨[15, 31, 45, 47, 63, 79, 95, 111, 127], [15, 9]⟩
theorem state063_checked : filteredBlockTailCheck 4 3 5 3 bank initial state063 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state064 : FilteredScanState := ⟨[31, 45, 47, 63, 79, 95, 111, 127], [31, 9]⟩
theorem state064_checked : filteredBlockTailCheck 4 3 5 3 bank initial state064 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state065 : FilteredScanState := ⟨[45, 47, 63, 79, 95, 111, 127], [45, 9]⟩
theorem state065_checked : filteredBlockTailCheck 4 3 5 3 bank initial state065 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state066 : FilteredScanState := ⟨[47, 63, 79, 95, 111, 127], [47, 9]⟩
theorem state066_checked : filteredBlockTailCheck 4 3 5 3 bank initial state066 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state067 : FilteredScanState := ⟨[63, 79, 95, 111, 127], [63, 9]⟩
theorem state067_checked : filteredBlockTailCheck 4 3 5 3 bank initial state067 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state068 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 9]⟩
theorem state068_checked : filteredBlockTailCheck 4 3 5 3 bank initial state068 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state069 : FilteredScanState := ⟨[95, 111, 127], [95, 9]⟩
theorem state069_checked : filteredBlockTailCheck 4 3 5 3 bank initial state069 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state070 : FilteredScanState := ⟨[111, 127], [111, 9]⟩
theorem state070_checked : filteredBlockTailCheck 4 3 5 3 bank initial state070 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state071 : FilteredScanState := ⟨[127], [127, 9]⟩
theorem state071_checked : filteredBlockTailCheck 4 3 5 3 bank initial state071 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state072 : FilteredScanState := ⟨[10, 11, 14, 15, 31, 46, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [10, 10]⟩
theorem state072_checked : filteredBlockTailCheck 4 3 5 3 bank initial state072 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state073 : FilteredScanState := ⟨[11, 14, 15, 31, 46, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [11, 10]⟩
theorem state073_checked : filteredBlockTailCheck 4 3 5 3 bank initial state073 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state074 : FilteredScanState := ⟨[14, 15, 31, 46, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [14, 10]⟩
theorem state074_checked : filteredBlockTailCheck 4 3 5 3 bank initial state074 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state075 : FilteredScanState := ⟨[15, 31, 46, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [15, 10]⟩
theorem state075_checked : filteredBlockTailCheck 4 3 5 3 bank initial state075 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state076 : FilteredScanState := ⟨[31, 46, 47, 63, 79, 95, 110, 111, 127], [31, 10]⟩
theorem state076_checked : filteredBlockTailCheck 4 3 5 3 bank initial state076 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state077 : FilteredScanState := ⟨[46, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [46, 10]⟩
theorem state077_checked : filteredBlockTailCheck 4 3 5 3 bank initial state077 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block133

end FiniteTopology.SortedLayerCatalogue.Shape435
