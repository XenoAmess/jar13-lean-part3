module

public import FiniteTopologySharpRise435GeometryBlock077Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block077

private def lowerCached : Rows := [0, 64, 112, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state038 : FilteredScanState := ⟨[63, 79, 94, 95, 110, 111, 126, 127], [63, 6]⟩
theorem state038_checked : filteredBlockTailCheck 4 3 5 3 bank initial state038 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state039 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 6]⟩
theorem state039_checked : filteredBlockTailCheck 4 3 5 3 bank initial state039 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state040 : FilteredScanState := ⟨[94, 95, 126, 127], [94, 6]⟩
theorem state040_checked : filteredBlockTailCheck 4 3 5 3 bank initial state040 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state041 : FilteredScanState := ⟨[95, 111, 126, 127], [95, 6]⟩
theorem state041_checked : filteredBlockTailCheck 4 3 5 3 bank initial state041 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state042 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 6]⟩
theorem state042_checked : filteredBlockTailCheck 4 3 5 3 bank initial state042 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state043 : FilteredScanState := ⟨[111, 126, 127], [111, 6]⟩
theorem state043_checked : filteredBlockTailCheck 4 3 5 3 bank initial state043 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state044 : FilteredScanState := ⟨[126, 127], [126, 6]⟩
theorem state044_checked : filteredBlockTailCheck 4 3 5 3 bank initial state044 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state045 : FilteredScanState := ⟨[127], [127, 6]⟩
theorem state045_checked : filteredBlockTailCheck 4 3 5 3 bank initial state045 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state046 : FilteredScanState := ⟨[7, 11, 13, 14, 15, 29, 30, 31, 45, 46, 47, 61, 62, 63, 79, 94, 95, 110, 111, 126, 127], [7, 7]⟩
theorem state046_checked : filteredBlockTailCheck 4 3 5 3 bank initial state046 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state047 : FilteredScanState := ⟨[11, 13, 14, 15, 29, 30, 31, 45, 46, 47, 61, 62, 63, 79, 94, 95, 110, 111, 126, 127], [11, 7]⟩
theorem state047_checked : filteredBlockTailCheck 4 3 5 3 bank initial state047 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state048 : FilteredScanState := ⟨[13, 14, 15, 29, 30, 31, 45, 46, 47, 61, 62, 63, 79, 94, 95, 110, 111, 126, 127], [13, 7]⟩
theorem state048_checked : filteredBlockTailCheck 4 3 5 3 bank initial state048 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state049 : FilteredScanState := ⟨[14, 15, 29, 30, 31, 45, 46, 47, 61, 62, 63, 79, 94, 95, 110, 111, 126, 127], [14, 7]⟩
theorem state049_checked : filteredBlockTailCheck 4 3 5 3 bank initial state049 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state050 : FilteredScanState := ⟨[15, 29, 30, 31, 45, 46, 47, 61, 62, 63, 79, 94, 95, 110, 111, 126, 127], [15, 7]⟩
theorem state050_checked : filteredBlockTailCheck 4 3 5 3 bank initial state050 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state051 : FilteredScanState := ⟨[29, 31, 45, 46, 47, 61, 63, 79, 95, 110, 111, 127], [29, 7]⟩
theorem state051_checked : filteredBlockTailCheck 4 3 5 3 bank initial state051 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state052 : FilteredScanState := ⟨[30, 31, 45, 46, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [30, 7]⟩
theorem state052_checked : filteredBlockTailCheck 4 3 5 3 bank initial state052 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state053 : FilteredScanState := ⟨[31, 45, 46, 47, 61, 62, 63, 79, 94, 95, 110, 111, 126, 127], [31, 7]⟩
theorem state053_checked : filteredBlockTailCheck 4 3 5 3 bank initial state053 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state054 : FilteredScanState := ⟨[45, 47, 61, 63, 79, 94, 95, 111, 127], [45, 7]⟩
theorem state054_checked : filteredBlockTailCheck 4 3 5 3 bank initial state054 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state055 : FilteredScanState := ⟨[46, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [46, 7]⟩
theorem state055_checked : filteredBlockTailCheck 4 3 5 3 bank initial state055 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block077

end FiniteTopology.SortedLayerCatalogue.Shape435
