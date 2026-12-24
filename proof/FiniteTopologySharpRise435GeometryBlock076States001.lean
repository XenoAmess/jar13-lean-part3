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

def state024 : FilteredScanState := ⟨[47, 61, 63, 77, 79, 93, 95, 109, 111, 125, 127], [47, 5]⟩
theorem state024_checked : filteredBlockTailCheck 4 3 5 3 bank initial state024 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state025 : FilteredScanState := ⟨[61, 63, 77, 79, 93, 95, 109, 111, 125, 127], [61, 5]⟩
theorem state025_checked : filteredBlockTailCheck 4 3 5 3 bank initial state025 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state026 : FilteredScanState := ⟨[63, 77, 79, 93, 95, 109, 111, 125, 127], [63, 5]⟩
theorem state026_checked : filteredBlockTailCheck 4 3 5 3 bank initial state026 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state027 : FilteredScanState := ⟨[77, 79, 93, 95, 109, 111, 125, 127], [77, 5]⟩
theorem state027_checked : filteredBlockTailCheck 4 3 5 3 bank initial state027 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state028 : FilteredScanState := ⟨[79, 93, 95, 109, 111, 125, 127], [79, 5]⟩
theorem state028_checked : filteredBlockTailCheck 4 3 5 3 bank initial state028 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state029 : FilteredScanState := ⟨[93, 95, 109, 111, 125, 127], [93, 5]⟩
theorem state029_checked : filteredBlockTailCheck 4 3 5 3 bank initial state029 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state030 : FilteredScanState := ⟨[95, 109, 111, 125, 127], [95, 5]⟩
theorem state030_checked : filteredBlockTailCheck 4 3 5 3 bank initial state030 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state031 : FilteredScanState := ⟨[109, 111, 125, 127], [109, 5]⟩
theorem state031_checked : filteredBlockTailCheck 4 3 5 3 bank initial state031 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state032 : FilteredScanState := ⟨[111, 125, 127], [111, 5]⟩
theorem state032_checked : filteredBlockTailCheck 4 3 5 3 bank initial state032 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state033 : FilteredScanState := ⟨[125, 127], [125, 5]⟩
theorem state033_checked : filteredBlockTailCheck 4 3 5 3 bank initial state033 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state034 : FilteredScanState := ⟨[127], [127, 5]⟩
theorem state034_checked : filteredBlockTailCheck 4 3 5 3 bank initial state034 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state035 : FilteredScanState := ⟨[6, 7, 9, 14, 15, 30, 31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [6, 6]⟩
theorem state035_checked : filteredBlockTailCheck 4 3 5 3 bank initial state035 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state036 : FilteredScanState := ⟨[7, 14, 15, 30, 31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [7, 6]⟩
theorem state036_checked : filteredBlockTailCheck 4 3 5 3 bank initial state036 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state037 : FilteredScanState := ⟨[9, 15, 31, 47, 63, 79, 95, 111, 127], [9, 6]⟩
theorem state037_checked : filteredBlockTailCheck 4 3 5 3 bank initial state037 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state038 : FilteredScanState := ⟨[14, 15, 30, 31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [14, 6]⟩
theorem state038_checked : filteredBlockTailCheck 4 3 5 3 bank initial state038 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state039 : FilteredScanState := ⟨[15, 30, 31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [15, 6]⟩
theorem state039_checked : filteredBlockTailCheck 4 3 5 3 bank initial state039 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state040 : FilteredScanState := ⟨[30, 31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [30, 6]⟩
theorem state040_checked : filteredBlockTailCheck 4 3 5 3 bank initial state040 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state041 : FilteredScanState := ⟨[31, 46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [31, 6]⟩
theorem state041_checked : filteredBlockTailCheck 4 3 5 3 bank initial state041 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state042 : FilteredScanState := ⟨[46, 47, 62, 63, 78, 79, 94, 95, 110, 111, 126, 127], [46, 6]⟩
theorem state042_checked : filteredBlockTailCheck 4 3 5 3 bank initial state042 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
