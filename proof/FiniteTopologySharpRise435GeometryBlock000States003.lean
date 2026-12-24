module

public import FiniteTopologySharpRise435GeometryBlock000Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block000

private def lowerCached : Rows := [48, 48, 64, 64, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state138 : FilteredScanState := ⟨[15, 23, 27, 31, 39, 43, 47, 55, 59, 63, 77, 78, 79, 95, 111, 127], [15, 13]⟩
theorem state138_checked : filteredBlockTailCheck 4 3 5 3 bank initial state138 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state139 : FilteredScanState := ⟨[23, 31, 39, 43, 47, 55, 63, 77, 78, 79, 95, 111, 127], [23, 13]⟩
theorem state139_checked : filteredBlockTailCheck 4 3 5 3 bank initial state139 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state140 : FilteredScanState := ⟨[27, 31, 39, 43, 47, 59, 63, 77, 78, 79, 95, 111, 127], [27, 13]⟩
theorem state140_checked : filteredBlockTailCheck 4 3 5 3 bank initial state140 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state141 : FilteredScanState := ⟨[31, 39, 43, 47, 55, 59, 63, 77, 78, 79, 95, 111, 127], [31, 13]⟩
theorem state141_checked : filteredBlockTailCheck 4 3 5 3 bank initial state141 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state142 : FilteredScanState := ⟨[39, 47, 55, 63, 77, 78, 79, 95, 111, 127], [39, 13]⟩
theorem state142_checked : filteredBlockTailCheck 4 3 5 3 bank initial state142 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state143 : FilteredScanState := ⟨[43, 47, 59, 63, 77, 78, 79, 95, 111, 127], [43, 13]⟩
theorem state143_checked : filteredBlockTailCheck 4 3 5 3 bank initial state143 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state144 : FilteredScanState := ⟨[47, 55, 59, 63, 77, 78, 79, 95, 111, 127], [47, 13]⟩
theorem state144_checked : filteredBlockTailCheck 4 3 5 3 bank initial state144 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state145 : FilteredScanState := ⟨[55, 59, 63, 77, 78, 79, 95, 111, 127], [55, 13]⟩
theorem state145_checked : filteredBlockTailCheck 4 3 5 3 bank initial state145 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state146 : FilteredScanState := ⟨[59, 63, 77, 78, 79, 95, 111, 127], [59, 13]⟩
theorem state146_checked : filteredBlockTailCheck 4 3 5 3 bank initial state146 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state147 : FilteredScanState := ⟨[63, 77, 78, 79, 95, 111, 127], [63, 13]⟩
theorem state147_checked : filteredBlockTailCheck 4 3 5 3 bank initial state147 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state148 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 13]⟩
theorem state148_checked : filteredBlockTailCheck 4 3 5 3 bank initial state148 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state149 : FilteredScanState := ⟨[78, 79, 95, 111, 127], [78, 13]⟩
theorem state149_checked : filteredBlockTailCheck 4 3 5 3 bank initial state149 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state150 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 13]⟩
theorem state150_checked : filteredBlockTailCheck 4 3 5 3 bank initial state150 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state151 : FilteredScanState := ⟨[95, 111, 127], [95, 13]⟩
theorem state151_checked : filteredBlockTailCheck 4 3 5 3 bank initial state151 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state152 : FilteredScanState := ⟨[111, 127], [111, 13]⟩
theorem state152_checked : filteredBlockTailCheck 4 3 5 3 bank initial state152 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state153 : FilteredScanState := ⟨[127], [127, 13]⟩
theorem state153_checked : filteredBlockTailCheck 4 3 5 3 bank initial state153 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state154 : FilteredScanState := ⟨[14, 15, 23, 27, 31, 39, 43, 47, 55, 59, 63, 77, 78, 79, 95, 111, 127], [14, 14]⟩
theorem state154_checked : filteredBlockTailCheck 4 3 5 3 bank initial state154 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state155 : FilteredScanState := ⟨[15, 23, 27, 31, 39, 43, 47, 55, 59, 63, 77, 78, 79, 95, 111, 127], [15, 14]⟩
theorem state155_checked : filteredBlockTailCheck 4 3 5 3 bank initial state155 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state156 : FilteredScanState := ⟨[23, 31, 39, 43, 47, 55, 63, 77, 78, 79, 95, 111, 127], [23, 14]⟩
theorem state156_checked : filteredBlockTailCheck 4 3 5 3 bank initial state156 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state157 : FilteredScanState := ⟨[27, 31, 39, 43, 47, 59, 63, 77, 78, 79, 95, 111, 127], [27, 14]⟩
theorem state157_checked : filteredBlockTailCheck 4 3 5 3 bank initial state157 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state158 : FilteredScanState := ⟨[31, 39, 43, 47, 55, 59, 63, 77, 78, 79, 95, 111, 127], [31, 14]⟩
theorem state158_checked : filteredBlockTailCheck 4 3 5 3 bank initial state158 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state159 : FilteredScanState := ⟨[39, 47, 55, 63, 77, 78, 79, 95, 111, 127], [39, 14]⟩
theorem state159_checked : filteredBlockTailCheck 4 3 5 3 bank initial state159 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state160 : FilteredScanState := ⟨[43, 47, 59, 63, 77, 78, 79, 95, 111, 127], [43, 14]⟩
theorem state160_checked : filteredBlockTailCheck 4 3 5 3 bank initial state160 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block000

end FiniteTopology.SortedLayerCatalogue.Shape435
