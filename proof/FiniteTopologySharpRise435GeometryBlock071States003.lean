module

public import FiniteTopologySharpRise435GeometryBlock071Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block071

private def lowerCached : Rows := [32, 32, 80, 80, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state121 : FilteredScanState := ⟨[30, 31, 47, 63, 77, 78, 79, 94, 95, 111, 127], [30, 12]⟩
theorem state121_checked : filteredBlockTailCheck 4 3 5 3 bank initial state121 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state122 : FilteredScanState := ⟨[31, 47, 63, 77, 78, 79, 93, 94, 95, 111, 127], [31, 12]⟩
theorem state122_checked : filteredBlockTailCheck 4 3 5 3 bank initial state122 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state123 : FilteredScanState := ⟨[47, 63, 77, 78, 79, 92, 93, 94, 95, 111, 127], [47, 12]⟩
theorem state123_checked : filteredBlockTailCheck 4 3 5 3 bank initial state123 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state124 : FilteredScanState := ⟨[63, 77, 78, 79, 93, 94, 95, 111, 127], [63, 12]⟩
theorem state124_checked : filteredBlockTailCheck 4 3 5 3 bank initial state124 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state125 : FilteredScanState := ⟨[77, 79, 93, 95, 111, 127], [77, 12]⟩
theorem state125_checked : filteredBlockTailCheck 4 3 5 3 bank initial state125 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state126 : FilteredScanState := ⟨[78, 79, 94, 95, 111, 127], [78, 12]⟩
theorem state126_checked : filteredBlockTailCheck 4 3 5 3 bank initial state126 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state127 : FilteredScanState := ⟨[79, 93, 94, 95, 111, 127], [79, 12]⟩
theorem state127_checked : filteredBlockTailCheck 4 3 5 3 bank initial state127 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state128 : FilteredScanState := ⟨[92, 93, 94, 95, 127], [92, 12]⟩
theorem state128_checked : filteredBlockTailCheck 4 3 5 3 bank initial state128 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state129 : FilteredScanState := ⟨[93, 94, 95, 111, 127], [93, 12]⟩
theorem state129_checked : filteredBlockTailCheck 4 3 5 3 bank initial state129 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state130 : FilteredScanState := ⟨[94, 95, 111, 127], [94, 12]⟩
theorem state130_checked : filteredBlockTailCheck 4 3 5 3 bank initial state130 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state131 : FilteredScanState := ⟨[95, 111, 127], [95, 12]⟩
theorem state131_checked : filteredBlockTailCheck 4 3 5 3 bank initial state131 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state132 : FilteredScanState := ⟨[111, 127], [111, 12]⟩
theorem state132_checked : filteredBlockTailCheck 4 3 5 3 bank initial state132 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state133 : FilteredScanState := ⟨[127], [127, 12]⟩
theorem state133_checked : filteredBlockTailCheck 4 3 5 3 bank initial state133 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state134 : FilteredScanState := ⟨[13, 14, 15, 29, 30, 31, 39, 43, 47, 63, 77, 78, 79, 92, 93, 94, 95, 111, 127], [13, 13]⟩
theorem state134_checked : filteredBlockTailCheck 4 3 5 3 bank initial state134 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state135 : FilteredScanState := ⟨[14, 15, 29, 30, 31, 39, 43, 47, 63, 77, 78, 79, 92, 93, 94, 95, 111, 127], [14, 13]⟩
theorem state135_checked : filteredBlockTailCheck 4 3 5 3 bank initial state135 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state136 : FilteredScanState := ⟨[15, 29, 30, 31, 39, 43, 47, 63, 77, 78, 79, 92, 93, 94, 95, 111, 127], [15, 13]⟩
theorem state136_checked : filteredBlockTailCheck 4 3 5 3 bank initial state136 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state137 : FilteredScanState := ⟨[29, 31, 39, 43, 47, 63, 77, 78, 79, 93, 95, 111, 127], [29, 13]⟩
theorem state137_checked : filteredBlockTailCheck 4 3 5 3 bank initial state137 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state138 : FilteredScanState := ⟨[30, 31, 39, 43, 47, 63, 77, 78, 79, 94, 95, 111, 127], [30, 13]⟩
theorem state138_checked : filteredBlockTailCheck 4 3 5 3 bank initial state138 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state139 : FilteredScanState := ⟨[31, 39, 43, 47, 63, 77, 78, 79, 93, 94, 95, 111, 127], [31, 13]⟩
theorem state139_checked : filteredBlockTailCheck 4 3 5 3 bank initial state139 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state140 : FilteredScanState := ⟨[39, 47, 63, 77, 78, 79, 93, 94, 95, 111, 127], [39, 13]⟩
theorem state140_checked : filteredBlockTailCheck 4 3 5 3 bank initial state140 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state141 : FilteredScanState := ⟨[43, 47, 63, 77, 78, 79, 93, 94, 95, 111, 127], [43, 13]⟩
theorem state141_checked : filteredBlockTailCheck 4 3 5 3 bank initial state141 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state142 : FilteredScanState := ⟨[47, 63, 77, 78, 79, 92, 93, 94, 95, 111, 127], [47, 13]⟩
theorem state142_checked : filteredBlockTailCheck 4 3 5 3 bank initial state142 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state143 : FilteredScanState := ⟨[63, 77, 78, 79, 93, 94, 95, 111, 127], [63, 13]⟩
theorem state143_checked : filteredBlockTailCheck 4 3 5 3 bank initial state143 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state144 : FilteredScanState := ⟨[77, 79, 93, 95, 111, 127], [77, 13]⟩
theorem state144_checked : filteredBlockTailCheck 4 3 5 3 bank initial state144 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state145 : FilteredScanState := ⟨[78, 79, 94, 95, 111, 127], [78, 13]⟩
theorem state145_checked : filteredBlockTailCheck 4 3 5 3 bank initial state145 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state146 : FilteredScanState := ⟨[79, 93, 94, 95, 111, 127], [79, 13]⟩
theorem state146_checked : filteredBlockTailCheck 4 3 5 3 bank initial state146 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state147 : FilteredScanState := ⟨[92, 93, 94, 95, 127], [92, 13]⟩
theorem state147_checked : filteredBlockTailCheck 4 3 5 3 bank initial state147 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state148 : FilteredScanState := ⟨[93, 94, 95, 111, 127], [93, 13]⟩
theorem state148_checked : filteredBlockTailCheck 4 3 5 3 bank initial state148 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state149 : FilteredScanState := ⟨[94, 95, 111, 127], [94, 13]⟩
theorem state149_checked : filteredBlockTailCheck 4 3 5 3 bank initial state149 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state150 : FilteredScanState := ⟨[95, 111, 127], [95, 13]⟩
theorem state150_checked : filteredBlockTailCheck 4 3 5 3 bank initial state150 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state151 : FilteredScanState := ⟨[111, 127], [111, 13]⟩
theorem state151_checked : filteredBlockTailCheck 4 3 5 3 bank initial state151 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state152 : FilteredScanState := ⟨[127], [127, 13]⟩
theorem state152_checked : filteredBlockTailCheck 4 3 5 3 bank initial state152 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state153 : FilteredScanState := ⟨[14, 15, 29, 30, 31, 39, 43, 47, 63, 77, 78, 79, 92, 93, 94, 95, 111, 127], [14, 14]⟩
theorem state153_checked : filteredBlockTailCheck 4 3 5 3 bank initial state153 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state154 : FilteredScanState := ⟨[15, 29, 30, 31, 39, 43, 47, 63, 77, 78, 79, 92, 93, 94, 95, 111, 127], [15, 14]⟩
theorem state154_checked : filteredBlockTailCheck 4 3 5 3 bank initial state154 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state155 : FilteredScanState := ⟨[29, 31, 39, 43, 47, 63, 77, 78, 79, 93, 95, 111, 127], [29, 14]⟩
theorem state155_checked : filteredBlockTailCheck 4 3 5 3 bank initial state155 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state156 : FilteredScanState := ⟨[30, 31, 39, 43, 47, 63, 77, 78, 79, 94, 95, 111, 127], [30, 14]⟩
theorem state156_checked : filteredBlockTailCheck 4 3 5 3 bank initial state156 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state157 : FilteredScanState := ⟨[31, 39, 43, 47, 63, 77, 78, 79, 93, 94, 95, 111, 127], [31, 14]⟩
theorem state157_checked : filteredBlockTailCheck 4 3 5 3 bank initial state157 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block071

end FiniteTopology.SortedLayerCatalogue.Shape435
