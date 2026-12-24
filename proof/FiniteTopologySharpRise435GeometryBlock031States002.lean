module

public import FiniteTopologySharpRise435GeometryBlock031Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block031

private def lowerCached : Rows := [80, 96, 96, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state128 : FilteredScanState := ⟨[95, 127], [95, 27]⟩
theorem state128_checked : filteredBlockTailCheck 4 3 5 3 bank initial state128 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state129 : FilteredScanState := ⟨[111, 127], [111, 27]⟩
theorem state129_checked : filteredBlockTailCheck 4 3 5 3 bank initial state129 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state130 : FilteredScanState := ⟨[127], [127, 27]⟩
theorem state130_checked : filteredBlockTailCheck 4 3 5 3 bank initial state130 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state131 : FilteredScanState := ⟨[29, 31, 47, 63, 95, 111, 127], [29, 29]⟩
theorem state131_checked : filteredBlockTailCheck 4 3 5 3 bank initial state131 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state132 : FilteredScanState := ⟨[31, 47, 63, 95, 111, 127], [31, 29]⟩
theorem state132_checked : filteredBlockTailCheck 4 3 5 3 bank initial state132 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state133 : FilteredScanState := ⟨[47, 63, 95, 111, 127], [47, 29]⟩
theorem state133_checked : filteredBlockTailCheck 4 3 5 3 bank initial state133 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state134 : FilteredScanState := ⟨[95, 111], [63, 29]⟩
theorem state134_checked : filteredBlockTailCheck 4 3 5 3 bank initial state134 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state135 : FilteredScanState := ⟨[95, 127], [95, 29]⟩
theorem state135_checked : filteredBlockTailCheck 4 3 5 3 bank initial state135 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state136 : FilteredScanState := ⟨[111, 127], [111, 29]⟩
theorem state136_checked : filteredBlockTailCheck 4 3 5 3 bank initial state136 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state137 : FilteredScanState := ⟨[127], [127, 29]⟩
theorem state137_checked : filteredBlockTailCheck 4 3 5 3 bank initial state137 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state138 : FilteredScanState := ⟨[31, 47, 63, 95, 111, 127], [31, 31]⟩
theorem state138_checked : filteredBlockTailCheck 4 3 5 3 bank initial state138 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state139 : FilteredScanState := ⟨[47, 63, 95, 111, 127], [47, 31]⟩
theorem state139_checked : filteredBlockTailCheck 4 3 5 3 bank initial state139 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state140 : FilteredScanState := ⟨[95, 111], [63, 31]⟩
theorem state140_checked : filteredBlockTailCheck 4 3 5 3 bank initial state140 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state141 : FilteredScanState := ⟨[95, 127], [95, 31]⟩
theorem state141_checked : filteredBlockTailCheck 4 3 5 3 bank initial state141 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state142 : FilteredScanState := ⟨[111, 127], [111, 31]⟩
theorem state142_checked : filteredBlockTailCheck 4 3 5 3 bank initial state142 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state143 : FilteredScanState := ⟨[127], [127, 31]⟩
theorem state143_checked : filteredBlockTailCheck 4 3 5 3 bank initial state143 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state144 : FilteredScanState := ⟨[47, 63, 95, 111, 127], [47, 47]⟩
theorem state144_checked : filteredBlockTailCheck 4 3 5 3 bank initial state144 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state145 : FilteredScanState := ⟨[95, 111], [63, 47]⟩
theorem state145_checked : filteredBlockTailCheck 4 3 5 3 bank initial state145 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state146 : FilteredScanState := ⟨[95, 127], [95, 47]⟩
theorem state146_checked : filteredBlockTailCheck 4 3 5 3 bank initial state146 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state147 : FilteredScanState := ⟨[111, 127], [111, 47]⟩
theorem state147_checked : filteredBlockTailCheck 4 3 5 3 bank initial state147 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state148 : FilteredScanState := ⟨[127], [127, 47]⟩
theorem state148_checked : filteredBlockTailCheck 4 3 5 3 bank initial state148 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state149 : FilteredScanState := ⟨[95], [95, 63]⟩
theorem state149_checked : filteredBlockTailCheck 4 3 5 3 bank initial state149 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state150 : FilteredScanState := ⟨[111], [111, 63]⟩
theorem state150_checked : filteredBlockTailCheck 4 3 5 3 bank initial state150 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state151 : FilteredScanState := ⟨[95, 127], [95, 95]⟩
theorem state151_checked : filteredBlockTailCheck 4 3 5 3 bank initial state151 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state152 : FilteredScanState := ⟨[127], [127, 95]⟩
theorem state152_checked : filteredBlockTailCheck 4 3 5 3 bank initial state152 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state153 : FilteredScanState := ⟨[111, 127], [111, 111]⟩
theorem state153_checked : filteredBlockTailCheck 4 3 5 3 bank initial state153 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state154 : FilteredScanState := ⟨[127], [127, 111]⟩
theorem state154_checked : filteredBlockTailCheck 4 3 5 3 bank initial state154 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state155 : FilteredScanState := ⟨[127], [127, 127]⟩
theorem state155_checked : filteredBlockTailCheck 4 3 5 3 bank initial state155 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block031

end FiniteTopology.SortedLayerCatalogue.Shape435
