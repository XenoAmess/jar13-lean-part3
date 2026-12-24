module

public import FiniteTopologySharpRise435GeometryBlock039Setup
public import FiniteTopologySharpRise435CoveragePrune

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block039

def state140 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [63, 12]⟩
theorem state140_checked : filteredBlockTailCheck 4 3 5 3 bank initial state140 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state141 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 12]⟩
theorem state141_checked : filteredBlockTailCheck 4 3 5 3 bank initial state141 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state142 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 12]⟩
theorem state142_checked : filteredBlockTailCheck 4 3 5 3 bank initial state142 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state143 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 12]⟩
theorem state143_checked : filteredBlockTailCheck 4 3 5 3 bank initial state143 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state144 : FilteredScanState := ⟨[110, 111], [94, 12]⟩
theorem state144_checked : filteredBlockTailCheck 4 3 5 3 bank initial state144 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state145 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 12]⟩
theorem state145_checked : filteredBlockTailCheck 4 3 5 3 bank initial state145 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state146 : FilteredScanState := ⟨[], [110, 12]⟩
theorem state146_checked : filteredBlockTailCheck 4 3 5 3 bank initial state146 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state147 : FilteredScanState := ⟨[111, 127], [111, 12]⟩
theorem state147_checked : filteredBlockTailCheck 4 3 5 3 bank initial state147 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state148 : FilteredScanState := ⟨[126, 127], [126, 12]⟩
theorem state148_checked : filteredBlockTailCheck 4 3 5 3 bank initial state148 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state149 : FilteredScanState := ⟨[127], [127, 12]⟩
theorem state149_checked : filteredBlockTailCheck 4 3 5 3 bank initial state149 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state150 : FilteredScanState := ⟨[13, 14, 15, 27, 30, 31, 43, 46, 47, 59, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [13, 13]⟩
theorem state150_checked : filteredBlockTailCheck 4 3 5 3 bank initial state150 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state151 : FilteredScanState := ⟨[14, 15, 27, 30, 31, 43, 46, 47, 59, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [14, 13]⟩
theorem state151_checked : filteredBlockTailCheck 4 3 5 3 bank initial state151 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state152 : FilteredScanState := ⟨[15, 27, 30, 31, 43, 46, 47, 59, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [15, 13]⟩
theorem state152_checked : filteredBlockTailCheck 4 3 5 3 bank initial state152 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state153 : FilteredScanState := ⟨[27, 31, 43, 46, 47, 59, 63, 77, 78, 79, 95, 110, 111, 127], [27, 13]⟩
theorem state153_checked : filteredBlockTailCheck 4 3 5 3 bank initial state153 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state154 : FilteredScanState := ⟨[30, 31, 43, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [30, 13]⟩
theorem state154_checked : filteredBlockTailCheck 4 3 5 3 bank initial state154 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state155 : FilteredScanState := ⟨[31, 43, 46, 47, 59, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [31, 13]⟩
theorem state155_checked : filteredBlockTailCheck 4 3 5 3 bank initial state155 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state156 : FilteredScanState := ⟨[43, 47, 59, 63, 77, 78, 79, 94, 95, 111, 127], [43, 13]⟩
theorem state156_checked : filteredBlockTailCheck 4 3 5 3 bank initial state156 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state157 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [46, 13]⟩
theorem state157_checked : filteredBlockTailCheck 4 3 5 3 bank initial state157 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state158 : FilteredScanState := ⟨[47, 59, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [47, 13]⟩
theorem state158_checked : filteredBlockTailCheck 4 3 5 3 bank initial state158 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state159 : FilteredScanState := ⟨[59, 62, 63, 77, 78, 79, 95, 111, 126, 127], [59, 13]⟩
theorem state159_checked : filteredBlockTailCheck 4 3 5 3 bank initial state159 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

end Block039

end FiniteTopology.SortedLayerCatalogue.Shape435
