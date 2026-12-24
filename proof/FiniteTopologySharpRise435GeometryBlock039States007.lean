module

public import FiniteTopologySharpRise435GeometryBlock039Setup
public import FiniteTopologySharpRise435CoveragePrune

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block039

def state182 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [63, 14]⟩
theorem state182_checked : filteredBlockTailCheck 4 3 5 3 bank initial state182 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state183 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 14]⟩
theorem state183_checked : filteredBlockTailCheck 4 3 5 3 bank initial state183 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state184 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 14]⟩
theorem state184_checked : filteredBlockTailCheck 4 3 5 3 bank initial state184 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state185 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 14]⟩
theorem state185_checked : filteredBlockTailCheck 4 3 5 3 bank initial state185 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state186 : FilteredScanState := ⟨[110, 111], [94, 14]⟩
theorem state186_checked : filteredBlockTailCheck 4 3 5 3 bank initial state186 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state187 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 14]⟩
theorem state187_checked : filteredBlockTailCheck 4 3 5 3 bank initial state187 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state188 : FilteredScanState := ⟨[], [110, 14]⟩
theorem state188_checked : filteredBlockTailCheck 4 3 5 3 bank initial state188 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state189 : FilteredScanState := ⟨[111, 127], [111, 14]⟩
theorem state189_checked : filteredBlockTailCheck 4 3 5 3 bank initial state189 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state190 : FilteredScanState := ⟨[126, 127], [126, 14]⟩
theorem state190_checked : filteredBlockTailCheck 4 3 5 3 bank initial state190 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state191 : FilteredScanState := ⟨[127], [127, 14]⟩
theorem state191_checked : filteredBlockTailCheck 4 3 5 3 bank initial state191 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state192 : FilteredScanState := ⟨[15, 27, 30, 31, 43, 46, 47, 58, 59, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [15, 15]⟩
theorem state192_checked : filteredBlockTailCheck 4 3 5 3 bank initial state192 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state193 : FilteredScanState := ⟨[27, 31, 43, 46, 47, 59, 63, 77, 78, 79, 95, 110, 111, 127], [27, 15]⟩
theorem state193_checked : filteredBlockTailCheck 4 3 5 3 bank initial state193 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state194 : FilteredScanState := ⟨[30, 31, 43, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [30, 15]⟩
theorem state194_checked : filteredBlockTailCheck 4 3 5 3 bank initial state194 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state195 : FilteredScanState := ⟨[31, 43, 46, 47, 59, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [31, 15]⟩
theorem state195_checked : filteredBlockTailCheck 4 3 5 3 bank initial state195 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state196 : FilteredScanState := ⟨[43, 47, 59, 63, 77, 78, 79, 94, 95, 111, 127], [43, 15]⟩
theorem state196_checked : filteredBlockTailCheck 4 3 5 3 bank initial state196 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state197 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [46, 15]⟩
theorem state197_checked : filteredBlockTailCheck 4 3 5 3 bank initial state197 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state198 : FilteredScanState := ⟨[47, 59, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [47, 15]⟩
theorem state198_checked : filteredBlockTailCheck 4 3 5 3 bank initial state198 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state199 : FilteredScanState := ⟨[58, 59, 62, 63, 78, 79, 126, 127], [58, 15]⟩
theorem state199_checked : filteredBlockTailCheck 4 3 5 3 bank initial state199 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state200 : FilteredScanState := ⟨[59, 62, 63, 77, 78, 79, 95, 111, 126, 127], [59, 15]⟩
theorem state200_checked : filteredBlockTailCheck 4 3 5 3 bank initial state200 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state201 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [62, 15]⟩
theorem state201_checked : filteredBlockTailCheck 4 3 5 3 bank initial state201 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

end Block039

end FiniteTopology.SortedLayerCatalogue.Shape435
