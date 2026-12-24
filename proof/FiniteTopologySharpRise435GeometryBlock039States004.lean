module

public import FiniteTopologySharpRise435GeometryBlock039Setup
public import FiniteTopologySharpRise435CoveragePrune

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block039

def state116 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [46, 11]⟩
theorem state116_checked : filteredBlockTailCheck 4 3 5 3 bank initial state116 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state117 : FilteredScanState := ⟨[47, 59, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [47, 11]⟩
theorem state117_checked : filteredBlockTailCheck 4 3 5 3 bank initial state117 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state118 : FilteredScanState := ⟨[58, 59, 62, 63, 78, 79, 126, 127], [58, 11]⟩
theorem state118_checked : filteredBlockTailCheck 4 3 5 3 bank initial state118 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state119 : FilteredScanState := ⟨[59, 62, 63, 77, 78, 79, 95, 111, 126, 127], [59, 11]⟩
theorem state119_checked : filteredBlockTailCheck 4 3 5 3 bank initial state119 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state120 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [62, 11]⟩
theorem state120_checked : filteredBlockTailCheck 4 3 5 3 bank initial state120 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state121 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [63, 11]⟩
theorem state121_checked : filteredBlockTailCheck 4 3 5 3 bank initial state121 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state122 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 11]⟩
theorem state122_checked : filteredBlockTailCheck 4 3 5 3 bank initial state122 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state123 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 11]⟩
theorem state123_checked : filteredBlockTailCheck 4 3 5 3 bank initial state123 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state124 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 11]⟩
theorem state124_checked : filteredBlockTailCheck 4 3 5 3 bank initial state124 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state125 : FilteredScanState := ⟨[110, 111], [94, 11]⟩
theorem state125_checked : filteredBlockTailCheck 4 3 5 3 bank initial state125 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state126 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 11]⟩
theorem state126_checked : filteredBlockTailCheck 4 3 5 3 bank initial state126 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state127 : FilteredScanState := ⟨[], [110, 11]⟩
theorem state127_checked : filteredBlockTailCheck 4 3 5 3 bank initial state127 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state128 : FilteredScanState := ⟨[111, 127], [111, 11]⟩
theorem state128_checked : filteredBlockTailCheck 4 3 5 3 bank initial state128 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state129 : FilteredScanState := ⟨[126, 127], [126, 11]⟩
theorem state129_checked : filteredBlockTailCheck 4 3 5 3 bank initial state129 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state130 : FilteredScanState := ⟨[127], [127, 11]⟩
theorem state130_checked : filteredBlockTailCheck 4 3 5 3 bank initial state130 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state131 : FilteredScanState := ⟨[12, 13, 14, 15, 30, 31, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [12, 12]⟩
theorem state131_checked : filteredBlockTailCheck 4 3 5 3 bank initial state131 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state132 : FilteredScanState := ⟨[13, 14, 15, 30, 31, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [13, 12]⟩
theorem state132_checked : filteredBlockTailCheck 4 3 5 3 bank initial state132 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state133 : FilteredScanState := ⟨[14, 15, 30, 31, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [14, 12]⟩
theorem state133_checked : filteredBlockTailCheck 4 3 5 3 bank initial state133 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state134 : FilteredScanState := ⟨[15, 30, 31, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [15, 12]⟩
theorem state134_checked : filteredBlockTailCheck 4 3 5 3 bank initial state134 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state135 : FilteredScanState := ⟨[30, 31, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [30, 12]⟩
theorem state135_checked : filteredBlockTailCheck 4 3 5 3 bank initial state135 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state136 : FilteredScanState := ⟨[31, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [31, 12]⟩
theorem state136_checked : filteredBlockTailCheck 4 3 5 3 bank initial state136 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state137 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [46, 12]⟩
theorem state137_checked : filteredBlockTailCheck 4 3 5 3 bank initial state137 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state138 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [47, 12]⟩
theorem state138_checked : filteredBlockTailCheck 4 3 5 3 bank initial state138 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state139 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [62, 12]⟩
theorem state139_checked : filteredBlockTailCheck 4 3 5 3 bank initial state139 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

end Block039

end FiniteTopology.SortedLayerCatalogue.Shape435
