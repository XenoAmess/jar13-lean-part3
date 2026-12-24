module

public import FiniteTopologySharpRise435GeometryBlock039Setup
public import FiniteTopologySharpRise435CoveragePrune

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block039

def state230 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [47, 30]⟩
theorem state230_checked : filteredBlockTailCheck 4 3 5 3 bank initial state230 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state231 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [62, 30]⟩
theorem state231_checked : filteredBlockTailCheck 4 3 5 3 bank initial state231 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state232 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [63, 30]⟩
theorem state232_checked : filteredBlockTailCheck 4 3 5 3 bank initial state232 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state233 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 30]⟩
theorem state233_checked : filteredBlockTailCheck 4 3 5 3 bank initial state233 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state234 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 30]⟩
theorem state234_checked : filteredBlockTailCheck 4 3 5 3 bank initial state234 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state235 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 30]⟩
theorem state235_checked : filteredBlockTailCheck 4 3 5 3 bank initial state235 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state236 : FilteredScanState := ⟨[110, 111], [94, 30]⟩
theorem state236_checked : filteredBlockTailCheck 4 3 5 3 bank initial state236 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state237 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 30]⟩
theorem state237_checked : filteredBlockTailCheck 4 3 5 3 bank initial state237 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state238 : FilteredScanState := ⟨[], [110, 30]⟩
theorem state238_checked : filteredBlockTailCheck 4 3 5 3 bank initial state238 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state239 : FilteredScanState := ⟨[111, 127], [111, 30]⟩
theorem state239_checked : filteredBlockTailCheck 4 3 5 3 bank initial state239 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state240 : FilteredScanState := ⟨[126, 127], [126, 30]⟩
theorem state240_checked : filteredBlockTailCheck 4 3 5 3 bank initial state240 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state241 : FilteredScanState := ⟨[127], [127, 30]⟩
theorem state241_checked : filteredBlockTailCheck 4 3 5 3 bank initial state241 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state242 : FilteredScanState := ⟨[31, 43, 46, 47, 59, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [31, 31]⟩
theorem state242_checked : filteredBlockTailCheck 4 3 5 3 bank initial state242 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state243 : FilteredScanState := ⟨[43, 47, 59, 63, 77, 78, 79, 94, 95, 111, 127], [43, 31]⟩
theorem state243_checked : filteredBlockTailCheck 4 3 5 3 bank initial state243 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state244 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [46, 31]⟩
theorem state244_checked : filteredBlockTailCheck 4 3 5 3 bank initial state244 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state245 : FilteredScanState := ⟨[47, 59, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [47, 31]⟩
theorem state245_checked : filteredBlockTailCheck 4 3 5 3 bank initial state245 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

end Block039

end FiniteTopology.SortedLayerCatalogue.Shape435
