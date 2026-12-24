module

public import FiniteTopologySharpRise435GeometryBlock039Setup
public import FiniteTopologySharpRise435CoveragePrune

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block039

def state246 : FilteredScanState := ⟨[59, 62, 63, 77, 78, 79, 95, 111, 126, 127], [59, 31]⟩
theorem state246_checked : filteredBlockTailCheck 4 3 5 3 bank initial state246 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state247 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [62, 31]⟩
theorem state247_checked : filteredBlockTailCheck 4 3 5 3 bank initial state247 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state248 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [63, 31]⟩
theorem state248_checked : filteredBlockTailCheck 4 3 5 3 bank initial state248 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state249 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 31]⟩
theorem state249_checked : filteredBlockTailCheck 4 3 5 3 bank initial state249 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state250 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 31]⟩
theorem state250_checked : filteredBlockTailCheck 4 3 5 3 bank initial state250 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state251 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 31]⟩
theorem state251_checked : filteredBlockTailCheck 4 3 5 3 bank initial state251 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state252 : FilteredScanState := ⟨[110, 111], [94, 31]⟩
theorem state252_checked : filteredBlockTailCheck 4 3 5 3 bank initial state252 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state253 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 31]⟩
theorem state253_checked : filteredBlockTailCheck 4 3 5 3 bank initial state253 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state254 : FilteredScanState := ⟨[], [110, 31]⟩
theorem state254_checked : filteredBlockTailCheck 4 3 5 3 bank initial state254 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state255 : FilteredScanState := ⟨[111, 127], [111, 31]⟩
theorem state255_checked : filteredBlockTailCheck 4 3 5 3 bank initial state255 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state256 : FilteredScanState := ⟨[126, 127], [126, 31]⟩
theorem state256_checked : filteredBlockTailCheck 4 3 5 3 bank initial state256 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state257 : FilteredScanState := ⟨[127], [127, 31]⟩
theorem state257_checked : filteredBlockTailCheck 4 3 5 3 bank initial state257 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state258 : FilteredScanState := ⟨[43, 47, 59, 63, 77, 78, 79, 94, 95, 111, 127], [43, 43]⟩
theorem state258_checked : filteredBlockTailCheck 4 3 5 3 bank initial state258 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state259 : FilteredScanState := ⟨[47, 59, 63, 77, 78, 79, 94, 95, 111, 127], [47, 43]⟩
theorem state259_checked : filteredBlockTailCheck 4 3 5 3 bank initial state259 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state260 : FilteredScanState := ⟨[59, 63, 77, 78, 79, 95, 111, 127], [59, 43]⟩
theorem state260_checked : filteredBlockTailCheck 4 3 5 3 bank initial state260 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state261 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 111, 127], [63, 43]⟩
theorem state261_checked : filteredBlockTailCheck 4 3 5 3 bank initial state261 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state262 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 43]⟩
theorem state262_checked : filteredBlockTailCheck 4 3 5 3 bank initial state262 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state263 : FilteredScanState := ⟨[78, 79, 94, 95, 111, 127], [78, 43]⟩
theorem state263_checked : filteredBlockTailCheck 4 3 5 3 bank initial state263 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state264 : FilteredScanState := ⟨[79, 94, 95, 111, 127], [79, 43]⟩
theorem state264_checked : filteredBlockTailCheck 4 3 5 3 bank initial state264 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state265 : FilteredScanState := ⟨[111], [94, 43]⟩
theorem state265_checked : filteredBlockTailCheck 4 3 5 3 bank initial state265 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state266 : FilteredScanState := ⟨[95, 111, 127], [95, 43]⟩
theorem state266_checked : filteredBlockTailCheck 4 3 5 3 bank initial state266 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state267 : FilteredScanState := ⟨[111, 127], [111, 43]⟩
theorem state267_checked : filteredBlockTailCheck 4 3 5 3 bank initial state267 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state268 : FilteredScanState := ⟨[127], [127, 43]⟩
theorem state268_checked : filteredBlockTailCheck 4 3 5 3 bank initial state268 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state269 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [46, 46]⟩
theorem state269_checked : filteredBlockTailCheck 4 3 5 3 bank initial state269 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state270 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [47, 46]⟩
theorem state270_checked : filteredBlockTailCheck 4 3 5 3 bank initial state270 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state271 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [62, 46]⟩
theorem state271_checked : filteredBlockTailCheck 4 3 5 3 bank initial state271 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state272 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [63, 46]⟩
theorem state272_checked : filteredBlockTailCheck 4 3 5 3 bank initial state272 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state273 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 46]⟩
theorem state273_checked : filteredBlockTailCheck 4 3 5 3 bank initial state273 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state274 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 46]⟩
theorem state274_checked : filteredBlockTailCheck 4 3 5 3 bank initial state274 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state275 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 46]⟩
theorem state275_checked : filteredBlockTailCheck 4 3 5 3 bank initial state275 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state276 : FilteredScanState := ⟨[110, 111], [94, 46]⟩
theorem state276_checked : filteredBlockTailCheck 4 3 5 3 bank initial state276 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state277 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 46]⟩
theorem state277_checked : filteredBlockTailCheck 4 3 5 3 bank initial state277 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state278 : FilteredScanState := ⟨[], [110, 46]⟩
theorem state278_checked : filteredBlockTailCheck 4 3 5 3 bank initial state278 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state279 : FilteredScanState := ⟨[111, 127], [111, 46]⟩
theorem state279_checked : filteredBlockTailCheck 4 3 5 3 bank initial state279 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state280 : FilteredScanState := ⟨[126, 127], [126, 46]⟩
theorem state280_checked : filteredBlockTailCheck 4 3 5 3 bank initial state280 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state281 : FilteredScanState := ⟨[127], [127, 46]⟩
theorem state281_checked : filteredBlockTailCheck 4 3 5 3 bank initial state281 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state282 : FilteredScanState := ⟨[47, 59, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [47, 47]⟩
theorem state282_checked : filteredBlockTailCheck 4 3 5 3 bank initial state282 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

end Block039

end FiniteTopology.SortedLayerCatalogue.Shape435
