module

public import FiniteTopologySharpRise435GeometryBlock039Setup
public import FiniteTopologySharpRise435CoveragePrune

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block039

def state283 : FilteredScanState := ⟨[59, 62, 63, 77, 78, 79, 95, 111, 126, 127], [59, 47]⟩
theorem state283_checked : filteredBlockTailCheck 4 3 5 3 bank initial state283 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state284 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [62, 47]⟩
theorem state284_checked : filteredBlockTailCheck 4 3 5 3 bank initial state284 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state285 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [63, 47]⟩
theorem state285_checked : filteredBlockTailCheck 4 3 5 3 bank initial state285 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state286 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 47]⟩
theorem state286_checked : filteredBlockTailCheck 4 3 5 3 bank initial state286 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state287 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 47]⟩
theorem state287_checked : filteredBlockTailCheck 4 3 5 3 bank initial state287 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state288 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 47]⟩
theorem state288_checked : filteredBlockTailCheck 4 3 5 3 bank initial state288 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state289 : FilteredScanState := ⟨[110, 111], [94, 47]⟩
theorem state289_checked : filteredBlockTailCheck 4 3 5 3 bank initial state289 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state290 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 47]⟩
theorem state290_checked : filteredBlockTailCheck 4 3 5 3 bank initial state290 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state291 : FilteredScanState := ⟨[], [110, 47]⟩
theorem state291_checked : filteredBlockTailCheck 4 3 5 3 bank initial state291 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state292 : FilteredScanState := ⟨[111, 127], [111, 47]⟩
theorem state292_checked : filteredBlockTailCheck 4 3 5 3 bank initial state292 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state293 : FilteredScanState := ⟨[126, 127], [126, 47]⟩
theorem state293_checked : filteredBlockTailCheck 4 3 5 3 bank initial state293 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state294 : FilteredScanState := ⟨[127], [127, 47]⟩
theorem state294_checked : filteredBlockTailCheck 4 3 5 3 bank initial state294 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state295 : FilteredScanState := ⟨[58, 59, 62, 63, 78, 79, 126, 127], [58, 58]⟩
theorem state295_checked : filteredBlockTailCheck 4 3 5 3 bank initial state295 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state296 : FilteredScanState := ⟨[59, 62, 63, 78, 79, 126, 127], [59, 58]⟩
theorem state296_checked : filteredBlockTailCheck 4 3 5 3 bank initial state296 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state297 : FilteredScanState := ⟨[62, 63, 78, 79, 126, 127], [62, 58]⟩
theorem state297_checked : filteredBlockTailCheck 4 3 5 3 bank initial state297 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state298 : FilteredScanState := ⟨[63, 78, 79, 126, 127], [63, 58]⟩
theorem state298_checked : filteredBlockTailCheck 4 3 5 3 bank initial state298 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state299 : FilteredScanState := ⟨[78, 79, 126, 127], [78, 58]⟩
theorem state299_checked : filteredBlockTailCheck 4 3 5 3 bank initial state299 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state300 : FilteredScanState := ⟨[79, 126, 127], [79, 58]⟩
theorem state300_checked : filteredBlockTailCheck 4 3 5 3 bank initial state300 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state301 : FilteredScanState := ⟨[126, 127], [126, 58]⟩
theorem state301_checked : filteredBlockTailCheck 4 3 5 3 bank initial state301 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state302 : FilteredScanState := ⟨[127], [127, 58]⟩
theorem state302_checked : filteredBlockTailCheck 4 3 5 3 bank initial state302 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state303 : FilteredScanState := ⟨[59, 62, 63, 77, 78, 79, 95, 111, 126, 127], [59, 59]⟩
theorem state303_checked : filteredBlockTailCheck 4 3 5 3 bank initial state303 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state304 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 95, 111, 126, 127], [62, 59]⟩
theorem state304_checked : filteredBlockTailCheck 4 3 5 3 bank initial state304 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state305 : FilteredScanState := ⟨[63, 77, 78, 79, 95, 111, 126, 127], [63, 59]⟩
theorem state305_checked : filteredBlockTailCheck 4 3 5 3 bank initial state305 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state306 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 59]⟩
theorem state306_checked : filteredBlockTailCheck 4 3 5 3 bank initial state306 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state307 : FilteredScanState := ⟨[78, 79, 95, 111, 126, 127], [78, 59]⟩
theorem state307_checked : filteredBlockTailCheck 4 3 5 3 bank initial state307 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state308 : FilteredScanState := ⟨[79, 95, 111, 126, 127], [79, 59]⟩
theorem state308_checked : filteredBlockTailCheck 4 3 5 3 bank initial state308 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state309 : FilteredScanState := ⟨[95, 111, 127], [95, 59]⟩
theorem state309_checked : filteredBlockTailCheck 4 3 5 3 bank initial state309 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state310 : FilteredScanState := ⟨[111, 127], [111, 59]⟩
theorem state310_checked : filteredBlockTailCheck 4 3 5 3 bank initial state310 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state311 : FilteredScanState := ⟨[126, 127], [126, 59]⟩
theorem state311_checked : filteredBlockTailCheck 4 3 5 3 bank initial state311 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state312 : FilteredScanState := ⟨[127], [127, 59]⟩
theorem state312_checked : filteredBlockTailCheck 4 3 5 3 bank initial state312 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state313 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [62, 62]⟩
theorem state313_checked : filteredBlockTailCheck 4 3 5 3 bank initial state313 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state314 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [63, 62]⟩
theorem state314_checked : filteredBlockTailCheck 4 3 5 3 bank initial state314 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state315 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 62]⟩
theorem state315_checked : filteredBlockTailCheck 4 3 5 3 bank initial state315 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state316 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 62]⟩
theorem state316_checked : filteredBlockTailCheck 4 3 5 3 bank initial state316 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state317 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 62]⟩
theorem state317_checked : filteredBlockTailCheck 4 3 5 3 bank initial state317 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state318 : FilteredScanState := ⟨[110, 111], [94, 62]⟩
theorem state318_checked : filteredBlockTailCheck 4 3 5 3 bank initial state318 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state319 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 62]⟩
theorem state319_checked : filteredBlockTailCheck 4 3 5 3 bank initial state319 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state320 : FilteredScanState := ⟨[], [110, 62]⟩
theorem state320_checked : filteredBlockTailCheck 4 3 5 3 bank initial state320 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state321 : FilteredScanState := ⟨[111, 127], [111, 62]⟩
theorem state321_checked : filteredBlockTailCheck 4 3 5 3 bank initial state321 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state322 : FilteredScanState := ⟨[126, 127], [126, 62]⟩
theorem state322_checked : filteredBlockTailCheck 4 3 5 3 bank initial state322 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state323 : FilteredScanState := ⟨[127], [127, 62]⟩
theorem state323_checked : filteredBlockTailCheck 4 3 5 3 bank initial state323 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

end Block039

end FiniteTopology.SortedLayerCatalogue.Shape435
