module

public import FiniteTopologySharpRise435GeometryBlock039Setup
public import FiniteTopologySharpRise435CoveragePrune

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block039

def state324 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [63, 63]⟩
theorem state324_checked : filteredBlockTailCheck 4 3 5 3 bank initial state324 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state325 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 63]⟩
theorem state325_checked : filteredBlockTailCheck 4 3 5 3 bank initial state325 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state326 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 63]⟩
theorem state326_checked : filteredBlockTailCheck 4 3 5 3 bank initial state326 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state327 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 63]⟩
theorem state327_checked : filteredBlockTailCheck 4 3 5 3 bank initial state327 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state328 : FilteredScanState := ⟨[110, 111], [94, 63]⟩
theorem state328_checked : filteredBlockTailCheck 4 3 5 3 bank initial state328 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state329 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 63]⟩
theorem state329_checked : filteredBlockTailCheck 4 3 5 3 bank initial state329 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state330 : FilteredScanState := ⟨[], [110, 63]⟩
theorem state330_checked : filteredBlockTailCheck 4 3 5 3 bank initial state330 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state331 : FilteredScanState := ⟨[111, 127], [111, 63]⟩
theorem state331_checked : filteredBlockTailCheck 4 3 5 3 bank initial state331 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state332 : FilteredScanState := ⟨[126, 127], [126, 63]⟩
theorem state332_checked : filteredBlockTailCheck 4 3 5 3 bank initial state332 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state333 : FilteredScanState := ⟨[127], [127, 63]⟩
theorem state333_checked : filteredBlockTailCheck 4 3 5 3 bank initial state333 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state334 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 77]⟩
theorem state334_checked : filteredBlockTailCheck 4 3 5 3 bank initial state334 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state335 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 77]⟩
theorem state335_checked : filteredBlockTailCheck 4 3 5 3 bank initial state335 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state336 : FilteredScanState := ⟨[95, 111, 127], [95, 77]⟩
theorem state336_checked : filteredBlockTailCheck 4 3 5 3 bank initial state336 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state337 : FilteredScanState := ⟨[111, 127], [111, 77]⟩
theorem state337_checked : filteredBlockTailCheck 4 3 5 3 bank initial state337 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state338 : FilteredScanState := ⟨[127], [127, 77]⟩
theorem state338_checked : filteredBlockTailCheck 4 3 5 3 bank initial state338 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state339 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 78]⟩
theorem state339_checked : filteredBlockTailCheck 4 3 5 3 bank initial state339 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state340 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 78]⟩
theorem state340_checked : filteredBlockTailCheck 4 3 5 3 bank initial state340 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state341 : FilteredScanState := ⟨[110, 111], [94, 78]⟩
theorem state341_checked : filteredBlockTailCheck 4 3 5 3 bank initial state341 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state342 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 78]⟩
theorem state342_checked : filteredBlockTailCheck 4 3 5 3 bank initial state342 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state343 : FilteredScanState := ⟨[], [110, 78]⟩
theorem state343_checked : filteredBlockTailCheck 4 3 5 3 bank initial state343 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state344 : FilteredScanState := ⟨[111, 127], [111, 78]⟩
theorem state344_checked : filteredBlockTailCheck 4 3 5 3 bank initial state344 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state345 : FilteredScanState := ⟨[126, 127], [126, 78]⟩
theorem state345_checked : filteredBlockTailCheck 4 3 5 3 bank initial state345 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state346 : FilteredScanState := ⟨[127], [127, 78]⟩
theorem state346_checked : filteredBlockTailCheck 4 3 5 3 bank initial state346 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state347 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 79]⟩
theorem state347_checked : filteredBlockTailCheck 4 3 5 3 bank initial state347 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state348 : FilteredScanState := ⟨[110, 111], [94, 79]⟩
theorem state348_checked : filteredBlockTailCheck 4 3 5 3 bank initial state348 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state349 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 79]⟩
theorem state349_checked : filteredBlockTailCheck 4 3 5 3 bank initial state349 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state350 : FilteredScanState := ⟨[], [110, 79]⟩
theorem state350_checked : filteredBlockTailCheck 4 3 5 3 bank initial state350 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state351 : FilteredScanState := ⟨[111, 127], [111, 79]⟩
theorem state351_checked : filteredBlockTailCheck 4 3 5 3 bank initial state351 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state352 : FilteredScanState := ⟨[126, 127], [126, 79]⟩
theorem state352_checked : filteredBlockTailCheck 4 3 5 3 bank initial state352 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state353 : FilteredScanState := ⟨[127], [127, 79]⟩
theorem state353_checked : filteredBlockTailCheck 4 3 5 3 bank initial state353 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state354 : FilteredScanState := ⟨[], [110, 94]⟩
theorem state354_checked : filteredBlockTailCheck 4 3 5 3 bank initial state354 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state355 : FilteredScanState := ⟨[111], [111, 94]⟩
theorem state355_checked : filteredBlockTailCheck 4 3 5 3 bank initial state355 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state356 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 95]⟩
theorem state356_checked : filteredBlockTailCheck 4 3 5 3 bank initial state356 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state357 : FilteredScanState := ⟨[], [110, 95]⟩
theorem state357_checked : filteredBlockTailCheck 4 3 5 3 bank initial state357 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state358 : FilteredScanState := ⟨[111, 127], [111, 95]⟩
theorem state358_checked : filteredBlockTailCheck 4 3 5 3 bank initial state358 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state359 : FilteredScanState := ⟨[127], [127, 95]⟩
theorem state359_checked : filteredBlockTailCheck 4 3 5 3 bank initial state359 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state360 : FilteredScanState := ⟨[111, 127], [111, 111]⟩
theorem state360_checked : filteredBlockTailCheck 4 3 5 3 bank initial state360 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state361 : FilteredScanState := ⟨[127], [127, 111]⟩
theorem state361_checked : filteredBlockTailCheck 4 3 5 3 bank initial state361 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state362 : FilteredScanState := ⟨[126, 127], [126, 126]⟩
theorem state362_checked : filteredBlockTailCheck 4 3 5 3 bank initial state362 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state363 : FilteredScanState := ⟨[127], [127, 126]⟩
theorem state363_checked : filteredBlockTailCheck 4 3 5 3 bank initial state363 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state364 : FilteredScanState := ⟨[127], [127, 127]⟩
theorem state364_checked : filteredBlockTailCheck 4 3 5 3 bank initial state364 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

end Block039

end FiniteTopology.SortedLayerCatalogue.Shape435
