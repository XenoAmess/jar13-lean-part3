module

public import FiniteTopologySharpRise435GeometryBlock041Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block041

private def lowerCached : Rows := [0, 16, 96, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state338 : FilteredScanState := ⟨[111], [111, 94]⟩
theorem state338_checked : filteredBlockTailCheck 4 3 5 3 bank initial state338 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state339 : FilteredScanState := ⟨[95, 109, 110, 111, 127], [95, 95]⟩
theorem state339_checked : filteredBlockTailCheck 4 3 5 3 bank initial state339 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state340 : FilteredScanState := ⟨[109, 110, 111, 127], [109, 95]⟩
theorem state340_checked : filteredBlockTailCheck 4 3 5 3 bank initial state340 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state341 : FilteredScanState := ⟨[110, 111, 127], [110, 95]⟩
theorem state341_checked : filteredBlockTailCheck 4 3 5 3 bank initial state341 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state342 : FilteredScanState := ⟨[111, 127], [111, 95]⟩
theorem state342_checked : filteredBlockTailCheck 4 3 5 3 bank initial state342 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state343 : FilteredScanState := ⟨[127], [127, 95]⟩
theorem state343_checked : filteredBlockTailCheck 4 3 5 3 bank initial state343 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state344 : FilteredScanState := ⟨[108, 109, 110, 111, 126, 127], [108, 108]⟩
theorem state344_checked : filteredBlockTailCheck 4 3 5 3 bank initial state344 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state345 : FilteredScanState := ⟨[109, 110, 111, 126, 127], [109, 108]⟩
theorem state345_checked : filteredBlockTailCheck 4 3 5 3 bank initial state345 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state346 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 108]⟩
theorem state346_checked : filteredBlockTailCheck 4 3 5 3 bank initial state346 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state347 : FilteredScanState := ⟨[111, 126, 127], [111, 108]⟩
theorem state347_checked : filteredBlockTailCheck 4 3 5 3 bank initial state347 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state348 : FilteredScanState := ⟨[126, 127], [126, 108]⟩
theorem state348_checked : filteredBlockTailCheck 4 3 5 3 bank initial state348 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state349 : FilteredScanState := ⟨[127], [127, 108]⟩
theorem state349_checked : filteredBlockTailCheck 4 3 5 3 bank initial state349 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state350 : FilteredScanState := ⟨[109, 110, 111, 126, 127], [109, 109]⟩
theorem state350_checked : filteredBlockTailCheck 4 3 5 3 bank initial state350 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state351 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 109]⟩
theorem state351_checked : filteredBlockTailCheck 4 3 5 3 bank initial state351 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state352 : FilteredScanState := ⟨[111, 126, 127], [111, 109]⟩
theorem state352_checked : filteredBlockTailCheck 4 3 5 3 bank initial state352 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state353 : FilteredScanState := ⟨[126, 127], [126, 109]⟩
theorem state353_checked : filteredBlockTailCheck 4 3 5 3 bank initial state353 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state354 : FilteredScanState := ⟨[127], [127, 109]⟩
theorem state354_checked : filteredBlockTailCheck 4 3 5 3 bank initial state354 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state355 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 110]⟩
theorem state355_checked : filteredBlockTailCheck 4 3 5 3 bank initial state355 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state356 : FilteredScanState := ⟨[111, 126, 127], [111, 110]⟩
theorem state356_checked : filteredBlockTailCheck 4 3 5 3 bank initial state356 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state357 : FilteredScanState := ⟨[126, 127], [126, 110]⟩
theorem state357_checked : filteredBlockTailCheck 4 3 5 3 bank initial state357 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state358 : FilteredScanState := ⟨[127], [127, 110]⟩
theorem state358_checked : filteredBlockTailCheck 4 3 5 3 bank initial state358 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state359 : FilteredScanState := ⟨[111, 126, 127], [111, 111]⟩
theorem state359_checked : filteredBlockTailCheck 4 3 5 3 bank initial state359 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state360 : FilteredScanState := ⟨[126, 127], [126, 111]⟩
theorem state360_checked : filteredBlockTailCheck 4 3 5 3 bank initial state360 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state361 : FilteredScanState := ⟨[127], [127, 111]⟩
theorem state361_checked : filteredBlockTailCheck 4 3 5 3 bank initial state361 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state362 : FilteredScanState := ⟨[126, 127], [126, 126]⟩
theorem state362_checked : filteredBlockTailCheck 4 3 5 3 bank initial state362 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state363 : FilteredScanState := ⟨[127], [127, 126]⟩
theorem state363_checked : filteredBlockTailCheck 4 3 5 3 bank initial state363 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state364 : FilteredScanState := ⟨[127], [127, 127]⟩
theorem state364_checked : filteredBlockTailCheck 4 3 5 3 bank initial state364 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block041

end FiniteTopology.SortedLayerCatalogue.Shape435
