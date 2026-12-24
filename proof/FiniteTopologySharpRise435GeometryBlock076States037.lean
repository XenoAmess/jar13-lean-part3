module

public import FiniteTopologySharpRise435GeometryBlock076Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block076

private def lowerCached : Rows := [0, 0, 112, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state340 : FilteredScanState := ⟨[63, 77, 78, 79, 93, 94, 95, 109, 110, 111, 125, 126, 127], [63, 47]⟩
theorem state340_checked : filteredBlockTailCheck 4 3 5 3 bank initial state340 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state341 : FilteredScanState := ⟨[77, 79, 93, 95, 109, 111, 125, 127], [77, 47]⟩
theorem state341_checked : filteredBlockTailCheck 4 3 5 3 bank initial state341 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state342 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 47]⟩
theorem state342_checked : filteredBlockTailCheck 4 3 5 3 bank initial state342 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state343 : FilteredScanState := ⟨[79, 93, 94, 95, 109, 110, 111, 125, 126, 127], [79, 47]⟩
theorem state343_checked : filteredBlockTailCheck 4 3 5 3 bank initial state343 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state344 : FilteredScanState := ⟨[92, 93, 94, 95, 125, 126, 127], [92, 47]⟩
theorem state344_checked : filteredBlockTailCheck 4 3 5 3 bank initial state344 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state345 : FilteredScanState := ⟨[93, 94, 95, 109, 111, 125, 126, 127], [93, 47]⟩
theorem state345_checked : filteredBlockTailCheck 4 3 5 3 bank initial state345 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state346 : FilteredScanState := ⟨[94, 95, 110, 111, 125, 126, 127], [94, 47]⟩
theorem state346_checked : filteredBlockTailCheck 4 3 5 3 bank initial state346 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state347 : FilteredScanState := ⟨[95, 109, 110, 111, 125, 126, 127], [95, 47]⟩
theorem state347_checked : filteredBlockTailCheck 4 3 5 3 bank initial state347 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state348 : FilteredScanState := ⟨[109, 110, 111, 125, 126, 127], [109, 47]⟩
theorem state348_checked : filteredBlockTailCheck 4 3 5 3 bank initial state348 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state349 : FilteredScanState := ⟨[110, 111, 125, 126, 127], [110, 47]⟩
theorem state349_checked : filteredBlockTailCheck 4 3 5 3 bank initial state349 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state350 : FilteredScanState := ⟨[111, 125, 126, 127], [111, 47]⟩
theorem state350_checked : filteredBlockTailCheck 4 3 5 3 bank initial state350 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state351 : FilteredScanState := ⟨[125, 126, 127], [125, 47]⟩
theorem state351_checked : filteredBlockTailCheck 4 3 5 3 bank initial state351 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state352 : FilteredScanState := ⟨[126, 127], [126, 47]⟩
theorem state352_checked : filteredBlockTailCheck 4 3 5 3 bank initial state352 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state353 : FilteredScanState := ⟨[127], [127, 47]⟩
theorem state353_checked : filteredBlockTailCheck 4 3 5 3 bank initial state353 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state354 : FilteredScanState := ⟨[60, 61, 62, 63, 77, 78, 79, 124, 125, 126, 127], [60, 60]⟩
theorem state354_checked : filteredBlockTailCheck 4 3 5 3 bank initial state354 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
