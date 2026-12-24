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

def state425 : FilteredScanState := ⟨[95, 109, 110, 111, 125, 126, 127], [95, 79]⟩
theorem state425_checked : filteredBlockTailCheck 4 3 5 3 bank initial state425 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state426 : FilteredScanState := ⟨[109, 110, 111, 125, 126, 127], [109, 79]⟩
theorem state426_checked : filteredBlockTailCheck 4 3 5 3 bank initial state426 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state427 : FilteredScanState := ⟨[110, 111, 125, 126, 127], [110, 79]⟩
theorem state427_checked : filteredBlockTailCheck 4 3 5 3 bank initial state427 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state428 : FilteredScanState := ⟨[111, 125, 126, 127], [111, 79]⟩
theorem state428_checked : filteredBlockTailCheck 4 3 5 3 bank initial state428 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state429 : FilteredScanState := ⟨[125, 126, 127], [125, 79]⟩
theorem state429_checked : filteredBlockTailCheck 4 3 5 3 bank initial state429 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state430 : FilteredScanState := ⟨[126, 127], [126, 79]⟩
theorem state430_checked : filteredBlockTailCheck 4 3 5 3 bank initial state430 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state431 : FilteredScanState := ⟨[127], [127, 79]⟩
theorem state431_checked : filteredBlockTailCheck 4 3 5 3 bank initial state431 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state432 : FilteredScanState := ⟨[92, 93, 94, 95, 124, 125, 126, 127], [92, 92]⟩
theorem state432_checked : filteredBlockTailCheck 4 3 5 3 bank initial state432 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state433 : FilteredScanState := ⟨[93, 94, 95, 124, 125, 126, 127], [93, 92]⟩
theorem state433_checked : filteredBlockTailCheck 4 3 5 3 bank initial state433 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state434 : FilteredScanState := ⟨[94, 95, 124, 125, 126, 127], [94, 92]⟩
theorem state434_checked : filteredBlockTailCheck 4 3 5 3 bank initial state434 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state435 : FilteredScanState := ⟨[95, 124, 125, 126, 127], [95, 92]⟩
theorem state435_checked : filteredBlockTailCheck 4 3 5 3 bank initial state435 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state436 : FilteredScanState := ⟨[124, 125, 126, 127], [124, 92]⟩
theorem state436_checked : filteredBlockTailCheck 4 3 5 3 bank initial state436 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state437 : FilteredScanState := ⟨[125, 126, 127], [125, 92]⟩
theorem state437_checked : filteredBlockTailCheck 4 3 5 3 bank initial state437 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state438 : FilteredScanState := ⟨[126, 127], [126, 92]⟩
theorem state438_checked : filteredBlockTailCheck 4 3 5 3 bank initial state438 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state439 : FilteredScanState := ⟨[127], [127, 92]⟩
theorem state439_checked : filteredBlockTailCheck 4 3 5 3 bank initial state439 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state440 : FilteredScanState := ⟨[93, 94, 95, 109, 111, 124, 125, 126, 127], [93, 93]⟩
theorem state440_checked : filteredBlockTailCheck 4 3 5 3 bank initial state440 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state441 : FilteredScanState := ⟨[94, 95, 111, 124, 125, 126, 127], [94, 93]⟩
theorem state441_checked : filteredBlockTailCheck 4 3 5 3 bank initial state441 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state442 : FilteredScanState := ⟨[95, 109, 111, 124, 125, 126, 127], [95, 93]⟩
theorem state442_checked : filteredBlockTailCheck 4 3 5 3 bank initial state442 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state443 : FilteredScanState := ⟨[109, 111, 124, 125, 126, 127], [109, 93]⟩
theorem state443_checked : filteredBlockTailCheck 4 3 5 3 bank initial state443 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state444 : FilteredScanState := ⟨[111, 124, 125, 126, 127], [111, 93]⟩
theorem state444_checked : filteredBlockTailCheck 4 3 5 3 bank initial state444 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state445 : FilteredScanState := ⟨[124, 125, 126, 127], [124, 93]⟩
theorem state445_checked : filteredBlockTailCheck 4 3 5 3 bank initial state445 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state446 : FilteredScanState := ⟨[125, 126, 127], [125, 93]⟩
theorem state446_checked : filteredBlockTailCheck 4 3 5 3 bank initial state446 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state447 : FilteredScanState := ⟨[126, 127], [126, 93]⟩
theorem state447_checked : filteredBlockTailCheck 4 3 5 3 bank initial state447 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state448 : FilteredScanState := ⟨[127], [127, 93]⟩
theorem state448_checked : filteredBlockTailCheck 4 3 5 3 bank initial state448 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state449 : FilteredScanState := ⟨[94, 95, 110, 111, 124, 125, 126, 127], [94, 94]⟩
theorem state449_checked : filteredBlockTailCheck 4 3 5 3 bank initial state449 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state450 : FilteredScanState := ⟨[95, 110, 111, 124, 125, 126, 127], [95, 94]⟩
theorem state450_checked : filteredBlockTailCheck 4 3 5 3 bank initial state450 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state451 : FilteredScanState := ⟨[110, 111, 124, 125, 126, 127], [110, 94]⟩
theorem state451_checked : filteredBlockTailCheck 4 3 5 3 bank initial state451 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state452 : FilteredScanState := ⟨[111, 124, 125, 126, 127], [111, 94]⟩
theorem state452_checked : filteredBlockTailCheck 4 3 5 3 bank initial state452 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state453 : FilteredScanState := ⟨[124, 125, 126, 127], [124, 94]⟩
theorem state453_checked : filteredBlockTailCheck 4 3 5 3 bank initial state453 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state454 : FilteredScanState := ⟨[125, 126, 127], [125, 94]⟩
theorem state454_checked : filteredBlockTailCheck 4 3 5 3 bank initial state454 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state455 : FilteredScanState := ⟨[126, 127], [126, 94]⟩
theorem state455_checked : filteredBlockTailCheck 4 3 5 3 bank initial state455 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state456 : FilteredScanState := ⟨[127], [127, 94]⟩
theorem state456_checked : filteredBlockTailCheck 4 3 5 3 bank initial state456 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state457 : FilteredScanState := ⟨[95, 109, 110, 111, 124, 125, 126, 127], [95, 95]⟩
theorem state457_checked : filteredBlockTailCheck 4 3 5 3 bank initial state457 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state458 : FilteredScanState := ⟨[109, 110, 111, 124, 125, 126, 127], [109, 95]⟩
theorem state458_checked : filteredBlockTailCheck 4 3 5 3 bank initial state458 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state459 : FilteredScanState := ⟨[110, 111, 124, 125, 126, 127], [110, 95]⟩
theorem state459_checked : filteredBlockTailCheck 4 3 5 3 bank initial state459 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state460 : FilteredScanState := ⟨[111, 124, 125, 126, 127], [111, 95]⟩
theorem state460_checked : filteredBlockTailCheck 4 3 5 3 bank initial state460 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
