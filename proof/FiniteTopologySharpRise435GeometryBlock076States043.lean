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

def state461 : FilteredScanState := ⟨[124, 125, 126, 127], [124, 95]⟩
theorem state461_checked : filteredBlockTailCheck 4 3 5 3 bank initial state461 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state462 : FilteredScanState := ⟨[125, 126, 127], [125, 95]⟩
theorem state462_checked : filteredBlockTailCheck 4 3 5 3 bank initial state462 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state463 : FilteredScanState := ⟨[126, 127], [126, 95]⟩
theorem state463_checked : filteredBlockTailCheck 4 3 5 3 bank initial state463 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state464 : FilteredScanState := ⟨[127], [127, 95]⟩
theorem state464_checked : filteredBlockTailCheck 4 3 5 3 bank initial state464 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state465 : FilteredScanState := ⟨[108, 109, 110, 111, 124, 125, 126, 127], [108, 108]⟩
theorem state465_checked : filteredBlockTailCheck 4 3 5 3 bank initial state465 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state466 : FilteredScanState := ⟨[109, 110, 111, 124, 125, 126, 127], [109, 108]⟩
theorem state466_checked : filteredBlockTailCheck 4 3 5 3 bank initial state466 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state467 : FilteredScanState := ⟨[110, 111, 124, 125, 126, 127], [110, 108]⟩
theorem state467_checked : filteredBlockTailCheck 4 3 5 3 bank initial state467 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state468 : FilteredScanState := ⟨[111, 124, 125, 126, 127], [111, 108]⟩
theorem state468_checked : filteredBlockTailCheck 4 3 5 3 bank initial state468 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state469 : FilteredScanState := ⟨[124, 125, 126, 127], [124, 108]⟩
theorem state469_checked : filteredBlockTailCheck 4 3 5 3 bank initial state469 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state470 : FilteredScanState := ⟨[125, 126, 127], [125, 108]⟩
theorem state470_checked : filteredBlockTailCheck 4 3 5 3 bank initial state470 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state471 : FilteredScanState := ⟨[126, 127], [126, 108]⟩
theorem state471_checked : filteredBlockTailCheck 4 3 5 3 bank initial state471 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state472 : FilteredScanState := ⟨[127], [127, 108]⟩
theorem state472_checked : filteredBlockTailCheck 4 3 5 3 bank initial state472 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state473 : FilteredScanState := ⟨[109, 110, 111, 124, 125, 126, 127], [109, 109]⟩
theorem state473_checked : filteredBlockTailCheck 4 3 5 3 bank initial state473 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state474 : FilteredScanState := ⟨[110, 111, 124, 125, 126, 127], [110, 109]⟩
theorem state474_checked : filteredBlockTailCheck 4 3 5 3 bank initial state474 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state475 : FilteredScanState := ⟨[111, 124, 125, 126, 127], [111, 109]⟩
theorem state475_checked : filteredBlockTailCheck 4 3 5 3 bank initial state475 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state476 : FilteredScanState := ⟨[124, 125, 126, 127], [124, 109]⟩
theorem state476_checked : filteredBlockTailCheck 4 3 5 3 bank initial state476 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state477 : FilteredScanState := ⟨[125, 126, 127], [125, 109]⟩
theorem state477_checked : filteredBlockTailCheck 4 3 5 3 bank initial state477 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state478 : FilteredScanState := ⟨[126, 127], [126, 109]⟩
theorem state478_checked : filteredBlockTailCheck 4 3 5 3 bank initial state478 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state479 : FilteredScanState := ⟨[127], [127, 109]⟩
theorem state479_checked : filteredBlockTailCheck 4 3 5 3 bank initial state479 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state480 : FilteredScanState := ⟨[110, 111, 124, 125, 126, 127], [110, 110]⟩
theorem state480_checked : filteredBlockTailCheck 4 3 5 3 bank initial state480 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state481 : FilteredScanState := ⟨[111, 124, 125, 126, 127], [111, 110]⟩
theorem state481_checked : filteredBlockTailCheck 4 3 5 3 bank initial state481 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state482 : FilteredScanState := ⟨[124, 125, 126, 127], [124, 110]⟩
theorem state482_checked : filteredBlockTailCheck 4 3 5 3 bank initial state482 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state483 : FilteredScanState := ⟨[125, 126, 127], [125, 110]⟩
theorem state483_checked : filteredBlockTailCheck 4 3 5 3 bank initial state483 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state484 : FilteredScanState := ⟨[126, 127], [126, 110]⟩
theorem state484_checked : filteredBlockTailCheck 4 3 5 3 bank initial state484 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state485 : FilteredScanState := ⟨[127], [127, 110]⟩
theorem state485_checked : filteredBlockTailCheck 4 3 5 3 bank initial state485 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state486 : FilteredScanState := ⟨[111, 124, 125, 126, 127], [111, 111]⟩
theorem state486_checked : filteredBlockTailCheck 4 3 5 3 bank initial state486 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state487 : FilteredScanState := ⟨[124, 125, 126, 127], [124, 111]⟩
theorem state487_checked : filteredBlockTailCheck 4 3 5 3 bank initial state487 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state488 : FilteredScanState := ⟨[125, 126, 127], [125, 111]⟩
theorem state488_checked : filteredBlockTailCheck 4 3 5 3 bank initial state488 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state489 : FilteredScanState := ⟨[126, 127], [126, 111]⟩
theorem state489_checked : filteredBlockTailCheck 4 3 5 3 bank initial state489 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state490 : FilteredScanState := ⟨[127], [127, 111]⟩
theorem state490_checked : filteredBlockTailCheck 4 3 5 3 bank initial state490 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state491 : FilteredScanState := ⟨[124, 125, 126, 127], [124, 124]⟩
theorem state491_checked : filteredBlockTailCheck 4 3 5 3 bank initial state491 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state492 : FilteredScanState := ⟨[125, 126, 127], [125, 124]⟩
theorem state492_checked : filteredBlockTailCheck 4 3 5 3 bank initial state492 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state493 : FilteredScanState := ⟨[126, 127], [126, 124]⟩
theorem state493_checked : filteredBlockTailCheck 4 3 5 3 bank initial state493 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state494 : FilteredScanState := ⟨[127], [127, 124]⟩
theorem state494_checked : filteredBlockTailCheck 4 3 5 3 bank initial state494 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state495 : FilteredScanState := ⟨[125, 126, 127], [125, 125]⟩
theorem state495_checked : filteredBlockTailCheck 4 3 5 3 bank initial state495 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state496 : FilteredScanState := ⟨[126, 127], [126, 125]⟩
theorem state496_checked : filteredBlockTailCheck 4 3 5 3 bank initial state496 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state497 : FilteredScanState := ⟨[127], [127, 125]⟩
theorem state497_checked : filteredBlockTailCheck 4 3 5 3 bank initial state497 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state498 : FilteredScanState := ⟨[126, 127], [126, 126]⟩
theorem state498_checked : filteredBlockTailCheck 4 3 5 3 bank initial state498 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state499 : FilteredScanState := ⟨[127], [127, 126]⟩
theorem state499_checked : filteredBlockTailCheck 4 3 5 3 bank initial state499 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state500 : FilteredScanState := ⟨[127], [127, 127]⟩
theorem state500_checked : filteredBlockTailCheck 4 3 5 3 bank initial state500 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
