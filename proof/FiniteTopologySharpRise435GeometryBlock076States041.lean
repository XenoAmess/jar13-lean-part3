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

def state396 : FilteredScanState := ⟨[93, 94, 95, 109, 111, 124, 125, 126, 127], [93, 63]⟩
theorem state396_checked : filteredBlockTailCheck 4 3 5 3 bank initial state396 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state397 : FilteredScanState := ⟨[94, 95, 110, 111, 124, 125, 126, 127], [94, 63]⟩
theorem state397_checked : filteredBlockTailCheck 4 3 5 3 bank initial state397 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state398 : FilteredScanState := ⟨[95, 109, 110, 111, 124, 125, 126, 127], [95, 63]⟩
theorem state398_checked : filteredBlockTailCheck 4 3 5 3 bank initial state398 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state399 : FilteredScanState := ⟨[109, 110, 111, 124, 125, 126, 127], [109, 63]⟩
theorem state399_checked : filteredBlockTailCheck 4 3 5 3 bank initial state399 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state400 : FilteredScanState := ⟨[110, 111, 124, 125, 126, 127], [110, 63]⟩
theorem state400_checked : filteredBlockTailCheck 4 3 5 3 bank initial state400 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state401 : FilteredScanState := ⟨[111, 124, 125, 126, 127], [111, 63]⟩
theorem state401_checked : filteredBlockTailCheck 4 3 5 3 bank initial state401 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state402 : FilteredScanState := ⟨[124, 125, 126, 127], [124, 63]⟩
theorem state402_checked : filteredBlockTailCheck 4 3 5 3 bank initial state402 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state403 : FilteredScanState := ⟨[125, 126, 127], [125, 63]⟩
theorem state403_checked : filteredBlockTailCheck 4 3 5 3 bank initial state403 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state404 : FilteredScanState := ⟨[126, 127], [126, 63]⟩
theorem state404_checked : filteredBlockTailCheck 4 3 5 3 bank initial state404 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state405 : FilteredScanState := ⟨[127], [127, 63]⟩
theorem state405_checked : filteredBlockTailCheck 4 3 5 3 bank initial state405 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state406 : FilteredScanState := ⟨[77, 79, 93, 95, 109, 111, 125, 127], [77, 77]⟩
theorem state406_checked : filteredBlockTailCheck 4 3 5 3 bank initial state406 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state407 : FilteredScanState := ⟨[79, 93, 95, 109, 111, 125, 127], [79, 77]⟩
theorem state407_checked : filteredBlockTailCheck 4 3 5 3 bank initial state407 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state408 : FilteredScanState := ⟨[93, 95, 109, 111, 125, 127], [93, 77]⟩
theorem state408_checked : filteredBlockTailCheck 4 3 5 3 bank initial state408 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state409 : FilteredScanState := ⟨[95, 109, 111, 125, 127], [95, 77]⟩
theorem state409_checked : filteredBlockTailCheck 4 3 5 3 bank initial state409 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state410 : FilteredScanState := ⟨[109, 111, 125, 127], [109, 77]⟩
theorem state410_checked : filteredBlockTailCheck 4 3 5 3 bank initial state410 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state411 : FilteredScanState := ⟨[111, 125, 127], [111, 77]⟩
theorem state411_checked : filteredBlockTailCheck 4 3 5 3 bank initial state411 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state412 : FilteredScanState := ⟨[125, 127], [125, 77]⟩
theorem state412_checked : filteredBlockTailCheck 4 3 5 3 bank initial state412 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state413 : FilteredScanState := ⟨[127], [127, 77]⟩
theorem state413_checked : filteredBlockTailCheck 4 3 5 3 bank initial state413 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state414 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 78]⟩
theorem state414_checked : filteredBlockTailCheck 4 3 5 3 bank initial state414 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state415 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 78]⟩
theorem state415_checked : filteredBlockTailCheck 4 3 5 3 bank initial state415 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state416 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 78]⟩
theorem state416_checked : filteredBlockTailCheck 4 3 5 3 bank initial state416 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state417 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 78]⟩
theorem state417_checked : filteredBlockTailCheck 4 3 5 3 bank initial state417 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state418 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 78]⟩
theorem state418_checked : filteredBlockTailCheck 4 3 5 3 bank initial state418 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state419 : FilteredScanState := ⟨[111, 126, 127], [111, 78]⟩
theorem state419_checked : filteredBlockTailCheck 4 3 5 3 bank initial state419 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state420 : FilteredScanState := ⟨[126, 127], [126, 78]⟩
theorem state420_checked : filteredBlockTailCheck 4 3 5 3 bank initial state420 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state421 : FilteredScanState := ⟨[127], [127, 78]⟩
theorem state421_checked : filteredBlockTailCheck 4 3 5 3 bank initial state421 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state422 : FilteredScanState := ⟨[79, 93, 94, 95, 109, 110, 111, 125, 126, 127], [79, 79]⟩
theorem state422_checked : filteredBlockTailCheck 4 3 5 3 bank initial state422 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state423 : FilteredScanState := ⟨[93, 94, 95, 109, 111, 125, 126, 127], [93, 79]⟩
theorem state423_checked : filteredBlockTailCheck 4 3 5 3 bank initial state423 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state424 : FilteredScanState := ⟨[94, 95, 110, 111, 125, 126, 127], [94, 79]⟩
theorem state424_checked : filteredBlockTailCheck 4 3 5 3 bank initial state424 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
