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

def state370 : FilteredScanState := ⟨[79, 93, 95, 109, 111, 125, 126, 127], [79, 61]⟩
theorem state370_checked : filteredBlockTailCheck 4 3 5 3 bank initial state370 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state371 : FilteredScanState := ⟨[93, 95, 109, 111, 124, 125, 126, 127], [93, 61]⟩
theorem state371_checked : filteredBlockTailCheck 4 3 5 3 bank initial state371 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state372 : FilteredScanState := ⟨[95, 109, 111, 124, 125, 126, 127], [95, 61]⟩
theorem state372_checked : filteredBlockTailCheck 4 3 5 3 bank initial state372 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state373 : FilteredScanState := ⟨[109, 111, 124, 125, 126, 127], [109, 61]⟩
theorem state373_checked : filteredBlockTailCheck 4 3 5 3 bank initial state373 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state374 : FilteredScanState := ⟨[111, 124, 125, 126, 127], [111, 61]⟩
theorem state374_checked : filteredBlockTailCheck 4 3 5 3 bank initial state374 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state375 : FilteredScanState := ⟨[124, 125, 126, 127], [124, 61]⟩
theorem state375_checked : filteredBlockTailCheck 4 3 5 3 bank initial state375 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state376 : FilteredScanState := ⟨[125, 126, 127], [125, 61]⟩
theorem state376_checked : filteredBlockTailCheck 4 3 5 3 bank initial state376 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state377 : FilteredScanState := ⟨[126, 127], [126, 61]⟩
theorem state377_checked : filteredBlockTailCheck 4 3 5 3 bank initial state377 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state378 : FilteredScanState := ⟨[127], [127, 61]⟩
theorem state378_checked : filteredBlockTailCheck 4 3 5 3 bank initial state378 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state379 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 110, 111, 124, 125, 126, 127], [62, 62]⟩
theorem state379_checked : filteredBlockTailCheck 4 3 5 3 bank initial state379 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state380 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 124, 125, 126, 127], [63, 62]⟩
theorem state380_checked : filteredBlockTailCheck 4 3 5 3 bank initial state380 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state381 : FilteredScanState := ⟨[77, 79, 95, 111, 125, 127], [77, 62]⟩
theorem state381_checked : filteredBlockTailCheck 4 3 5 3 bank initial state381 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state382 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 62]⟩
theorem state382_checked : filteredBlockTailCheck 4 3 5 3 bank initial state382 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state383 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 125, 126, 127], [79, 62]⟩
theorem state383_checked : filteredBlockTailCheck 4 3 5 3 bank initial state383 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
