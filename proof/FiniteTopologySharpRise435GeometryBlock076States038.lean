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

def state355 : FilteredScanState := ⟨[61, 62, 63, 77, 78, 79, 124, 125, 126, 127], [61, 60]⟩
theorem state355_checked : filteredBlockTailCheck 4 3 5 3 bank initial state355 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state356 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 124, 125, 126, 127], [62, 60]⟩
theorem state356_checked : filteredBlockTailCheck 4 3 5 3 bank initial state356 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state357 : FilteredScanState := ⟨[63, 77, 78, 79, 124, 125, 126, 127], [63, 60]⟩
theorem state357_checked : filteredBlockTailCheck 4 3 5 3 bank initial state357 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state358 : FilteredScanState := ⟨[77, 79, 125, 127], [77, 60]⟩
theorem state358_checked : filteredBlockTailCheck 4 3 5 3 bank initial state358 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state359 : FilteredScanState := ⟨[78, 79, 126, 127], [78, 60]⟩
theorem state359_checked : filteredBlockTailCheck 4 3 5 3 bank initial state359 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state360 : FilteredScanState := ⟨[79, 125, 126, 127], [79, 60]⟩
theorem state360_checked : filteredBlockTailCheck 4 3 5 3 bank initial state360 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state361 : FilteredScanState := ⟨[124, 125, 126, 127], [124, 60]⟩
theorem state361_checked : filteredBlockTailCheck 4 3 5 3 bank initial state361 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state362 : FilteredScanState := ⟨[125, 126, 127], [125, 60]⟩
theorem state362_checked : filteredBlockTailCheck 4 3 5 3 bank initial state362 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state363 : FilteredScanState := ⟨[126, 127], [126, 60]⟩
theorem state363_checked : filteredBlockTailCheck 4 3 5 3 bank initial state363 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state364 : FilteredScanState := ⟨[127], [127, 60]⟩
theorem state364_checked : filteredBlockTailCheck 4 3 5 3 bank initial state364 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state365 : FilteredScanState := ⟨[61, 62, 63, 77, 78, 79, 93, 95, 109, 111, 124, 125, 126, 127], [61, 61]⟩
theorem state365_checked : filteredBlockTailCheck 4 3 5 3 bank initial state365 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state366 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 95, 111, 124, 125, 126, 127], [62, 61]⟩
theorem state366_checked : filteredBlockTailCheck 4 3 5 3 bank initial state366 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state367 : FilteredScanState := ⟨[63, 77, 78, 79, 93, 95, 109, 111, 124, 125, 126, 127], [63, 61]⟩
theorem state367_checked : filteredBlockTailCheck 4 3 5 3 bank initial state367 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state368 : FilteredScanState := ⟨[77, 79, 93, 95, 109, 111, 125, 127], [77, 61]⟩
theorem state368_checked : filteredBlockTailCheck 4 3 5 3 bank initial state368 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state369 : FilteredScanState := ⟨[78, 79, 95, 111, 126, 127], [78, 61]⟩
theorem state369_checked : filteredBlockTailCheck 4 3 5 3 bank initial state369 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
