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

def state323 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 92, 93, 94, 95, 110, 111, 126, 127], [47, 46]⟩
theorem state323_checked : filteredBlockTailCheck 4 3 5 3 bank initial state323 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state324 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [62, 46]⟩
theorem state324_checked : filteredBlockTailCheck 4 3 5 3 bank initial state324 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state325 : FilteredScanState := ⟨[63, 77, 78, 79, 93, 94, 95, 110, 111, 126, 127], [63, 46]⟩
theorem state325_checked : filteredBlockTailCheck 4 3 5 3 bank initial state325 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state326 : FilteredScanState := ⟨[77, 79, 93, 95, 111, 127], [77, 46]⟩
theorem state326_checked : filteredBlockTailCheck 4 3 5 3 bank initial state326 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state327 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 46]⟩
theorem state327_checked : filteredBlockTailCheck 4 3 5 3 bank initial state327 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state328 : FilteredScanState := ⟨[79, 93, 94, 95, 110, 111, 126, 127], [79, 46]⟩
theorem state328_checked : filteredBlockTailCheck 4 3 5 3 bank initial state328 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state329 : FilteredScanState := ⟨[92, 93, 94, 95, 126, 127], [92, 46]⟩
theorem state329_checked : filteredBlockTailCheck 4 3 5 3 bank initial state329 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state330 : FilteredScanState := ⟨[93, 94, 95, 111, 126, 127], [93, 46]⟩
theorem state330_checked : filteredBlockTailCheck 4 3 5 3 bank initial state330 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state331 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 46]⟩
theorem state331_checked : filteredBlockTailCheck 4 3 5 3 bank initial state331 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state332 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 46]⟩
theorem state332_checked : filteredBlockTailCheck 4 3 5 3 bank initial state332 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state333 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 46]⟩
theorem state333_checked : filteredBlockTailCheck 4 3 5 3 bank initial state333 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state334 : FilteredScanState := ⟨[111, 126, 127], [111, 46]⟩
theorem state334_checked : filteredBlockTailCheck 4 3 5 3 bank initial state334 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state335 : FilteredScanState := ⟨[126, 127], [126, 46]⟩
theorem state335_checked : filteredBlockTailCheck 4 3 5 3 bank initial state335 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state336 : FilteredScanState := ⟨[127], [127, 46]⟩
theorem state336_checked : filteredBlockTailCheck 4 3 5 3 bank initial state336 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
