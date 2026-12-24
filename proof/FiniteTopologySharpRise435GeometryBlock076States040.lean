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

def state384 : FilteredScanState := ⟨[94, 95, 110, 111, 124, 125, 126, 127], [94, 62]⟩
theorem state384_checked : filteredBlockTailCheck 4 3 5 3 bank initial state384 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state385 : FilteredScanState := ⟨[95, 110, 111, 124, 125, 126, 127], [95, 62]⟩
theorem state385_checked : filteredBlockTailCheck 4 3 5 3 bank initial state385 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state386 : FilteredScanState := ⟨[110, 111, 124, 125, 126, 127], [110, 62]⟩
theorem state386_checked : filteredBlockTailCheck 4 3 5 3 bank initial state386 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state387 : FilteredScanState := ⟨[111, 124, 125, 126, 127], [111, 62]⟩
theorem state387_checked : filteredBlockTailCheck 4 3 5 3 bank initial state387 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state388 : FilteredScanState := ⟨[124, 125, 126, 127], [124, 62]⟩
theorem state388_checked : filteredBlockTailCheck 4 3 5 3 bank initial state388 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state389 : FilteredScanState := ⟨[125, 126, 127], [125, 62]⟩
theorem state389_checked : filteredBlockTailCheck 4 3 5 3 bank initial state389 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state390 : FilteredScanState := ⟨[126, 127], [126, 62]⟩
theorem state390_checked : filteredBlockTailCheck 4 3 5 3 bank initial state390 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state391 : FilteredScanState := ⟨[127], [127, 62]⟩
theorem state391_checked : filteredBlockTailCheck 4 3 5 3 bank initial state391 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state392 : FilteredScanState := ⟨[63, 77, 78, 79, 93, 94, 95, 109, 110, 111, 124, 125, 126, 127], [63, 63]⟩
theorem state392_checked : filteredBlockTailCheck 4 3 5 3 bank initial state392 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state393 : FilteredScanState := ⟨[77, 79, 93, 95, 109, 111, 125, 127], [77, 63]⟩
theorem state393_checked : filteredBlockTailCheck 4 3 5 3 bank initial state393 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state394 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 63]⟩
theorem state394_checked : filteredBlockTailCheck 4 3 5 3 bank initial state394 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state395 : FilteredScanState := ⟨[79, 93, 94, 95, 109, 110, 111, 125, 126, 127], [79, 63]⟩
theorem state395_checked : filteredBlockTailCheck 4 3 5 3 bank initial state395 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
