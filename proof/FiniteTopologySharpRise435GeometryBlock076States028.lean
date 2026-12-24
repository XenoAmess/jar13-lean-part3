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

def state251 : FilteredScanState := ⟨[29, 31, 45, 46, 47, 61, 63, 77, 78, 79, 93, 95, 108, 109, 110, 111, 125, 127], [29, 29]⟩
theorem state251_checked : filteredBlockTailCheck 4 3 5 3 bank initial state251 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state252 : FilteredScanState := ⟨[31, 45, 46, 47, 61, 63, 77, 78, 79, 93, 95, 108, 109, 110, 111, 125, 127], [31, 29]⟩
theorem state252_checked : filteredBlockTailCheck 4 3 5 3 bank initial state252 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state253 : FilteredScanState := ⟨[45, 47, 61, 63, 77, 78, 79, 93, 95, 109, 111, 125, 127], [45, 29]⟩
theorem state253_checked : filteredBlockTailCheck 4 3 5 3 bank initial state253 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state254 : FilteredScanState := ⟨[46, 47, 63, 77, 78, 79, 93, 95, 110, 111, 127], [46, 29]⟩
theorem state254_checked : filteredBlockTailCheck 4 3 5 3 bank initial state254 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state255 : FilteredScanState := ⟨[47, 61, 63, 77, 78, 79, 93, 95, 109, 110, 111, 125, 127], [47, 29]⟩
theorem state255_checked : filteredBlockTailCheck 4 3 5 3 bank initial state255 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
