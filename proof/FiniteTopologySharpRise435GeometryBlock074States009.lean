module

public import FiniteTopologySharpRise435GeometryBlock074Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block074

private def lowerCached : Rows := [0, 32, 80, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state232 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 127], [63, 30]⟩
theorem state232_checked : filteredBlockTailCheck 4 3 5 3 bank initial state232 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state233 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 30]⟩
theorem state233_checked : filteredBlockTailCheck 4 3 5 3 bank initial state233 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state234 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 30]⟩
theorem state234_checked : filteredBlockTailCheck 4 3 5 3 bank initial state234 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state235 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 30]⟩
theorem state235_checked : filteredBlockTailCheck 4 3 5 3 bank initial state235 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state236 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 30]⟩
theorem state236_checked : filteredBlockTailCheck 4 3 5 3 bank initial state236 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state237 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 30]⟩
theorem state237_checked : filteredBlockTailCheck 4 3 5 3 bank initial state237 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state238 : FilteredScanState := ⟨[], [110, 30]⟩
theorem state238_checked : filteredBlockTailCheck 4 3 5 3 bank initial state238 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state239 : FilteredScanState := ⟨[111, 127], [111, 30]⟩
theorem state239_checked : filteredBlockTailCheck 4 3 5 3 bank initial state239 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state240 : FilteredScanState := ⟨[126, 127], [126, 30]⟩
theorem state240_checked : filteredBlockTailCheck 4 3 5 3 bank initial state240 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state241 : FilteredScanState := ⟨[127], [127, 30]⟩
theorem state241_checked : filteredBlockTailCheck 4 3 5 3 bank initial state241 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state242 : FilteredScanState := ⟨[31, 43, 46, 47, 62, 63, 77, 78, 79, 93, 94, 95, 110, 111, 126, 127], [31, 31]⟩
theorem state242_checked : filteredBlockTailCheck 4 3 5 3 bank initial state242 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state243 : FilteredScanState := ⟨[43, 47, 63, 77, 78, 79, 93, 94, 95, 111, 127], [43, 31]⟩
theorem state243_checked : filteredBlockTailCheck 4 3 5 3 bank initial state243 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state244 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 93, 94, 95, 110, 111, 126, 127], [46, 31]⟩
theorem state244_checked : filteredBlockTailCheck 4 3 5 3 bank initial state244 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state245 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 93, 94, 95, 110, 111, 126, 127], [47, 31]⟩
theorem state245_checked : filteredBlockTailCheck 4 3 5 3 bank initial state245 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state246 : FilteredScanState := ⟨[77, 78, 79, 94, 95, 110, 111], [62, 31]⟩
theorem state246_checked : filteredBlockTailCheck 4 3 5 3 bank initial state246 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state247 : FilteredScanState := ⟨[63, 77, 78, 79, 93, 94, 95, 110, 111, 127], [63, 31]⟩
theorem state247_checked : filteredBlockTailCheck 4 3 5 3 bank initial state247 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state248 : FilteredScanState := ⟨[77, 79, 93, 95, 111, 127], [77, 31]⟩
theorem state248_checked : filteredBlockTailCheck 4 3 5 3 bank initial state248 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block074

end FiniteTopology.SortedLayerCatalogue.Shape435
