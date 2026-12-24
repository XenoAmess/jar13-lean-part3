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

def state161 : FilteredScanState := ⟨[95, 109, 110, 111, 124, 125, 126, 127], [95, 12]⟩
theorem state161_checked : filteredBlockTailCheck 4 3 5 3 bank initial state161 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state162 : FilteredScanState := ⟨[108, 109, 110, 111, 124, 125, 126, 127], [108, 12]⟩
theorem state162_checked : filteredBlockTailCheck 4 3 5 3 bank initial state162 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state163 : FilteredScanState := ⟨[109, 110, 111, 124, 125, 126, 127], [109, 12]⟩
theorem state163_checked : filteredBlockTailCheck 4 3 5 3 bank initial state163 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state164 : FilteredScanState := ⟨[110, 111, 124, 125, 126, 127], [110, 12]⟩
theorem state164_checked : filteredBlockTailCheck 4 3 5 3 bank initial state164 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state165 : FilteredScanState := ⟨[111, 124, 125, 126, 127], [111, 12]⟩
theorem state165_checked : filteredBlockTailCheck 4 3 5 3 bank initial state165 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state166 : FilteredScanState := ⟨[124, 125, 126, 127], [124, 12]⟩
theorem state166_checked : filteredBlockTailCheck 4 3 5 3 bank initial state166 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state167 : FilteredScanState := ⟨[125, 126, 127], [125, 12]⟩
theorem state167_checked : filteredBlockTailCheck 4 3 5 3 bank initial state167 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state168 : FilteredScanState := ⟨[126, 127], [126, 12]⟩
theorem state168_checked : filteredBlockTailCheck 4 3 5 3 bank initial state168 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state169 : FilteredScanState := ⟨[127], [127, 12]⟩
theorem state169_checked : filteredBlockTailCheck 4 3 5 3 bank initial state169 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state170 : FilteredScanState := ⟨[13, 14, 15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63, 77, 78, 79, 92, 93, 94, 95, 108, 109, 110, 111, 124, 125, 126, 127], [13, 13]⟩
theorem state170_checked : filteredBlockTailCheck 4 3 5 3 bank initial state170 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state171 : FilteredScanState := ⟨[14, 15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63, 77, 78, 79, 92, 93, 94, 95, 108, 109, 110, 111, 124, 125, 126, 127], [14, 13]⟩
theorem state171_checked : filteredBlockTailCheck 4 3 5 3 bank initial state171 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
