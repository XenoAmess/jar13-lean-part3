module

public import FiniteTopologySharpRise435GeometryBlock132Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block132

private def lowerCached : Rows := [0, 16, 112, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state150 : FilteredScanState := ⟨[79, 94, 95, 109, 110, 111, 126, 127], [79, 13]⟩
theorem state150_checked : filteredBlockTailCheck 4 3 5 3 bank initial state150 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state151 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 13]⟩
theorem state151_checked : filteredBlockTailCheck 4 3 5 3 bank initial state151 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state152 : FilteredScanState := ⟨[95, 109, 110, 111, 126, 127], [95, 13]⟩
theorem state152_checked : filteredBlockTailCheck 4 3 5 3 bank initial state152 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state153 : FilteredScanState := ⟨[108, 109, 110, 111, 126, 127], [108, 13]⟩
theorem state153_checked : filteredBlockTailCheck 4 3 5 3 bank initial state153 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state154 : FilteredScanState := ⟨[109, 110, 111, 126, 127], [109, 13]⟩
theorem state154_checked : filteredBlockTailCheck 4 3 5 3 bank initial state154 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state155 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 13]⟩
theorem state155_checked : filteredBlockTailCheck 4 3 5 3 bank initial state155 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state156 : FilteredScanState := ⟨[111, 126, 127], [111, 13]⟩
theorem state156_checked : filteredBlockTailCheck 4 3 5 3 bank initial state156 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state157 : FilteredScanState := ⟨[126, 127], [126, 13]⟩
theorem state157_checked : filteredBlockTailCheck 4 3 5 3 bank initial state157 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state158 : FilteredScanState := ⟨[127], [127, 13]⟩
theorem state158_checked : filteredBlockTailCheck 4 3 5 3 bank initial state158 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state159 : FilteredScanState := ⟨[14, 15, 31, 45, 46, 47, 62, 63, 77, 78, 79, 94, 95, 108, 109, 110, 111, 126, 127], [14, 14]⟩
theorem state159_checked : filteredBlockTailCheck 4 3 5 3 bank initial state159 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state160 : FilteredScanState := ⟨[15, 31, 45, 46, 47, 62, 63, 77, 78, 79, 94, 95, 108, 109, 110, 111, 126, 127], [15, 14]⟩
theorem state160_checked : filteredBlockTailCheck 4 3 5 3 bank initial state160 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state161 : FilteredScanState := ⟨[31, 45, 46, 47, 63, 77, 78, 79, 95, 108, 109, 110, 111, 127], [31, 14]⟩
theorem state161_checked : filteredBlockTailCheck 4 3 5 3 bank initial state161 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state162 : FilteredScanState := ⟨[45, 47, 63, 77, 78, 79, 94, 95, 109, 111, 127], [45, 14]⟩
theorem state162_checked : filteredBlockTailCheck 4 3 5 3 bank initial state162 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state163 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [46, 14]⟩
theorem state163_checked : filteredBlockTailCheck 4 3 5 3 bank initial state163 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state164 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 94, 95, 109, 110, 111, 126, 127], [47, 14]⟩
theorem state164_checked : filteredBlockTailCheck 4 3 5 3 bank initial state164 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state165 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 110, 111, 126, 127], [62, 14]⟩
theorem state165_checked : filteredBlockTailCheck 4 3 5 3 bank initial state165 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state166 : FilteredScanState := ⟨[63, 77, 78, 79, 95, 109, 110, 111, 126, 127], [63, 14]⟩
theorem state166_checked : filteredBlockTailCheck 4 3 5 3 bank initial state166 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state167 : FilteredScanState := ⟨[77, 79, 95, 109, 111, 127], [77, 14]⟩
theorem state167_checked : filteredBlockTailCheck 4 3 5 3 bank initial state167 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state168 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 14]⟩
theorem state168_checked : filteredBlockTailCheck 4 3 5 3 bank initial state168 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state169 : FilteredScanState := ⟨[79, 94, 95, 109, 110, 111, 126, 127], [79, 14]⟩
theorem state169_checked : filteredBlockTailCheck 4 3 5 3 bank initial state169 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state170 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 14]⟩
theorem state170_checked : filteredBlockTailCheck 4 3 5 3 bank initial state170 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state171 : FilteredScanState := ⟨[95, 109, 110, 111, 126, 127], [95, 14]⟩
theorem state171_checked : filteredBlockTailCheck 4 3 5 3 bank initial state171 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state172 : FilteredScanState := ⟨[108, 109, 110, 111, 126, 127], [108, 14]⟩
theorem state172_checked : filteredBlockTailCheck 4 3 5 3 bank initial state172 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state173 : FilteredScanState := ⟨[109, 110, 111, 126, 127], [109, 14]⟩
theorem state173_checked : filteredBlockTailCheck 4 3 5 3 bank initial state173 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state174 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 14]⟩
theorem state174_checked : filteredBlockTailCheck 4 3 5 3 bank initial state174 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state175 : FilteredScanState := ⟨[111, 126, 127], [111, 14]⟩
theorem state175_checked : filteredBlockTailCheck 4 3 5 3 bank initial state175 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state176 : FilteredScanState := ⟨[126, 127], [126, 14]⟩
theorem state176_checked : filteredBlockTailCheck 4 3 5 3 bank initial state176 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state177 : FilteredScanState := ⟨[127], [127, 14]⟩
theorem state177_checked : filteredBlockTailCheck 4 3 5 3 bank initial state177 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block132

end FiniteTopology.SortedLayerCatalogue.Shape435
