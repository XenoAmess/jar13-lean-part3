module

public import FiniteTopologySharpRise435GeometryBlock133Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block133

private def lowerCached : Rows := [0, 80, 112, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state141 : FilteredScanState := ⟨[45, 47, 63, 79, 94, 95, 111, 127], [45, 14]⟩
theorem state141_checked : filteredBlockTailCheck 4 3 5 3 bank initial state141 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state142 : FilteredScanState := ⟨[46, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [46, 14]⟩
theorem state142_checked : filteredBlockTailCheck 4 3 5 3 bank initial state142 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state143 : FilteredScanState := ⟨[47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [47, 14]⟩
theorem state143_checked : filteredBlockTailCheck 4 3 5 3 bank initial state143 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state144 : FilteredScanState := ⟨[62, 63, 79, 110, 111, 126, 127], [62, 14]⟩
theorem state144_checked : filteredBlockTailCheck 4 3 5 3 bank initial state144 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state145 : FilteredScanState := ⟨[63, 79, 95, 110, 111, 126, 127], [63, 14]⟩
theorem state145_checked : filteredBlockTailCheck 4 3 5 3 bank initial state145 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state146 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 14]⟩
theorem state146_checked : filteredBlockTailCheck 4 3 5 3 bank initial state146 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state147 : FilteredScanState := ⟨[94, 95, 126, 127], [94, 14]⟩
theorem state147_checked : filteredBlockTailCheck 4 3 5 3 bank initial state147 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state148 : FilteredScanState := ⟨[95, 111, 126, 127], [95, 14]⟩
theorem state148_checked : filteredBlockTailCheck 4 3 5 3 bank initial state148 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state149 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 14]⟩
theorem state149_checked : filteredBlockTailCheck 4 3 5 3 bank initial state149 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state150 : FilteredScanState := ⟨[111, 126, 127], [111, 14]⟩
theorem state150_checked : filteredBlockTailCheck 4 3 5 3 bank initial state150 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state151 : FilteredScanState := ⟨[126, 127], [126, 14]⟩
theorem state151_checked : filteredBlockTailCheck 4 3 5 3 bank initial state151 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state152 : FilteredScanState := ⟨[127], [127, 14]⟩
theorem state152_checked : filteredBlockTailCheck 4 3 5 3 bank initial state152 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state153 : FilteredScanState := ⟨[15, 31, 45, 46, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [15, 15]⟩
theorem state153_checked : filteredBlockTailCheck 4 3 5 3 bank initial state153 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state154 : FilteredScanState := ⟨[31, 45, 46, 47, 63, 79, 95, 110, 111, 127], [31, 15]⟩
theorem state154_checked : filteredBlockTailCheck 4 3 5 3 bank initial state154 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state155 : FilteredScanState := ⟨[45, 47, 63, 79, 94, 95, 111, 127], [45, 15]⟩
theorem state155_checked : filteredBlockTailCheck 4 3 5 3 bank initial state155 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state156 : FilteredScanState := ⟨[46, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [46, 15]⟩
theorem state156_checked : filteredBlockTailCheck 4 3 5 3 bank initial state156 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state157 : FilteredScanState := ⟨[47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [47, 15]⟩
theorem state157_checked : filteredBlockTailCheck 4 3 5 3 bank initial state157 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state158 : FilteredScanState := ⟨[62, 63, 79, 110, 111, 126, 127], [62, 15]⟩
theorem state158_checked : filteredBlockTailCheck 4 3 5 3 bank initial state158 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state159 : FilteredScanState := ⟨[63, 79, 95, 110, 111, 126, 127], [63, 15]⟩
theorem state159_checked : filteredBlockTailCheck 4 3 5 3 bank initial state159 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state160 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 15]⟩
theorem state160_checked : filteredBlockTailCheck 4 3 5 3 bank initial state160 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state161 : FilteredScanState := ⟨[94, 95, 126, 127], [94, 15]⟩
theorem state161_checked : filteredBlockTailCheck 4 3 5 3 bank initial state161 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state162 : FilteredScanState := ⟨[95, 111, 126, 127], [95, 15]⟩
theorem state162_checked : filteredBlockTailCheck 4 3 5 3 bank initial state162 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state163 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 15]⟩
theorem state163_checked : filteredBlockTailCheck 4 3 5 3 bank initial state163 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state164 : FilteredScanState := ⟨[111, 126, 127], [111, 15]⟩
theorem state164_checked : filteredBlockTailCheck 4 3 5 3 bank initial state164 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state165 : FilteredScanState := ⟨[126, 127], [126, 15]⟩
theorem state165_checked : filteredBlockTailCheck 4 3 5 3 bank initial state165 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state166 : FilteredScanState := ⟨[127], [127, 15]⟩
theorem state166_checked : filteredBlockTailCheck 4 3 5 3 bank initial state166 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state167 : FilteredScanState := ⟨[31, 45, 46, 47, 63, 79, 95, 110, 111, 127], [31, 31]⟩
theorem state167_checked : filteredBlockTailCheck 4 3 5 3 bank initial state167 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state168 : FilteredScanState := ⟨[45, 47, 63, 79, 95, 111, 127], [45, 31]⟩
theorem state168_checked : filteredBlockTailCheck 4 3 5 3 bank initial state168 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state169 : FilteredScanState := ⟨[46, 47, 63, 79, 95, 110, 111, 127], [46, 31]⟩
theorem state169_checked : filteredBlockTailCheck 4 3 5 3 bank initial state169 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state170 : FilteredScanState := ⟨[47, 63, 79, 95, 110, 111, 127], [47, 31]⟩
theorem state170_checked : filteredBlockTailCheck 4 3 5 3 bank initial state170 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state171 : FilteredScanState := ⟨[63, 79, 95, 110, 111, 127], [63, 31]⟩
theorem state171_checked : filteredBlockTailCheck 4 3 5 3 bank initial state171 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state172 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 31]⟩
theorem state172_checked : filteredBlockTailCheck 4 3 5 3 bank initial state172 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state173 : FilteredScanState := ⟨[95, 111, 127], [95, 31]⟩
theorem state173_checked : filteredBlockTailCheck 4 3 5 3 bank initial state173 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state174 : FilteredScanState := ⟨[110, 111, 127], [110, 31]⟩
theorem state174_checked : filteredBlockTailCheck 4 3 5 3 bank initial state174 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state175 : FilteredScanState := ⟨[111, 127], [111, 31]⟩
theorem state175_checked : filteredBlockTailCheck 4 3 5 3 bank initial state175 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state176 : FilteredScanState := ⟨[127], [127, 31]⟩
theorem state176_checked : filteredBlockTailCheck 4 3 5 3 bank initial state176 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state177 : FilteredScanState := ⟨[45, 47, 63, 79, 94, 95, 111, 127], [45, 45]⟩
theorem state177_checked : filteredBlockTailCheck 4 3 5 3 bank initial state177 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state178 : FilteredScanState := ⟨[47, 63, 79, 94, 95, 111, 127], [47, 45]⟩
theorem state178_checked : filteredBlockTailCheck 4 3 5 3 bank initial state178 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state179 : FilteredScanState := ⟨[63, 79, 95, 111, 127], [63, 45]⟩
theorem state179_checked : filteredBlockTailCheck 4 3 5 3 bank initial state179 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block133

end FiniteTopology.SortedLayerCatalogue.Shape435
