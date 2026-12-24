module

public import FiniteTopologySharpRise435GeometryBlock142Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block142

private def lowerCached : Rows := [0, 112, 112, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state155 : FilteredScanState := ⟨[95, 111, 127], [95, 31]⟩
theorem state155_checked : filteredBlockTailCheck 4 3 5 3 bank initial state155 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state156 : FilteredScanState := ⟨[110, 111, 127], [110, 31]⟩
theorem state156_checked : filteredBlockTailCheck 4 3 5 3 bank initial state156 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state157 : FilteredScanState := ⟨[111, 127], [111, 31]⟩
theorem state157_checked : filteredBlockTailCheck 4 3 5 3 bank initial state157 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state158 : FilteredScanState := ⟨[127], [127, 31]⟩
theorem state158_checked : filteredBlockTailCheck 4 3 5 3 bank initial state158 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state159 : FilteredScanState := ⟨[47, 63, 79, 94, 95, 111, 127], [47, 47]⟩
theorem state159_checked : filteredBlockTailCheck 4 3 5 3 bank initial state159 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state160 : FilteredScanState := ⟨[63, 79, 95, 111, 127], [63, 47]⟩
theorem state160_checked : filteredBlockTailCheck 4 3 5 3 bank initial state160 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state161 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 47]⟩
theorem state161_checked : filteredBlockTailCheck 4 3 5 3 bank initial state161 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state162 : FilteredScanState := ⟨[94, 95, 127], [94, 47]⟩
theorem state162_checked : filteredBlockTailCheck 4 3 5 3 bank initial state162 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state163 : FilteredScanState := ⟨[95, 111, 127], [95, 47]⟩
theorem state163_checked : filteredBlockTailCheck 4 3 5 3 bank initial state163 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state164 : FilteredScanState := ⟨[111, 127], [111, 47]⟩
theorem state164_checked : filteredBlockTailCheck 4 3 5 3 bank initial state164 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state165 : FilteredScanState := ⟨[127], [127, 47]⟩
theorem state165_checked : filteredBlockTailCheck 4 3 5 3 bank initial state165 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state166 : FilteredScanState := ⟨[62, 63, 79, 126, 127], [62, 62]⟩
theorem state166_checked : filteredBlockTailCheck 4 3 5 3 bank initial state166 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state167 : FilteredScanState := ⟨[63, 79, 126, 127], [63, 62]⟩
theorem state167_checked : filteredBlockTailCheck 4 3 5 3 bank initial state167 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state168 : FilteredScanState := ⟨[79, 127], [79, 62]⟩
theorem state168_checked : filteredBlockTailCheck 4 3 5 3 bank initial state168 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state169 : FilteredScanState := ⟨[126, 127], [126, 62]⟩
theorem state169_checked : filteredBlockTailCheck 4 3 5 3 bank initial state169 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state170 : FilteredScanState := ⟨[127], [127, 62]⟩
theorem state170_checked : filteredBlockTailCheck 4 3 5 3 bank initial state170 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state171 : FilteredScanState := ⟨[63, 79, 95, 111, 126, 127], [63, 63]⟩
theorem state171_checked : filteredBlockTailCheck 4 3 5 3 bank initial state171 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state172 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 63]⟩
theorem state172_checked : filteredBlockTailCheck 4 3 5 3 bank initial state172 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state173 : FilteredScanState := ⟨[95, 111, 126, 127], [95, 63]⟩
theorem state173_checked : filteredBlockTailCheck 4 3 5 3 bank initial state173 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state174 : FilteredScanState := ⟨[111, 126, 127], [111, 63]⟩
theorem state174_checked : filteredBlockTailCheck 4 3 5 3 bank initial state174 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state175 : FilteredScanState := ⟨[126, 127], [126, 63]⟩
theorem state175_checked : filteredBlockTailCheck 4 3 5 3 bank initial state175 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state176 : FilteredScanState := ⟨[127], [127, 63]⟩
theorem state176_checked : filteredBlockTailCheck 4 3 5 3 bank initial state176 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state177 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 79]⟩
theorem state177_checked : filteredBlockTailCheck 4 3 5 3 bank initial state177 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state178 : FilteredScanState := ⟨[95, 111, 127], [95, 79]⟩
theorem state178_checked : filteredBlockTailCheck 4 3 5 3 bank initial state178 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state179 : FilteredScanState := ⟨[111, 127], [111, 79]⟩
theorem state179_checked : filteredBlockTailCheck 4 3 5 3 bank initial state179 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state180 : FilteredScanState := ⟨[127], [127, 79]⟩
theorem state180_checked : filteredBlockTailCheck 4 3 5 3 bank initial state180 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state181 : FilteredScanState := ⟨[94, 95, 126, 127], [94, 94]⟩
theorem state181_checked : filteredBlockTailCheck 4 3 5 3 bank initial state181 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state182 : FilteredScanState := ⟨[95, 126, 127], [95, 94]⟩
theorem state182_checked : filteredBlockTailCheck 4 3 5 3 bank initial state182 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state183 : FilteredScanState := ⟨[126, 127], [126, 94]⟩
theorem state183_checked : filteredBlockTailCheck 4 3 5 3 bank initial state183 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state184 : FilteredScanState := ⟨[127], [127, 94]⟩
theorem state184_checked : filteredBlockTailCheck 4 3 5 3 bank initial state184 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state185 : FilteredScanState := ⟨[95, 111, 126, 127], [95, 95]⟩
theorem state185_checked : filteredBlockTailCheck 4 3 5 3 bank initial state185 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state186 : FilteredScanState := ⟨[111, 126, 127], [111, 95]⟩
theorem state186_checked : filteredBlockTailCheck 4 3 5 3 bank initial state186 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state187 : FilteredScanState := ⟨[126, 127], [126, 95]⟩
theorem state187_checked : filteredBlockTailCheck 4 3 5 3 bank initial state187 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state188 : FilteredScanState := ⟨[127], [127, 95]⟩
theorem state188_checked : filteredBlockTailCheck 4 3 5 3 bank initial state188 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state189 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 110]⟩
theorem state189_checked : filteredBlockTailCheck 4 3 5 3 bank initial state189 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state190 : FilteredScanState := ⟨[111, 126, 127], [111, 110]⟩
theorem state190_checked : filteredBlockTailCheck 4 3 5 3 bank initial state190 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state191 : FilteredScanState := ⟨[126, 127], [126, 110]⟩
theorem state191_checked : filteredBlockTailCheck 4 3 5 3 bank initial state191 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state192 : FilteredScanState := ⟨[127], [127, 110]⟩
theorem state192_checked : filteredBlockTailCheck 4 3 5 3 bank initial state192 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state193 : FilteredScanState := ⟨[111, 126, 127], [111, 111]⟩
theorem state193_checked : filteredBlockTailCheck 4 3 5 3 bank initial state193 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state194 : FilteredScanState := ⟨[126, 127], [126, 111]⟩
theorem state194_checked : filteredBlockTailCheck 4 3 5 3 bank initial state194 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state195 : FilteredScanState := ⟨[127], [127, 111]⟩
theorem state195_checked : filteredBlockTailCheck 4 3 5 3 bank initial state195 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state196 : FilteredScanState := ⟨[126, 127], [126, 126]⟩
theorem state196_checked : filteredBlockTailCheck 4 3 5 3 bank initial state196 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state197 : FilteredScanState := ⟨[127], [127, 126]⟩
theorem state197_checked : filteredBlockTailCheck 4 3 5 3 bank initial state197 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state198 : FilteredScanState := ⟨[127], [127, 127]⟩
theorem state198_checked : filteredBlockTailCheck 4 3 5 3 bank initial state198 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block142

end FiniteTopology.SortedLayerCatalogue.Shape435
