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

def state162 : FilteredScanState := ⟨[79, 93, 94, 95, 110, 111, 126, 127], [79, 13]⟩
theorem state162_checked : filteredBlockTailCheck 4 3 5 3 bank initial state162 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state163 : FilteredScanState := ⟨[92, 93, 94, 95, 126, 127], [92, 13]⟩
theorem state163_checked : filteredBlockTailCheck 4 3 5 3 bank initial state163 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state164 : FilteredScanState := ⟨[93, 94, 95, 111, 126, 127], [93, 13]⟩
theorem state164_checked : filteredBlockTailCheck 4 3 5 3 bank initial state164 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state165 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 13]⟩
theorem state165_checked : filteredBlockTailCheck 4 3 5 3 bank initial state165 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state166 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 13]⟩
theorem state166_checked : filteredBlockTailCheck 4 3 5 3 bank initial state166 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state167 : FilteredScanState := ⟨[], [110, 13]⟩
theorem state167_checked : filteredBlockTailCheck 4 3 5 3 bank initial state167 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state168 : FilteredScanState := ⟨[111, 127], [111, 13]⟩
theorem state168_checked : filteredBlockTailCheck 4 3 5 3 bank initial state168 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state169 : FilteredScanState := ⟨[126, 127], [126, 13]⟩
theorem state169_checked : filteredBlockTailCheck 4 3 5 3 bank initial state169 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state170 : FilteredScanState := ⟨[127], [127, 13]⟩
theorem state170_checked : filteredBlockTailCheck 4 3 5 3 bank initial state170 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state171 : FilteredScanState := ⟨[14, 15, 29, 30, 31, 43, 46, 47, 62, 63, 77, 78, 79, 92, 93, 94, 95, 110, 111, 126, 127], [14, 14]⟩
theorem state171_checked : filteredBlockTailCheck 4 3 5 3 bank initial state171 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state172 : FilteredScanState := ⟨[15, 29, 30, 31, 43, 46, 47, 62, 63, 77, 78, 79, 92, 93, 94, 95, 110, 111, 126, 127], [15, 14]⟩
theorem state172_checked : filteredBlockTailCheck 4 3 5 3 bank initial state172 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state173 : FilteredScanState := ⟨[29, 31, 43, 46, 47, 63, 77, 78, 79, 93, 95, 110, 111, 127], [29, 14]⟩
theorem state173_checked : filteredBlockTailCheck 4 3 5 3 bank initial state173 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state174 : FilteredScanState := ⟨[30, 31, 43, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [30, 14]⟩
theorem state174_checked : filteredBlockTailCheck 4 3 5 3 bank initial state174 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state175 : FilteredScanState := ⟨[31, 43, 46, 47, 62, 63, 77, 78, 79, 93, 94, 95, 110, 111, 126, 127], [31, 14]⟩
theorem state175_checked : filteredBlockTailCheck 4 3 5 3 bank initial state175 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state176 : FilteredScanState := ⟨[43, 47, 63, 77, 78, 79, 93, 94, 95, 111, 127], [43, 14]⟩
theorem state176_checked : filteredBlockTailCheck 4 3 5 3 bank initial state176 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state177 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 92, 93, 94, 95, 110, 111, 126, 127], [46, 14]⟩
theorem state177_checked : filteredBlockTailCheck 4 3 5 3 bank initial state177 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state178 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 92, 93, 94, 95, 110, 111, 126, 127], [47, 14]⟩
theorem state178_checked : filteredBlockTailCheck 4 3 5 3 bank initial state178 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state179 : FilteredScanState := ⟨[77, 78, 79, 94, 95, 110, 111], [62, 14]⟩
theorem state179_checked : filteredBlockTailCheck 4 3 5 3 bank initial state179 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state180 : FilteredScanState := ⟨[63, 77, 78, 79, 93, 94, 95, 110, 111, 127], [63, 14]⟩
theorem state180_checked : filteredBlockTailCheck 4 3 5 3 bank initial state180 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state181 : FilteredScanState := ⟨[77, 79, 93, 95, 111, 127], [77, 14]⟩
theorem state181_checked : filteredBlockTailCheck 4 3 5 3 bank initial state181 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state182 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 14]⟩
theorem state182_checked : filteredBlockTailCheck 4 3 5 3 bank initial state182 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state183 : FilteredScanState := ⟨[79, 93, 94, 95, 110, 111, 126, 127], [79, 14]⟩
theorem state183_checked : filteredBlockTailCheck 4 3 5 3 bank initial state183 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state184 : FilteredScanState := ⟨[92, 93, 94, 95, 126, 127], [92, 14]⟩
theorem state184_checked : filteredBlockTailCheck 4 3 5 3 bank initial state184 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state185 : FilteredScanState := ⟨[93, 94, 95, 111, 126, 127], [93, 14]⟩
theorem state185_checked : filteredBlockTailCheck 4 3 5 3 bank initial state185 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state186 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 14]⟩
theorem state186_checked : filteredBlockTailCheck 4 3 5 3 bank initial state186 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state187 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 14]⟩
theorem state187_checked : filteredBlockTailCheck 4 3 5 3 bank initial state187 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state188 : FilteredScanState := ⟨[], [110, 14]⟩
theorem state188_checked : filteredBlockTailCheck 4 3 5 3 bank initial state188 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state189 : FilteredScanState := ⟨[111, 127], [111, 14]⟩
theorem state189_checked : filteredBlockTailCheck 4 3 5 3 bank initial state189 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state190 : FilteredScanState := ⟨[126, 127], [126, 14]⟩
theorem state190_checked : filteredBlockTailCheck 4 3 5 3 bank initial state190 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state191 : FilteredScanState := ⟨[127], [127, 14]⟩
theorem state191_checked : filteredBlockTailCheck 4 3 5 3 bank initial state191 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block074

end FiniteTopology.SortedLayerCatalogue.Shape435
