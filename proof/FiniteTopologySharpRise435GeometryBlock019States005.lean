module

public import FiniteTopologySharpRise435GeometryBlock019Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block019

private def lowerCached : Rows := [0, 48, 80, 96, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state171 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 127], [63, 14]⟩
theorem state171_checked : filteredBlockTailCheck 4 3 5 3 bank initial state171 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state172 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 14]⟩
theorem state172_checked : filteredBlockTailCheck 4 3 5 3 bank initial state172 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state173 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 14]⟩
theorem state173_checked : filteredBlockTailCheck 4 3 5 3 bank initial state173 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state174 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 14]⟩
theorem state174_checked : filteredBlockTailCheck 4 3 5 3 bank initial state174 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state175 : FilteredScanState := ⟨[110, 111], [94, 14]⟩
theorem state175_checked : filteredBlockTailCheck 4 3 5 3 bank initial state175 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state176 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 14]⟩
theorem state176_checked : filteredBlockTailCheck 4 3 5 3 bank initial state176 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state177 : FilteredScanState := ⟨[], [110, 14]⟩
theorem state177_checked : filteredBlockTailCheck 4 3 5 3 bank initial state177 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state178 : FilteredScanState := ⟨[111, 127], [111, 14]⟩
theorem state178_checked : filteredBlockTailCheck 4 3 5 3 bank initial state178 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state179 : FilteredScanState := ⟨[126, 127], [126, 14]⟩
theorem state179_checked : filteredBlockTailCheck 4 3 5 3 bank initial state179 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state180 : FilteredScanState := ⟨[127], [127, 14]⟩
theorem state180_checked : filteredBlockTailCheck 4 3 5 3 bank initial state180 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state181 : FilteredScanState := ⟨[15, 23, 30, 31, 43, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [15, 15]⟩
theorem state181_checked : filteredBlockTailCheck 4 3 5 3 bank initial state181 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state182 : FilteredScanState := ⟨[23, 31, 43, 46, 47, 63, 77, 78, 79, 95, 110, 111, 127], [23, 15]⟩
theorem state182_checked : filteredBlockTailCheck 4 3 5 3 bank initial state182 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state183 : FilteredScanState := ⟨[30, 31, 43, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [30, 15]⟩
theorem state183_checked : filteredBlockTailCheck 4 3 5 3 bank initial state183 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state184 : FilteredScanState := ⟨[31, 43, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [31, 15]⟩
theorem state184_checked : filteredBlockTailCheck 4 3 5 3 bank initial state184 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state185 : FilteredScanState := ⟨[43, 47, 63, 77, 78, 79, 94, 95, 111, 127], [43, 15]⟩
theorem state185_checked : filteredBlockTailCheck 4 3 5 3 bank initial state185 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state186 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [46, 15]⟩
theorem state186_checked : filteredBlockTailCheck 4 3 5 3 bank initial state186 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state187 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [47, 15]⟩
theorem state187_checked : filteredBlockTailCheck 4 3 5 3 bank initial state187 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state188 : FilteredScanState := ⟨[77, 78, 79, 94, 95, 110, 111], [62, 15]⟩
theorem state188_checked : filteredBlockTailCheck 4 3 5 3 bank initial state188 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state189 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 127], [63, 15]⟩
theorem state189_checked : filteredBlockTailCheck 4 3 5 3 bank initial state189 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state190 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 15]⟩
theorem state190_checked : filteredBlockTailCheck 4 3 5 3 bank initial state190 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state191 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 15]⟩
theorem state191_checked : filteredBlockTailCheck 4 3 5 3 bank initial state191 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state192 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 15]⟩
theorem state192_checked : filteredBlockTailCheck 4 3 5 3 bank initial state192 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state193 : FilteredScanState := ⟨[110, 111], [94, 15]⟩
theorem state193_checked : filteredBlockTailCheck 4 3 5 3 bank initial state193 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state194 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 15]⟩
theorem state194_checked : filteredBlockTailCheck 4 3 5 3 bank initial state194 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state195 : FilteredScanState := ⟨[], [110, 15]⟩
theorem state195_checked : filteredBlockTailCheck 4 3 5 3 bank initial state195 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state196 : FilteredScanState := ⟨[111, 127], [111, 15]⟩
theorem state196_checked : filteredBlockTailCheck 4 3 5 3 bank initial state196 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state197 : FilteredScanState := ⟨[126, 127], [126, 15]⟩
theorem state197_checked : filteredBlockTailCheck 4 3 5 3 bank initial state197 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state198 : FilteredScanState := ⟨[127], [127, 15]⟩
theorem state198_checked : filteredBlockTailCheck 4 3 5 3 bank initial state198 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state199 : FilteredScanState := ⟨[23, 31, 43, 46, 47, 63, 77, 78, 79, 95, 110, 111, 127], [23, 23]⟩
theorem state199_checked : filteredBlockTailCheck 4 3 5 3 bank initial state199 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state200 : FilteredScanState := ⟨[31, 43, 46, 47, 63, 77, 78, 79, 95, 110, 111, 127], [31, 23]⟩
theorem state200_checked : filteredBlockTailCheck 4 3 5 3 bank initial state200 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state201 : FilteredScanState := ⟨[43, 47, 63, 77, 78, 79, 95, 111, 127], [43, 23]⟩
theorem state201_checked : filteredBlockTailCheck 4 3 5 3 bank initial state201 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state202 : FilteredScanState := ⟨[46, 47, 63, 77, 78, 79, 95, 110, 111, 127], [46, 23]⟩
theorem state202_checked : filteredBlockTailCheck 4 3 5 3 bank initial state202 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block019

end FiniteTopology.SortedLayerCatalogue.Shape435
