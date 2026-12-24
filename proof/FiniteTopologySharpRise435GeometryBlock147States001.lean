module

public import FiniteTopologySharpRise435GeometryBlock147Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block147

private def lowerCached : Rows := [64, 112, 112, 112, 64, 64, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state064 : FilteredScanState := ⟨[63], [63, 12]⟩
theorem state064_checked : filteredBlockTailCheck 4 3 5 3 bank initial state064 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state065 : FilteredScanState := ⟨[13, 14, 15, 31, 47, 62, 63], [13, 13]⟩
theorem state065_checked : filteredBlockTailCheck 4 3 5 3 bank initial state065 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state066 : FilteredScanState := ⟨[14, 15, 31, 47, 62, 63], [14, 13]⟩
theorem state066_checked : filteredBlockTailCheck 4 3 5 3 bank initial state066 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state067 : FilteredScanState := ⟨[15, 31, 47, 62, 63], [15, 13]⟩
theorem state067_checked : filteredBlockTailCheck 4 3 5 3 bank initial state067 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state068 : FilteredScanState := ⟨[31, 47, 63], [31, 13]⟩
theorem state068_checked : filteredBlockTailCheck 4 3 5 3 bank initial state068 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state069 : FilteredScanState := ⟨[47, 63], [47, 13]⟩
theorem state069_checked : filteredBlockTailCheck 4 3 5 3 bank initial state069 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state070 : FilteredScanState := ⟨[62, 63], [62, 13]⟩
theorem state070_checked : filteredBlockTailCheck 4 3 5 3 bank initial state070 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state071 : FilteredScanState := ⟨[63], [63, 13]⟩
theorem state071_checked : filteredBlockTailCheck 4 3 5 3 bank initial state071 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state072 : FilteredScanState := ⟨[14, 15, 31, 47, 62, 63], [14, 14]⟩
theorem state072_checked : filteredBlockTailCheck 4 3 5 3 bank initial state072 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state073 : FilteredScanState := ⟨[15, 31, 47, 62, 63], [15, 14]⟩
theorem state073_checked : filteredBlockTailCheck 4 3 5 3 bank initial state073 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state074 : FilteredScanState := ⟨[31, 47, 63], [31, 14]⟩
theorem state074_checked : filteredBlockTailCheck 4 3 5 3 bank initial state074 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state075 : FilteredScanState := ⟨[47, 63], [47, 14]⟩
theorem state075_checked : filteredBlockTailCheck 4 3 5 3 bank initial state075 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state076 : FilteredScanState := ⟨[62, 63], [62, 14]⟩
theorem state076_checked : filteredBlockTailCheck 4 3 5 3 bank initial state076 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state077 : FilteredScanState := ⟨[63], [63, 14]⟩
theorem state077_checked : filteredBlockTailCheck 4 3 5 3 bank initial state077 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state078 : FilteredScanState := ⟨[15, 31, 47, 62, 63], [15, 15]⟩
theorem state078_checked : filteredBlockTailCheck 4 3 5 3 bank initial state078 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state079 : FilteredScanState := ⟨[31, 47, 63], [31, 15]⟩
theorem state079_checked : filteredBlockTailCheck 4 3 5 3 bank initial state079 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state080 : FilteredScanState := ⟨[47, 63], [47, 15]⟩
theorem state080_checked : filteredBlockTailCheck 4 3 5 3 bank initial state080 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state081 : FilteredScanState := ⟨[62, 63], [62, 15]⟩
theorem state081_checked : filteredBlockTailCheck 4 3 5 3 bank initial state081 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state082 : FilteredScanState := ⟨[63], [63, 15]⟩
theorem state082_checked : filteredBlockTailCheck 4 3 5 3 bank initial state082 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state083 : FilteredScanState := ⟨[31, 47, 63], [31, 31]⟩
theorem state083_checked : filteredBlockTailCheck 4 3 5 3 bank initial state083 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state084 : FilteredScanState := ⟨[47, 63], [47, 31]⟩
theorem state084_checked : filteredBlockTailCheck 4 3 5 3 bank initial state084 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state085 : FilteredScanState := ⟨[63], [63, 31]⟩
theorem state085_checked : filteredBlockTailCheck 4 3 5 3 bank initial state085 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state086 : FilteredScanState := ⟨[47, 63], [47, 47]⟩
theorem state086_checked : filteredBlockTailCheck 4 3 5 3 bank initial state086 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state087 : FilteredScanState := ⟨[63], [63, 47]⟩
theorem state087_checked : filteredBlockTailCheck 4 3 5 3 bank initial state087 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state088 : FilteredScanState := ⟨[62, 63], [62, 62]⟩
theorem state088_checked : filteredBlockTailCheck 4 3 5 3 bank initial state088 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state089 : FilteredScanState := ⟨[63], [63, 62]⟩
theorem state089_checked : filteredBlockTailCheck 4 3 5 3 bank initial state089 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state090 : FilteredScanState := ⟨[63], [63, 63]⟩
theorem state090_checked : filteredBlockTailCheck 4 3 5 3 bank initial state090 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block147

end FiniteTopology.SortedLayerCatalogue.Shape435
