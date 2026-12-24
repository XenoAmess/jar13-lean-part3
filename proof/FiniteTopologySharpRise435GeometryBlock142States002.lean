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

def state100 : FilteredScanState := ⟨[15, 31, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [15, 12]⟩
theorem state100_checked : filteredBlockTailCheck 4 3 5 3 bank initial state100 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state101 : FilteredScanState := ⟨[31, 47, 63, 79, 95, 110, 111, 127], [31, 12]⟩
theorem state101_checked : filteredBlockTailCheck 4 3 5 3 bank initial state101 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state102 : FilteredScanState := ⟨[47, 63, 79, 94, 95, 111, 127], [47, 12]⟩
theorem state102_checked : filteredBlockTailCheck 4 3 5 3 bank initial state102 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state103 : FilteredScanState := ⟨[62, 63, 79, 126, 127], [62, 12]⟩
theorem state103_checked : filteredBlockTailCheck 4 3 5 3 bank initial state103 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state104 : FilteredScanState := ⟨[63, 79, 95, 111, 126, 127], [63, 12]⟩
theorem state104_checked : filteredBlockTailCheck 4 3 5 3 bank initial state104 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state105 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 12]⟩
theorem state105_checked : filteredBlockTailCheck 4 3 5 3 bank initial state105 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state106 : FilteredScanState := ⟨[94, 95, 126, 127], [94, 12]⟩
theorem state106_checked : filteredBlockTailCheck 4 3 5 3 bank initial state106 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state107 : FilteredScanState := ⟨[95, 111, 126, 127], [95, 12]⟩
theorem state107_checked : filteredBlockTailCheck 4 3 5 3 bank initial state107 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state108 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 12]⟩
theorem state108_checked : filteredBlockTailCheck 4 3 5 3 bank initial state108 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state109 : FilteredScanState := ⟨[111, 126, 127], [111, 12]⟩
theorem state109_checked : filteredBlockTailCheck 4 3 5 3 bank initial state109 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state110 : FilteredScanState := ⟨[126, 127], [126, 12]⟩
theorem state110_checked : filteredBlockTailCheck 4 3 5 3 bank initial state110 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state111 : FilteredScanState := ⟨[127], [127, 12]⟩
theorem state111_checked : filteredBlockTailCheck 4 3 5 3 bank initial state111 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state112 : FilteredScanState := ⟨[13, 14, 15, 31, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [13, 13]⟩
theorem state112_checked : filteredBlockTailCheck 4 3 5 3 bank initial state112 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state113 : FilteredScanState := ⟨[14, 15, 31, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [14, 13]⟩
theorem state113_checked : filteredBlockTailCheck 4 3 5 3 bank initial state113 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state114 : FilteredScanState := ⟨[15, 31, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [15, 13]⟩
theorem state114_checked : filteredBlockTailCheck 4 3 5 3 bank initial state114 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state115 : FilteredScanState := ⟨[31, 47, 63, 79, 95, 110, 111, 127], [31, 13]⟩
theorem state115_checked : filteredBlockTailCheck 4 3 5 3 bank initial state115 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state116 : FilteredScanState := ⟨[47, 63, 79, 94, 95, 111, 127], [47, 13]⟩
theorem state116_checked : filteredBlockTailCheck 4 3 5 3 bank initial state116 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state117 : FilteredScanState := ⟨[62, 63, 79, 126, 127], [62, 13]⟩
theorem state117_checked : filteredBlockTailCheck 4 3 5 3 bank initial state117 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state118 : FilteredScanState := ⟨[63, 79, 95, 111, 126, 127], [63, 13]⟩
theorem state118_checked : filteredBlockTailCheck 4 3 5 3 bank initial state118 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state119 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 13]⟩
theorem state119_checked : filteredBlockTailCheck 4 3 5 3 bank initial state119 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state120 : FilteredScanState := ⟨[94, 95, 126, 127], [94, 13]⟩
theorem state120_checked : filteredBlockTailCheck 4 3 5 3 bank initial state120 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state121 : FilteredScanState := ⟨[95, 111, 126, 127], [95, 13]⟩
theorem state121_checked : filteredBlockTailCheck 4 3 5 3 bank initial state121 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state122 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 13]⟩
theorem state122_checked : filteredBlockTailCheck 4 3 5 3 bank initial state122 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state123 : FilteredScanState := ⟨[111, 126, 127], [111, 13]⟩
theorem state123_checked : filteredBlockTailCheck 4 3 5 3 bank initial state123 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state124 : FilteredScanState := ⟨[126, 127], [126, 13]⟩
theorem state124_checked : filteredBlockTailCheck 4 3 5 3 bank initial state124 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state125 : FilteredScanState := ⟨[127], [127, 13]⟩
theorem state125_checked : filteredBlockTailCheck 4 3 5 3 bank initial state125 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state126 : FilteredScanState := ⟨[14, 15, 31, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [14, 14]⟩
theorem state126_checked : filteredBlockTailCheck 4 3 5 3 bank initial state126 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state127 : FilteredScanState := ⟨[15, 31, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [15, 14]⟩
theorem state127_checked : filteredBlockTailCheck 4 3 5 3 bank initial state127 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state128 : FilteredScanState := ⟨[31, 47, 63, 79, 95, 110, 111, 127], [31, 14]⟩
theorem state128_checked : filteredBlockTailCheck 4 3 5 3 bank initial state128 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state129 : FilteredScanState := ⟨[47, 63, 79, 94, 95, 111, 127], [47, 14]⟩
theorem state129_checked : filteredBlockTailCheck 4 3 5 3 bank initial state129 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state130 : FilteredScanState := ⟨[62, 63, 79, 126, 127], [62, 14]⟩
theorem state130_checked : filteredBlockTailCheck 4 3 5 3 bank initial state130 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state131 : FilteredScanState := ⟨[63, 79, 95, 111, 126, 127], [63, 14]⟩
theorem state131_checked : filteredBlockTailCheck 4 3 5 3 bank initial state131 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state132 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 14]⟩
theorem state132_checked : filteredBlockTailCheck 4 3 5 3 bank initial state132 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state133 : FilteredScanState := ⟨[94, 95, 126, 127], [94, 14]⟩
theorem state133_checked : filteredBlockTailCheck 4 3 5 3 bank initial state133 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state134 : FilteredScanState := ⟨[95, 111, 126, 127], [95, 14]⟩
theorem state134_checked : filteredBlockTailCheck 4 3 5 3 bank initial state134 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state135 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 14]⟩
theorem state135_checked : filteredBlockTailCheck 4 3 5 3 bank initial state135 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state136 : FilteredScanState := ⟨[111, 126, 127], [111, 14]⟩
theorem state136_checked : filteredBlockTailCheck 4 3 5 3 bank initial state136 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state137 : FilteredScanState := ⟨[126, 127], [126, 14]⟩
theorem state137_checked : filteredBlockTailCheck 4 3 5 3 bank initial state137 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state138 : FilteredScanState := ⟨[127], [127, 14]⟩
theorem state138_checked : filteredBlockTailCheck 4 3 5 3 bank initial state138 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state139 : FilteredScanState := ⟨[15, 31, 47, 62, 63, 79, 94, 95, 110, 111, 126, 127], [15, 15]⟩
theorem state139_checked : filteredBlockTailCheck 4 3 5 3 bank initial state139 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state140 : FilteredScanState := ⟨[31, 47, 63, 79, 95, 110, 111, 127], [31, 15]⟩
theorem state140_checked : filteredBlockTailCheck 4 3 5 3 bank initial state140 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state141 : FilteredScanState := ⟨[47, 63, 79, 94, 95, 111, 127], [47, 15]⟩
theorem state141_checked : filteredBlockTailCheck 4 3 5 3 bank initial state141 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state142 : FilteredScanState := ⟨[62, 63, 79, 126, 127], [62, 15]⟩
theorem state142_checked : filteredBlockTailCheck 4 3 5 3 bank initial state142 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state143 : FilteredScanState := ⟨[63, 79, 95, 111, 126, 127], [63, 15]⟩
theorem state143_checked : filteredBlockTailCheck 4 3 5 3 bank initial state143 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state144 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 15]⟩
theorem state144_checked : filteredBlockTailCheck 4 3 5 3 bank initial state144 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state145 : FilteredScanState := ⟨[94, 95, 126, 127], [94, 15]⟩
theorem state145_checked : filteredBlockTailCheck 4 3 5 3 bank initial state145 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state146 : FilteredScanState := ⟨[95, 111, 126, 127], [95, 15]⟩
theorem state146_checked : filteredBlockTailCheck 4 3 5 3 bank initial state146 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state147 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 15]⟩
theorem state147_checked : filteredBlockTailCheck 4 3 5 3 bank initial state147 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state148 : FilteredScanState := ⟨[111, 126, 127], [111, 15]⟩
theorem state148_checked : filteredBlockTailCheck 4 3 5 3 bank initial state148 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state149 : FilteredScanState := ⟨[126, 127], [126, 15]⟩
theorem state149_checked : filteredBlockTailCheck 4 3 5 3 bank initial state149 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state150 : FilteredScanState := ⟨[127], [127, 15]⟩
theorem state150_checked : filteredBlockTailCheck 4 3 5 3 bank initial state150 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state151 : FilteredScanState := ⟨[31, 47, 63, 79, 95, 110, 111, 127], [31, 31]⟩
theorem state151_checked : filteredBlockTailCheck 4 3 5 3 bank initial state151 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state152 : FilteredScanState := ⟨[47, 63, 79, 95, 111, 127], [47, 31]⟩
theorem state152_checked : filteredBlockTailCheck 4 3 5 3 bank initial state152 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state153 : FilteredScanState := ⟨[63, 79, 95, 111, 127], [63, 31]⟩
theorem state153_checked : filteredBlockTailCheck 4 3 5 3 bank initial state153 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state154 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 31]⟩
theorem state154_checked : filteredBlockTailCheck 4 3 5 3 bank initial state154 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block142

end FiniteTopology.SortedLayerCatalogue.Shape435
