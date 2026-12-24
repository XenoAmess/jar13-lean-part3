module

public import FiniteTopologySharpRise435GeometryBlock039Setup
public import FiniteTopologySharpRise435CoveragePrune

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block039

def state202 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [63, 15]⟩
theorem state202_checked : filteredBlockTailCheck 4 3 5 3 bank initial state202 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state203 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 15]⟩
theorem state203_checked : filteredBlockTailCheck 4 3 5 3 bank initial state203 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state204 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 15]⟩
theorem state204_checked : filteredBlockTailCheck 4 3 5 3 bank initial state204 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state205 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 15]⟩
theorem state205_checked : filteredBlockTailCheck 4 3 5 3 bank initial state205 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state206 : FilteredScanState := ⟨[110, 111], [94, 15]⟩
theorem state206_checked : filteredBlockTailCheck 4 3 5 3 bank initial state206 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state207 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 15]⟩
theorem state207_checked : filteredBlockTailCheck 4 3 5 3 bank initial state207 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state208 : FilteredScanState := ⟨[], [110, 15]⟩
theorem state208_checked : filteredBlockTailCheck 4 3 5 3 bank initial state208 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state209 : FilteredScanState := ⟨[111, 127], [111, 15]⟩
theorem state209_checked : filteredBlockTailCheck 4 3 5 3 bank initial state209 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state210 : FilteredScanState := ⟨[126, 127], [126, 15]⟩
theorem state210_checked : filteredBlockTailCheck 4 3 5 3 bank initial state210 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state211 : FilteredScanState := ⟨[127], [127, 15]⟩
theorem state211_checked : filteredBlockTailCheck 4 3 5 3 bank initial state211 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state212 : FilteredScanState := ⟨[27, 31, 43, 46, 47, 59, 63, 77, 78, 79, 95, 110, 111, 127], [27, 27]⟩
theorem state212_checked : filteredBlockTailCheck 4 3 5 3 bank initial state212 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state213 : FilteredScanState := ⟨[31, 43, 46, 47, 59, 63, 77, 78, 79, 95, 110, 111, 127], [31, 27]⟩
theorem state213_checked : filteredBlockTailCheck 4 3 5 3 bank initial state213 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state214 : FilteredScanState := ⟨[43, 47, 59, 63, 77, 78, 79, 95, 111, 127], [43, 27]⟩
theorem state214_checked : filteredBlockTailCheck 4 3 5 3 bank initial state214 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state215 : FilteredScanState := ⟨[46, 47, 63, 77, 78, 79, 95, 110, 111, 127], [46, 27]⟩
theorem state215_checked : filteredBlockTailCheck 4 3 5 3 bank initial state215 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state216 : FilteredScanState := ⟨[47, 59, 63, 77, 78, 79, 95, 110, 111, 127], [47, 27]⟩
theorem state216_checked : filteredBlockTailCheck 4 3 5 3 bank initial state216 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state217 : FilteredScanState := ⟨[59, 63, 77, 78, 79, 95, 111, 127], [59, 27]⟩
theorem state217_checked : filteredBlockTailCheck 4 3 5 3 bank initial state217 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state218 : FilteredScanState := ⟨[63, 77, 78, 79, 95, 110, 111, 127], [63, 27]⟩
theorem state218_checked : filteredBlockTailCheck 4 3 5 3 bank initial state218 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state219 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 27]⟩
theorem state219_checked : filteredBlockTailCheck 4 3 5 3 bank initial state219 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state220 : FilteredScanState := ⟨[78, 79, 95, 110, 111, 127], [78, 27]⟩
theorem state220_checked : filteredBlockTailCheck 4 3 5 3 bank initial state220 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state221 : FilteredScanState := ⟨[79, 95, 110, 111, 127], [79, 27]⟩
theorem state221_checked : filteredBlockTailCheck 4 3 5 3 bank initial state221 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state222 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 27]⟩
theorem state222_checked : filteredBlockTailCheck 4 3 5 3 bank initial state222 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state223 : FilteredScanState := ⟨[], [110, 27]⟩
theorem state223_checked : filteredBlockTailCheck 4 3 5 3 bank initial state223 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state224 : FilteredScanState := ⟨[111, 127], [111, 27]⟩
theorem state224_checked : filteredBlockTailCheck 4 3 5 3 bank initial state224 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state225 : FilteredScanState := ⟨[127], [127, 27]⟩
theorem state225_checked : filteredBlockTailCheck 4 3 5 3 bank initial state225 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state226 : FilteredScanState := ⟨[30, 31, 43, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [30, 30]⟩
theorem state226_checked : filteredBlockTailCheck 4 3 5 3 bank initial state226 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state227 : FilteredScanState := ⟨[31, 43, 46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [31, 30]⟩
theorem state227_checked : filteredBlockTailCheck 4 3 5 3 bank initial state227 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state228 : FilteredScanState := ⟨[43, 47, 63, 77, 78, 79, 94, 95, 111, 127], [43, 30]⟩
theorem state228_checked : filteredBlockTailCheck 4 3 5 3 bank initial state228 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state229 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [46, 30]⟩
theorem state229_checked : filteredBlockTailCheck 4 3 5 3 bank initial state229 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

end Block039

end FiniteTopology.SortedLayerCatalogue.Shape435
