module

public import FiniteTopologySharpRise435GeometryBlock128Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block128

private def lowerCached : Rows := [32, 48, 80, 80, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state190 : FilteredScanState := ⟨[47, 63, 77, 78, 79, 94, 95, 111, 127], [47, 47]⟩
theorem state190_checked : filteredBlockTailCheck 4 3 5 3 bank initial state190 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state191 : FilteredScanState := ⟨[77, 78, 79, 95, 111], [63, 47]⟩
theorem state191_checked : filteredBlockTailCheck 4 3 5 3 bank initial state191 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state192 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 47]⟩
theorem state192_checked : filteredBlockTailCheck 4 3 5 3 bank initial state192 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state193 : FilteredScanState := ⟨[78, 79, 94, 95, 111, 127], [78, 47]⟩
theorem state193_checked : filteredBlockTailCheck 4 3 5 3 bank initial state193 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state194 : FilteredScanState := ⟨[79, 94, 95, 111, 127], [79, 47]⟩
theorem state194_checked : filteredBlockTailCheck 4 3 5 3 bank initial state194 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state195 : FilteredScanState := ⟨[94, 95, 111, 127], [94, 47]⟩
theorem state195_checked : filteredBlockTailCheck 4 3 5 3 bank initial state195 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state196 : FilteredScanState := ⟨[95, 111, 127], [95, 47]⟩
theorem state196_checked : filteredBlockTailCheck 4 3 5 3 bank initial state196 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state197 : FilteredScanState := ⟨[111, 127], [111, 47]⟩
theorem state197_checked : filteredBlockTailCheck 4 3 5 3 bank initial state197 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state198 : FilteredScanState := ⟨[127], [127, 47]⟩
theorem state198_checked : filteredBlockTailCheck 4 3 5 3 bank initial state198 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state199 : FilteredScanState := ⟨[77, 79, 95, 111], [77, 63]⟩
theorem state199_checked : filteredBlockTailCheck 4 3 5 3 bank initial state199 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state200 : FilteredScanState := ⟨[78, 79, 95, 111], [78, 63]⟩
theorem state200_checked : filteredBlockTailCheck 4 3 5 3 bank initial state200 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state201 : FilteredScanState := ⟨[79, 95, 111], [79, 63]⟩
theorem state201_checked : filteredBlockTailCheck 4 3 5 3 bank initial state201 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state202 : FilteredScanState := ⟨[95, 111], [95, 63]⟩
theorem state202_checked : filteredBlockTailCheck 4 3 5 3 bank initial state202 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state203 : FilteredScanState := ⟨[111], [111, 63]⟩
theorem state203_checked : filteredBlockTailCheck 4 3 5 3 bank initial state203 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state204 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 77]⟩
theorem state204_checked : filteredBlockTailCheck 4 3 5 3 bank initial state204 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state205 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 77]⟩
theorem state205_checked : filteredBlockTailCheck 4 3 5 3 bank initial state205 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state206 : FilteredScanState := ⟨[95, 111, 127], [95, 77]⟩
theorem state206_checked : filteredBlockTailCheck 4 3 5 3 bank initial state206 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state207 : FilteredScanState := ⟨[111, 127], [111, 77]⟩
theorem state207_checked : filteredBlockTailCheck 4 3 5 3 bank initial state207 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state208 : FilteredScanState := ⟨[127], [127, 77]⟩
theorem state208_checked : filteredBlockTailCheck 4 3 5 3 bank initial state208 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state209 : FilteredScanState := ⟨[78, 79, 94, 95, 111, 127], [78, 78]⟩
theorem state209_checked : filteredBlockTailCheck 4 3 5 3 bank initial state209 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state210 : FilteredScanState := ⟨[79, 94, 95, 111, 127], [79, 78]⟩
theorem state210_checked : filteredBlockTailCheck 4 3 5 3 bank initial state210 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state211 : FilteredScanState := ⟨[94, 95, 111, 127], [94, 78]⟩
theorem state211_checked : filteredBlockTailCheck 4 3 5 3 bank initial state211 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state212 : FilteredScanState := ⟨[95, 111, 127], [95, 78]⟩
theorem state212_checked : filteredBlockTailCheck 4 3 5 3 bank initial state212 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state213 : FilteredScanState := ⟨[111, 127], [111, 78]⟩
theorem state213_checked : filteredBlockTailCheck 4 3 5 3 bank initial state213 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state214 : FilteredScanState := ⟨[127], [127, 78]⟩
theorem state214_checked : filteredBlockTailCheck 4 3 5 3 bank initial state214 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state215 : FilteredScanState := ⟨[79, 94, 95, 111, 127], [79, 79]⟩
theorem state215_checked : filteredBlockTailCheck 4 3 5 3 bank initial state215 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state216 : FilteredScanState := ⟨[94, 95, 111, 127], [94, 79]⟩
theorem state216_checked : filteredBlockTailCheck 4 3 5 3 bank initial state216 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state217 : FilteredScanState := ⟨[95, 111, 127], [95, 79]⟩
theorem state217_checked : filteredBlockTailCheck 4 3 5 3 bank initial state217 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state218 : FilteredScanState := ⟨[111, 127], [111, 79]⟩
theorem state218_checked : filteredBlockTailCheck 4 3 5 3 bank initial state218 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state219 : FilteredScanState := ⟨[127], [127, 79]⟩
theorem state219_checked : filteredBlockTailCheck 4 3 5 3 bank initial state219 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state220 : FilteredScanState := ⟨[94, 95, 111, 127], [94, 94]⟩
theorem state220_checked : filteredBlockTailCheck 4 3 5 3 bank initial state220 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state221 : FilteredScanState := ⟨[95, 111, 127], [95, 94]⟩
theorem state221_checked : filteredBlockTailCheck 4 3 5 3 bank initial state221 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state222 : FilteredScanState := ⟨[111, 127], [111, 94]⟩
theorem state222_checked : filteredBlockTailCheck 4 3 5 3 bank initial state222 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state223 : FilteredScanState := ⟨[127], [127, 94]⟩
theorem state223_checked : filteredBlockTailCheck 4 3 5 3 bank initial state223 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state224 : FilteredScanState := ⟨[95, 111, 127], [95, 95]⟩
theorem state224_checked : filteredBlockTailCheck 4 3 5 3 bank initial state224 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state225 : FilteredScanState := ⟨[111, 127], [111, 95]⟩
theorem state225_checked : filteredBlockTailCheck 4 3 5 3 bank initial state225 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state226 : FilteredScanState := ⟨[127], [127, 95]⟩
theorem state226_checked : filteredBlockTailCheck 4 3 5 3 bank initial state226 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state227 : FilteredScanState := ⟨[111, 127], [111, 111]⟩
theorem state227_checked : filteredBlockTailCheck 4 3 5 3 bank initial state227 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state228 : FilteredScanState := ⟨[127], [127, 111]⟩
theorem state228_checked : filteredBlockTailCheck 4 3 5 3 bank initial state228 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state229 : FilteredScanState := ⟨[127], [127, 127]⟩
theorem state229_checked : filteredBlockTailCheck 4 3 5 3 bank initial state229 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block128

end FiniteTopology.SortedLayerCatalogue.Shape435
