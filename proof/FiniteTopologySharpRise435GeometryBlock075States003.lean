module

public import FiniteTopologySharpRise435GeometryBlock075Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block075

private def lowerCached : Rows := [32, 32, 80, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state192 : FilteredScanState := ⟨[], [111, 30]⟩
theorem state192_checked : filteredBlockTailCheck 4 3 5 3 bank initial state192 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state193 : FilteredScanState := ⟨[127], [127, 30]⟩
theorem state193_checked : filteredBlockTailCheck 4 3 5 3 bank initial state193 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state194 : FilteredScanState := ⟨[31, 47, 63, 77, 78, 79, 93, 94, 95, 111, 127], [31, 31]⟩
theorem state194_checked : filteredBlockTailCheck 4 3 5 3 bank initial state194 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state195 : FilteredScanState := ⟨[47, 63, 77, 78, 79, 93, 94, 95, 111, 127], [47, 31]⟩
theorem state195_checked : filteredBlockTailCheck 4 3 5 3 bank initial state195 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state196 : FilteredScanState := ⟨[77, 78, 79, 93, 94, 95, 111], [63, 31]⟩
theorem state196_checked : filteredBlockTailCheck 4 3 5 3 bank initial state196 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state197 : FilteredScanState := ⟨[77, 79, 93, 95, 111, 127], [77, 31]⟩
theorem state197_checked : filteredBlockTailCheck 4 3 5 3 bank initial state197 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state198 : FilteredScanState := ⟨[78, 79, 94, 95, 111, 127], [78, 31]⟩
theorem state198_checked : filteredBlockTailCheck 4 3 5 3 bank initial state198 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state199 : FilteredScanState := ⟨[79, 93, 94, 95, 111, 127], [79, 31]⟩
theorem state199_checked : filteredBlockTailCheck 4 3 5 3 bank initial state199 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state200 : FilteredScanState := ⟨[93, 94, 95, 111, 127], [93, 31]⟩
theorem state200_checked : filteredBlockTailCheck 4 3 5 3 bank initial state200 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state201 : FilteredScanState := ⟨[94, 95, 111, 127], [94, 31]⟩
theorem state201_checked : filteredBlockTailCheck 4 3 5 3 bank initial state201 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state202 : FilteredScanState := ⟨[95, 111, 127], [95, 31]⟩
theorem state202_checked : filteredBlockTailCheck 4 3 5 3 bank initial state202 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state203 : FilteredScanState := ⟨[], [111, 31]⟩
theorem state203_checked : filteredBlockTailCheck 4 3 5 3 bank initial state203 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state204 : FilteredScanState := ⟨[127], [127, 31]⟩
theorem state204_checked : filteredBlockTailCheck 4 3 5 3 bank initial state204 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state205 : FilteredScanState := ⟨[47, 63, 77, 78, 79, 92, 93, 94, 95, 111, 127], [47, 47]⟩
theorem state205_checked : filteredBlockTailCheck 4 3 5 3 bank initial state205 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state206 : FilteredScanState := ⟨[77, 78, 79, 93, 94, 95, 111], [63, 47]⟩
theorem state206_checked : filteredBlockTailCheck 4 3 5 3 bank initial state206 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state207 : FilteredScanState := ⟨[77, 79, 93, 95, 111, 127], [77, 47]⟩
theorem state207_checked : filteredBlockTailCheck 4 3 5 3 bank initial state207 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state208 : FilteredScanState := ⟨[78, 79, 94, 95, 111, 127], [78, 47]⟩
theorem state208_checked : filteredBlockTailCheck 4 3 5 3 bank initial state208 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state209 : FilteredScanState := ⟨[79, 93, 94, 95, 111, 127], [79, 47]⟩
theorem state209_checked : filteredBlockTailCheck 4 3 5 3 bank initial state209 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state210 : FilteredScanState := ⟨[92, 93, 94, 95, 127], [92, 47]⟩
theorem state210_checked : filteredBlockTailCheck 4 3 5 3 bank initial state210 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state211 : FilteredScanState := ⟨[93, 94, 95, 111, 127], [93, 47]⟩
theorem state211_checked : filteredBlockTailCheck 4 3 5 3 bank initial state211 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state212 : FilteredScanState := ⟨[94, 95, 111, 127], [94, 47]⟩
theorem state212_checked : filteredBlockTailCheck 4 3 5 3 bank initial state212 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state213 : FilteredScanState := ⟨[95, 111, 127], [95, 47]⟩
theorem state213_checked : filteredBlockTailCheck 4 3 5 3 bank initial state213 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state214 : FilteredScanState := ⟨[], [111, 47]⟩
theorem state214_checked : filteredBlockTailCheck 4 3 5 3 bank initial state214 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state215 : FilteredScanState := ⟨[127], [127, 47]⟩
theorem state215_checked : filteredBlockTailCheck 4 3 5 3 bank initial state215 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state216 : FilteredScanState := ⟨[77, 79, 93, 95, 111], [77, 63]⟩
theorem state216_checked : filteredBlockTailCheck 4 3 5 3 bank initial state216 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state217 : FilteredScanState := ⟨[78, 79, 94, 95, 111], [78, 63]⟩
theorem state217_checked : filteredBlockTailCheck 4 3 5 3 bank initial state217 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state218 : FilteredScanState := ⟨[79, 93, 94, 95, 111], [79, 63]⟩
theorem state218_checked : filteredBlockTailCheck 4 3 5 3 bank initial state218 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state219 : FilteredScanState := ⟨[93, 94, 95, 111], [93, 63]⟩
theorem state219_checked : filteredBlockTailCheck 4 3 5 3 bank initial state219 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state220 : FilteredScanState := ⟨[94, 95, 111], [94, 63]⟩
theorem state220_checked : filteredBlockTailCheck 4 3 5 3 bank initial state220 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state221 : FilteredScanState := ⟨[95, 111], [95, 63]⟩
theorem state221_checked : filteredBlockTailCheck 4 3 5 3 bank initial state221 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state222 : FilteredScanState := ⟨[], [111, 63]⟩
theorem state222_checked : filteredBlockTailCheck 4 3 5 3 bank initial state222 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state223 : FilteredScanState := ⟨[77, 79, 93, 95, 111, 127], [77, 77]⟩
theorem state223_checked : filteredBlockTailCheck 4 3 5 3 bank initial state223 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state224 : FilteredScanState := ⟨[79, 93, 95, 111, 127], [79, 77]⟩
theorem state224_checked : filteredBlockTailCheck 4 3 5 3 bank initial state224 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state225 : FilteredScanState := ⟨[93, 95, 111, 127], [93, 77]⟩
theorem state225_checked : filteredBlockTailCheck 4 3 5 3 bank initial state225 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state226 : FilteredScanState := ⟨[95, 111, 127], [95, 77]⟩
theorem state226_checked : filteredBlockTailCheck 4 3 5 3 bank initial state226 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state227 : FilteredScanState := ⟨[], [111, 77]⟩
theorem state227_checked : filteredBlockTailCheck 4 3 5 3 bank initial state227 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state228 : FilteredScanState := ⟨[127], [127, 77]⟩
theorem state228_checked : filteredBlockTailCheck 4 3 5 3 bank initial state228 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state229 : FilteredScanState := ⟨[78, 79, 94, 95, 111, 127], [78, 78]⟩
theorem state229_checked : filteredBlockTailCheck 4 3 5 3 bank initial state229 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state230 : FilteredScanState := ⟨[79, 94, 95, 111, 127], [79, 78]⟩
theorem state230_checked : filteredBlockTailCheck 4 3 5 3 bank initial state230 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state231 : FilteredScanState := ⟨[94, 95, 111, 127], [94, 78]⟩
theorem state231_checked : filteredBlockTailCheck 4 3 5 3 bank initial state231 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state232 : FilteredScanState := ⟨[95, 111, 127], [95, 78]⟩
theorem state232_checked : filteredBlockTailCheck 4 3 5 3 bank initial state232 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state233 : FilteredScanState := ⟨[], [111, 78]⟩
theorem state233_checked : filteredBlockTailCheck 4 3 5 3 bank initial state233 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state234 : FilteredScanState := ⟨[127], [127, 78]⟩
theorem state234_checked : filteredBlockTailCheck 4 3 5 3 bank initial state234 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state235 : FilteredScanState := ⟨[79, 93, 94, 95, 111, 127], [79, 79]⟩
theorem state235_checked : filteredBlockTailCheck 4 3 5 3 bank initial state235 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state236 : FilteredScanState := ⟨[93, 94, 95, 111, 127], [93, 79]⟩
theorem state236_checked : filteredBlockTailCheck 4 3 5 3 bank initial state236 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state237 : FilteredScanState := ⟨[94, 95, 111, 127], [94, 79]⟩
theorem state237_checked : filteredBlockTailCheck 4 3 5 3 bank initial state237 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state238 : FilteredScanState := ⟨[95, 111, 127], [95, 79]⟩
theorem state238_checked : filteredBlockTailCheck 4 3 5 3 bank initial state238 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state239 : FilteredScanState := ⟨[], [111, 79]⟩
theorem state239_checked : filteredBlockTailCheck 4 3 5 3 bank initial state239 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state240 : FilteredScanState := ⟨[127], [127, 79]⟩
theorem state240_checked : filteredBlockTailCheck 4 3 5 3 bank initial state240 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state241 : FilteredScanState := ⟨[92, 93, 94, 95, 127], [92, 92]⟩
theorem state241_checked : filteredBlockTailCheck 4 3 5 3 bank initial state241 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state242 : FilteredScanState := ⟨[93, 94, 95, 127], [93, 92]⟩
theorem state242_checked : filteredBlockTailCheck 4 3 5 3 bank initial state242 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state243 : FilteredScanState := ⟨[94, 95, 127], [94, 92]⟩
theorem state243_checked : filteredBlockTailCheck 4 3 5 3 bank initial state243 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state244 : FilteredScanState := ⟨[95, 127], [95, 92]⟩
theorem state244_checked : filteredBlockTailCheck 4 3 5 3 bank initial state244 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state245 : FilteredScanState := ⟨[127], [127, 92]⟩
theorem state245_checked : filteredBlockTailCheck 4 3 5 3 bank initial state245 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state246 : FilteredScanState := ⟨[93, 94, 95, 111, 127], [93, 93]⟩
theorem state246_checked : filteredBlockTailCheck 4 3 5 3 bank initial state246 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state247 : FilteredScanState := ⟨[94, 95, 111, 127], [94, 93]⟩
theorem state247_checked : filteredBlockTailCheck 4 3 5 3 bank initial state247 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state248 : FilteredScanState := ⟨[95, 111, 127], [95, 93]⟩
theorem state248_checked : filteredBlockTailCheck 4 3 5 3 bank initial state248 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state249 : FilteredScanState := ⟨[], [111, 93]⟩
theorem state249_checked : filteredBlockTailCheck 4 3 5 3 bank initial state249 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state250 : FilteredScanState := ⟨[127], [127, 93]⟩
theorem state250_checked : filteredBlockTailCheck 4 3 5 3 bank initial state250 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state251 : FilteredScanState := ⟨[94, 95, 111, 127], [94, 94]⟩
theorem state251_checked : filteredBlockTailCheck 4 3 5 3 bank initial state251 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state252 : FilteredScanState := ⟨[95, 111, 127], [95, 94]⟩
theorem state252_checked : filteredBlockTailCheck 4 3 5 3 bank initial state252 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state253 : FilteredScanState := ⟨[], [111, 94]⟩
theorem state253_checked : filteredBlockTailCheck 4 3 5 3 bank initial state253 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state254 : FilteredScanState := ⟨[127], [127, 94]⟩
theorem state254_checked : filteredBlockTailCheck 4 3 5 3 bank initial state254 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state255 : FilteredScanState := ⟨[95, 111, 127], [95, 95]⟩
theorem state255_checked : filteredBlockTailCheck 4 3 5 3 bank initial state255 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block075

end FiniteTopology.SortedLayerCatalogue.Shape435
