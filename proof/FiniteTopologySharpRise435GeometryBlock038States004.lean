module

public import FiniteTopologySharpRise435GeometryBlock038Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block038

private def lowerCached : Rows := [32, 48, 64, 80, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state226 : FilteredScanState := ⟨[78, 79, 94, 95, 111, 127], [78, 39]⟩
theorem state226_checked : filteredBlockTailCheck 4 3 5 3 bank initial state226 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state227 : FilteredScanState := ⟨[79, 94, 95, 111, 127], [79, 39]⟩
theorem state227_checked : filteredBlockTailCheck 4 3 5 3 bank initial state227 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state228 : FilteredScanState := ⟨[111], [94, 39]⟩
theorem state228_checked : filteredBlockTailCheck 4 3 5 3 bank initial state228 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state229 : FilteredScanState := ⟨[95, 111, 127], [95, 39]⟩
theorem state229_checked : filteredBlockTailCheck 4 3 5 3 bank initial state229 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state230 : FilteredScanState := ⟨[111, 127], [111, 39]⟩
theorem state230_checked : filteredBlockTailCheck 4 3 5 3 bank initial state230 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state231 : FilteredScanState := ⟨[], [127, 39]⟩
theorem state231_checked : filteredBlockTailCheck 4 3 5 3 bank initial state231 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state232 : FilteredScanState := ⟨[43, 47, 59, 63, 77, 78, 79, 94, 95, 111, 127], [43, 43]⟩
theorem state232_checked : filteredBlockTailCheck 4 3 5 3 bank initial state232 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state233 : FilteredScanState := ⟨[47, 59, 63, 77, 78, 79, 94, 95, 111, 127], [47, 43]⟩
theorem state233_checked : filteredBlockTailCheck 4 3 5 3 bank initial state233 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state234 : FilteredScanState := ⟨[77, 78, 79, 95, 111], [59, 43]⟩
theorem state234_checked : filteredBlockTailCheck 4 3 5 3 bank initial state234 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state235 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 111, 127], [63, 43]⟩
theorem state235_checked : filteredBlockTailCheck 4 3 5 3 bank initial state235 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state236 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 43]⟩
theorem state236_checked : filteredBlockTailCheck 4 3 5 3 bank initial state236 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state237 : FilteredScanState := ⟨[78, 79, 94, 95, 111, 127], [78, 43]⟩
theorem state237_checked : filteredBlockTailCheck 4 3 5 3 bank initial state237 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state238 : FilteredScanState := ⟨[79, 94, 95, 111, 127], [79, 43]⟩
theorem state238_checked : filteredBlockTailCheck 4 3 5 3 bank initial state238 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state239 : FilteredScanState := ⟨[111], [94, 43]⟩
theorem state239_checked : filteredBlockTailCheck 4 3 5 3 bank initial state239 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state240 : FilteredScanState := ⟨[95, 111, 127], [95, 43]⟩
theorem state240_checked : filteredBlockTailCheck 4 3 5 3 bank initial state240 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state241 : FilteredScanState := ⟨[111, 127], [111, 43]⟩
theorem state241_checked : filteredBlockTailCheck 4 3 5 3 bank initial state241 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state242 : FilteredScanState := ⟨[], [127, 43]⟩
theorem state242_checked : filteredBlockTailCheck 4 3 5 3 bank initial state242 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state243 : FilteredScanState := ⟨[47, 59, 63, 77, 78, 79, 94, 95, 111, 127], [47, 47]⟩
theorem state243_checked : filteredBlockTailCheck 4 3 5 3 bank initial state243 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state244 : FilteredScanState := ⟨[77, 78, 79, 95, 111], [59, 47]⟩
theorem state244_checked : filteredBlockTailCheck 4 3 5 3 bank initial state244 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state245 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 111, 127], [63, 47]⟩
theorem state245_checked : filteredBlockTailCheck 4 3 5 3 bank initial state245 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state246 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 47]⟩
theorem state246_checked : filteredBlockTailCheck 4 3 5 3 bank initial state246 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state247 : FilteredScanState := ⟨[78, 79, 94, 95, 111, 127], [78, 47]⟩
theorem state247_checked : filteredBlockTailCheck 4 3 5 3 bank initial state247 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state248 : FilteredScanState := ⟨[79, 94, 95, 111, 127], [79, 47]⟩
theorem state248_checked : filteredBlockTailCheck 4 3 5 3 bank initial state248 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state249 : FilteredScanState := ⟨[111], [94, 47]⟩
theorem state249_checked : filteredBlockTailCheck 4 3 5 3 bank initial state249 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state250 : FilteredScanState := ⟨[95, 111, 127], [95, 47]⟩
theorem state250_checked : filteredBlockTailCheck 4 3 5 3 bank initial state250 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state251 : FilteredScanState := ⟨[111, 127], [111, 47]⟩
theorem state251_checked : filteredBlockTailCheck 4 3 5 3 bank initial state251 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state252 : FilteredScanState := ⟨[], [127, 47]⟩
theorem state252_checked : filteredBlockTailCheck 4 3 5 3 bank initial state252 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state253 : FilteredScanState := ⟨[77, 79, 95, 111], [77, 59]⟩
theorem state253_checked : filteredBlockTailCheck 4 3 5 3 bank initial state253 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state254 : FilteredScanState := ⟨[78, 79, 95, 111], [78, 59]⟩
theorem state254_checked : filteredBlockTailCheck 4 3 5 3 bank initial state254 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state255 : FilteredScanState := ⟨[79, 95, 111], [79, 59]⟩
theorem state255_checked : filteredBlockTailCheck 4 3 5 3 bank initial state255 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state256 : FilteredScanState := ⟨[95, 111], [95, 59]⟩
theorem state256_checked : filteredBlockTailCheck 4 3 5 3 bank initial state256 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state257 : FilteredScanState := ⟨[111], [111, 59]⟩
theorem state257_checked : filteredBlockTailCheck 4 3 5 3 bank initial state257 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state258 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 111, 127], [63, 63]⟩
theorem state258_checked : filteredBlockTailCheck 4 3 5 3 bank initial state258 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state259 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 63]⟩
theorem state259_checked : filteredBlockTailCheck 4 3 5 3 bank initial state259 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state260 : FilteredScanState := ⟨[78, 79, 94, 95, 111, 127], [78, 63]⟩
theorem state260_checked : filteredBlockTailCheck 4 3 5 3 bank initial state260 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state261 : FilteredScanState := ⟨[79, 94, 95, 111, 127], [79, 63]⟩
theorem state261_checked : filteredBlockTailCheck 4 3 5 3 bank initial state261 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state262 : FilteredScanState := ⟨[111], [94, 63]⟩
theorem state262_checked : filteredBlockTailCheck 4 3 5 3 bank initial state262 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state263 : FilteredScanState := ⟨[95, 111, 127], [95, 63]⟩
theorem state263_checked : filteredBlockTailCheck 4 3 5 3 bank initial state263 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state264 : FilteredScanState := ⟨[111, 127], [111, 63]⟩
theorem state264_checked : filteredBlockTailCheck 4 3 5 3 bank initial state264 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state265 : FilteredScanState := ⟨[], [127, 63]⟩
theorem state265_checked : filteredBlockTailCheck 4 3 5 3 bank initial state265 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state266 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 77]⟩
theorem state266_checked : filteredBlockTailCheck 4 3 5 3 bank initial state266 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state267 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 77]⟩
theorem state267_checked : filteredBlockTailCheck 4 3 5 3 bank initial state267 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state268 : FilteredScanState := ⟨[95, 111, 127], [95, 77]⟩
theorem state268_checked : filteredBlockTailCheck 4 3 5 3 bank initial state268 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state269 : FilteredScanState := ⟨[111, 127], [111, 77]⟩
theorem state269_checked : filteredBlockTailCheck 4 3 5 3 bank initial state269 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state270 : FilteredScanState := ⟨[], [127, 77]⟩
theorem state270_checked : filteredBlockTailCheck 4 3 5 3 bank initial state270 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state271 : FilteredScanState := ⟨[78, 79, 94, 95, 111, 127], [78, 78]⟩
theorem state271_checked : filteredBlockTailCheck 4 3 5 3 bank initial state271 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state272 : FilteredScanState := ⟨[79, 94, 95, 111, 127], [79, 78]⟩
theorem state272_checked : filteredBlockTailCheck 4 3 5 3 bank initial state272 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state273 : FilteredScanState := ⟨[111], [94, 78]⟩
theorem state273_checked : filteredBlockTailCheck 4 3 5 3 bank initial state273 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state274 : FilteredScanState := ⟨[95, 111, 127], [95, 78]⟩
theorem state274_checked : filteredBlockTailCheck 4 3 5 3 bank initial state274 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state275 : FilteredScanState := ⟨[111, 127], [111, 78]⟩
theorem state275_checked : filteredBlockTailCheck 4 3 5 3 bank initial state275 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state276 : FilteredScanState := ⟨[], [127, 78]⟩
theorem state276_checked : filteredBlockTailCheck 4 3 5 3 bank initial state276 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state277 : FilteredScanState := ⟨[79, 94, 95, 111, 127], [79, 79]⟩
theorem state277_checked : filteredBlockTailCheck 4 3 5 3 bank initial state277 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state278 : FilteredScanState := ⟨[111], [94, 79]⟩
theorem state278_checked : filteredBlockTailCheck 4 3 5 3 bank initial state278 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state279 : FilteredScanState := ⟨[95, 111, 127], [95, 79]⟩
theorem state279_checked : filteredBlockTailCheck 4 3 5 3 bank initial state279 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state280 : FilteredScanState := ⟨[111, 127], [111, 79]⟩
theorem state280_checked : filteredBlockTailCheck 4 3 5 3 bank initial state280 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state281 : FilteredScanState := ⟨[], [127, 79]⟩
theorem state281_checked : filteredBlockTailCheck 4 3 5 3 bank initial state281 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state282 : FilteredScanState := ⟨[111], [111, 94]⟩
theorem state282_checked : filteredBlockTailCheck 4 3 5 3 bank initial state282 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state283 : FilteredScanState := ⟨[95, 111, 127], [95, 95]⟩
theorem state283_checked : filteredBlockTailCheck 4 3 5 3 bank initial state283 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state284 : FilteredScanState := ⟨[111, 127], [111, 95]⟩
theorem state284_checked : filteredBlockTailCheck 4 3 5 3 bank initial state284 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state285 : FilteredScanState := ⟨[], [127, 95]⟩
theorem state285_checked : filteredBlockTailCheck 4 3 5 3 bank initial state285 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state286 : FilteredScanState := ⟨[111, 127], [111, 111]⟩
theorem state286_checked : filteredBlockTailCheck 4 3 5 3 bank initial state286 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state287 : FilteredScanState := ⟨[], [127, 111]⟩
theorem state287_checked : filteredBlockTailCheck 4 3 5 3 bank initial state287 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block038

end FiniteTopology.SortedLayerCatalogue.Shape435
