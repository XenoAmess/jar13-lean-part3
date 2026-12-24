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

def state230 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [46, 31]⟩
theorem state230_checked : filteredBlockTailCheck 4 3 5 3 bank initial state230 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state231 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [47, 31]⟩
theorem state231_checked : filteredBlockTailCheck 4 3 5 3 bank initial state231 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state232 : FilteredScanState := ⟨[77, 78, 79, 94, 95, 110, 111], [62, 31]⟩
theorem state232_checked : filteredBlockTailCheck 4 3 5 3 bank initial state232 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state233 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 127], [63, 31]⟩
theorem state233_checked : filteredBlockTailCheck 4 3 5 3 bank initial state233 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state234 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 31]⟩
theorem state234_checked : filteredBlockTailCheck 4 3 5 3 bank initial state234 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state235 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 31]⟩
theorem state235_checked : filteredBlockTailCheck 4 3 5 3 bank initial state235 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state236 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 31]⟩
theorem state236_checked : filteredBlockTailCheck 4 3 5 3 bank initial state236 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state237 : FilteredScanState := ⟨[110, 111], [94, 31]⟩
theorem state237_checked : filteredBlockTailCheck 4 3 5 3 bank initial state237 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state238 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 31]⟩
theorem state238_checked : filteredBlockTailCheck 4 3 5 3 bank initial state238 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state239 : FilteredScanState := ⟨[], [110, 31]⟩
theorem state239_checked : filteredBlockTailCheck 4 3 5 3 bank initial state239 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state240 : FilteredScanState := ⟨[111, 127], [111, 31]⟩
theorem state240_checked : filteredBlockTailCheck 4 3 5 3 bank initial state240 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state241 : FilteredScanState := ⟨[126, 127], [126, 31]⟩
theorem state241_checked : filteredBlockTailCheck 4 3 5 3 bank initial state241 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state242 : FilteredScanState := ⟨[127], [127, 31]⟩
theorem state242_checked : filteredBlockTailCheck 4 3 5 3 bank initial state242 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state243 : FilteredScanState := ⟨[43, 47, 63, 77, 78, 79, 94, 95, 111, 127], [43, 43]⟩
theorem state243_checked : filteredBlockTailCheck 4 3 5 3 bank initial state243 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state244 : FilteredScanState := ⟨[47, 63, 77, 78, 79, 94, 95, 111, 127], [47, 43]⟩
theorem state244_checked : filteredBlockTailCheck 4 3 5 3 bank initial state244 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state245 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 111, 127], [63, 43]⟩
theorem state245_checked : filteredBlockTailCheck 4 3 5 3 bank initial state245 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state246 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 43]⟩
theorem state246_checked : filteredBlockTailCheck 4 3 5 3 bank initial state246 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state247 : FilteredScanState := ⟨[78, 79, 94, 95, 111, 127], [78, 43]⟩
theorem state247_checked : filteredBlockTailCheck 4 3 5 3 bank initial state247 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state248 : FilteredScanState := ⟨[79, 94, 95, 111, 127], [79, 43]⟩
theorem state248_checked : filteredBlockTailCheck 4 3 5 3 bank initial state248 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state249 : FilteredScanState := ⟨[111], [94, 43]⟩
theorem state249_checked : filteredBlockTailCheck 4 3 5 3 bank initial state249 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state250 : FilteredScanState := ⟨[95, 111, 127], [95, 43]⟩
theorem state250_checked : filteredBlockTailCheck 4 3 5 3 bank initial state250 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state251 : FilteredScanState := ⟨[111, 127], [111, 43]⟩
theorem state251_checked : filteredBlockTailCheck 4 3 5 3 bank initial state251 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state252 : FilteredScanState := ⟨[127], [127, 43]⟩
theorem state252_checked : filteredBlockTailCheck 4 3 5 3 bank initial state252 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state253 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [46, 46]⟩
theorem state253_checked : filteredBlockTailCheck 4 3 5 3 bank initial state253 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state254 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [47, 46]⟩
theorem state254_checked : filteredBlockTailCheck 4 3 5 3 bank initial state254 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state255 : FilteredScanState := ⟨[77, 78, 79, 94, 95, 110, 111], [62, 46]⟩
theorem state255_checked : filteredBlockTailCheck 4 3 5 3 bank initial state255 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state256 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 127], [63, 46]⟩
theorem state256_checked : filteredBlockTailCheck 4 3 5 3 bank initial state256 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state257 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 46]⟩
theorem state257_checked : filteredBlockTailCheck 4 3 5 3 bank initial state257 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state258 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 46]⟩
theorem state258_checked : filteredBlockTailCheck 4 3 5 3 bank initial state258 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state259 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 46]⟩
theorem state259_checked : filteredBlockTailCheck 4 3 5 3 bank initial state259 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state260 : FilteredScanState := ⟨[110, 111], [94, 46]⟩
theorem state260_checked : filteredBlockTailCheck 4 3 5 3 bank initial state260 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state261 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 46]⟩
theorem state261_checked : filteredBlockTailCheck 4 3 5 3 bank initial state261 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state262 : FilteredScanState := ⟨[], [110, 46]⟩
theorem state262_checked : filteredBlockTailCheck 4 3 5 3 bank initial state262 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state263 : FilteredScanState := ⟨[111, 127], [111, 46]⟩
theorem state263_checked : filteredBlockTailCheck 4 3 5 3 bank initial state263 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state264 : FilteredScanState := ⟨[126, 127], [126, 46]⟩
theorem state264_checked : filteredBlockTailCheck 4 3 5 3 bank initial state264 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state265 : FilteredScanState := ⟨[127], [127, 46]⟩
theorem state265_checked : filteredBlockTailCheck 4 3 5 3 bank initial state265 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state266 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [47, 47]⟩
theorem state266_checked : filteredBlockTailCheck 4 3 5 3 bank initial state266 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state267 : FilteredScanState := ⟨[77, 78, 79, 94, 95, 110, 111], [62, 47]⟩
theorem state267_checked : filteredBlockTailCheck 4 3 5 3 bank initial state267 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state268 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 127], [63, 47]⟩
theorem state268_checked : filteredBlockTailCheck 4 3 5 3 bank initial state268 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state269 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 47]⟩
theorem state269_checked : filteredBlockTailCheck 4 3 5 3 bank initial state269 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block019

end FiniteTopology.SortedLayerCatalogue.Shape435
