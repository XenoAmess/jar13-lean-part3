module

public import FiniteTopologySharpRise435GeometryBlock132Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block132

private def lowerCached : Rows := [0, 16, 112, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state256 : FilteredScanState := ⟨[63, 77, 78, 79, 95, 109, 110, 111, 126, 127], [63, 63]⟩
theorem state256_checked : filteredBlockTailCheck 4 3 5 3 bank initial state256 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state257 : FilteredScanState := ⟨[77, 79, 95, 109, 111, 127], [77, 63]⟩
theorem state257_checked : filteredBlockTailCheck 4 3 5 3 bank initial state257 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state258 : FilteredScanState := ⟨[78, 79, 95, 110, 111, 126, 127], [78, 63]⟩
theorem state258_checked : filteredBlockTailCheck 4 3 5 3 bank initial state258 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state259 : FilteredScanState := ⟨[79, 95, 109, 110, 111, 126, 127], [79, 63]⟩
theorem state259_checked : filteredBlockTailCheck 4 3 5 3 bank initial state259 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state260 : FilteredScanState := ⟨[95, 109, 110, 111, 126, 127], [95, 63]⟩
theorem state260_checked : filteredBlockTailCheck 4 3 5 3 bank initial state260 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state261 : FilteredScanState := ⟨[109, 110, 111, 126, 127], [109, 63]⟩
theorem state261_checked : filteredBlockTailCheck 4 3 5 3 bank initial state261 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state262 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 63]⟩
theorem state262_checked : filteredBlockTailCheck 4 3 5 3 bank initial state262 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state263 : FilteredScanState := ⟨[111, 126, 127], [111, 63]⟩
theorem state263_checked : filteredBlockTailCheck 4 3 5 3 bank initial state263 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state264 : FilteredScanState := ⟨[126, 127], [126, 63]⟩
theorem state264_checked : filteredBlockTailCheck 4 3 5 3 bank initial state264 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state265 : FilteredScanState := ⟨[127], [127, 63]⟩
theorem state265_checked : filteredBlockTailCheck 4 3 5 3 bank initial state265 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state266 : FilteredScanState := ⟨[77, 79, 95, 109, 111, 127], [77, 77]⟩
theorem state266_checked : filteredBlockTailCheck 4 3 5 3 bank initial state266 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state267 : FilteredScanState := ⟨[79, 95, 109, 111, 127], [79, 77]⟩
theorem state267_checked : filteredBlockTailCheck 4 3 5 3 bank initial state267 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state268 : FilteredScanState := ⟨[95, 109, 111, 127], [95, 77]⟩
theorem state268_checked : filteredBlockTailCheck 4 3 5 3 bank initial state268 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state269 : FilteredScanState := ⟨[109, 111, 127], [109, 77]⟩
theorem state269_checked : filteredBlockTailCheck 4 3 5 3 bank initial state269 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state270 : FilteredScanState := ⟨[111, 127], [111, 77]⟩
theorem state270_checked : filteredBlockTailCheck 4 3 5 3 bank initial state270 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state271 : FilteredScanState := ⟨[127], [127, 77]⟩
theorem state271_checked : filteredBlockTailCheck 4 3 5 3 bank initial state271 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state272 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 78]⟩
theorem state272_checked : filteredBlockTailCheck 4 3 5 3 bank initial state272 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state273 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 78]⟩
theorem state273_checked : filteredBlockTailCheck 4 3 5 3 bank initial state273 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state274 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 78]⟩
theorem state274_checked : filteredBlockTailCheck 4 3 5 3 bank initial state274 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state275 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 78]⟩
theorem state275_checked : filteredBlockTailCheck 4 3 5 3 bank initial state275 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state276 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 78]⟩
theorem state276_checked : filteredBlockTailCheck 4 3 5 3 bank initial state276 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state277 : FilteredScanState := ⟨[111, 126, 127], [111, 78]⟩
theorem state277_checked : filteredBlockTailCheck 4 3 5 3 bank initial state277 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state278 : FilteredScanState := ⟨[126, 127], [126, 78]⟩
theorem state278_checked : filteredBlockTailCheck 4 3 5 3 bank initial state278 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state279 : FilteredScanState := ⟨[127], [127, 78]⟩
theorem state279_checked : filteredBlockTailCheck 4 3 5 3 bank initial state279 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state280 : FilteredScanState := ⟨[79, 94, 95, 109, 110, 111, 126, 127], [79, 79]⟩
theorem state280_checked : filteredBlockTailCheck 4 3 5 3 bank initial state280 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state281 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 79]⟩
theorem state281_checked : filteredBlockTailCheck 4 3 5 3 bank initial state281 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state282 : FilteredScanState := ⟨[95, 109, 110, 111, 126, 127], [95, 79]⟩
theorem state282_checked : filteredBlockTailCheck 4 3 5 3 bank initial state282 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state283 : FilteredScanState := ⟨[109, 110, 111, 126, 127], [109, 79]⟩
theorem state283_checked : filteredBlockTailCheck 4 3 5 3 bank initial state283 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state284 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 79]⟩
theorem state284_checked : filteredBlockTailCheck 4 3 5 3 bank initial state284 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state285 : FilteredScanState := ⟨[111, 126, 127], [111, 79]⟩
theorem state285_checked : filteredBlockTailCheck 4 3 5 3 bank initial state285 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state286 : FilteredScanState := ⟨[126, 127], [126, 79]⟩
theorem state286_checked : filteredBlockTailCheck 4 3 5 3 bank initial state286 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state287 : FilteredScanState := ⟨[127], [127, 79]⟩
theorem state287_checked : filteredBlockTailCheck 4 3 5 3 bank initial state287 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state288 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 94]⟩
theorem state288_checked : filteredBlockTailCheck 4 3 5 3 bank initial state288 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state289 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 94]⟩
theorem state289_checked : filteredBlockTailCheck 4 3 5 3 bank initial state289 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state290 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 94]⟩
theorem state290_checked : filteredBlockTailCheck 4 3 5 3 bank initial state290 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state291 : FilteredScanState := ⟨[111, 126, 127], [111, 94]⟩
theorem state291_checked : filteredBlockTailCheck 4 3 5 3 bank initial state291 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state292 : FilteredScanState := ⟨[126, 127], [126, 94]⟩
theorem state292_checked : filteredBlockTailCheck 4 3 5 3 bank initial state292 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state293 : FilteredScanState := ⟨[127], [127, 94]⟩
theorem state293_checked : filteredBlockTailCheck 4 3 5 3 bank initial state293 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state294 : FilteredScanState := ⟨[95, 109, 110, 111, 126, 127], [95, 95]⟩
theorem state294_checked : filteredBlockTailCheck 4 3 5 3 bank initial state294 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state295 : FilteredScanState := ⟨[109, 110, 111, 126, 127], [109, 95]⟩
theorem state295_checked : filteredBlockTailCheck 4 3 5 3 bank initial state295 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state296 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 95]⟩
theorem state296_checked : filteredBlockTailCheck 4 3 5 3 bank initial state296 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state297 : FilteredScanState := ⟨[111, 126, 127], [111, 95]⟩
theorem state297_checked : filteredBlockTailCheck 4 3 5 3 bank initial state297 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state298 : FilteredScanState := ⟨[126, 127], [126, 95]⟩
theorem state298_checked : filteredBlockTailCheck 4 3 5 3 bank initial state298 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state299 : FilteredScanState := ⟨[127], [127, 95]⟩
theorem state299_checked : filteredBlockTailCheck 4 3 5 3 bank initial state299 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state300 : FilteredScanState := ⟨[108, 109, 110, 111, 126, 127], [108, 108]⟩
theorem state300_checked : filteredBlockTailCheck 4 3 5 3 bank initial state300 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state301 : FilteredScanState := ⟨[109, 110, 111, 126, 127], [109, 108]⟩
theorem state301_checked : filteredBlockTailCheck 4 3 5 3 bank initial state301 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state302 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 108]⟩
theorem state302_checked : filteredBlockTailCheck 4 3 5 3 bank initial state302 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state303 : FilteredScanState := ⟨[111, 126, 127], [111, 108]⟩
theorem state303_checked : filteredBlockTailCheck 4 3 5 3 bank initial state303 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state304 : FilteredScanState := ⟨[126, 127], [126, 108]⟩
theorem state304_checked : filteredBlockTailCheck 4 3 5 3 bank initial state304 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state305 : FilteredScanState := ⟨[127], [127, 108]⟩
theorem state305_checked : filteredBlockTailCheck 4 3 5 3 bank initial state305 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state306 : FilteredScanState := ⟨[109, 110, 111, 126, 127], [109, 109]⟩
theorem state306_checked : filteredBlockTailCheck 4 3 5 3 bank initial state306 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state307 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 109]⟩
theorem state307_checked : filteredBlockTailCheck 4 3 5 3 bank initial state307 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state308 : FilteredScanState := ⟨[111, 126, 127], [111, 109]⟩
theorem state308_checked : filteredBlockTailCheck 4 3 5 3 bank initial state308 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state309 : FilteredScanState := ⟨[126, 127], [126, 109]⟩
theorem state309_checked : filteredBlockTailCheck 4 3 5 3 bank initial state309 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state310 : FilteredScanState := ⟨[127], [127, 109]⟩
theorem state310_checked : filteredBlockTailCheck 4 3 5 3 bank initial state310 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state311 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 110]⟩
theorem state311_checked : filteredBlockTailCheck 4 3 5 3 bank initial state311 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state312 : FilteredScanState := ⟨[111, 126, 127], [111, 110]⟩
theorem state312_checked : filteredBlockTailCheck 4 3 5 3 bank initial state312 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state313 : FilteredScanState := ⟨[126, 127], [126, 110]⟩
theorem state313_checked : filteredBlockTailCheck 4 3 5 3 bank initial state313 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state314 : FilteredScanState := ⟨[127], [127, 110]⟩
theorem state314_checked : filteredBlockTailCheck 4 3 5 3 bank initial state314 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state315 : FilteredScanState := ⟨[111, 126, 127], [111, 111]⟩
theorem state315_checked : filteredBlockTailCheck 4 3 5 3 bank initial state315 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state316 : FilteredScanState := ⟨[126, 127], [126, 111]⟩
theorem state316_checked : filteredBlockTailCheck 4 3 5 3 bank initial state316 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state317 : FilteredScanState := ⟨[127], [127, 111]⟩
theorem state317_checked : filteredBlockTailCheck 4 3 5 3 bank initial state317 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state318 : FilteredScanState := ⟨[126, 127], [126, 126]⟩
theorem state318_checked : filteredBlockTailCheck 4 3 5 3 bank initial state318 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state319 : FilteredScanState := ⟨[127], [127, 126]⟩
theorem state319_checked : filteredBlockTailCheck 4 3 5 3 bank initial state319 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block132

end FiniteTopology.SortedLayerCatalogue.Shape435
