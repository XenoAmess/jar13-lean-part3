module

public import FiniteTopologySharpRise435GeometryBlock041Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block041

private def lowerCached : Rows := [0, 16, 96, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state274 : FilteredScanState := ⟨[77, 78, 79, 94, 95, 110, 111], [62, 46]⟩
theorem state274_checked : filteredBlockTailCheck 4 3 5 3 bank initial state274 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state275 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 110, 111, 127], [63, 46]⟩
theorem state275_checked : filteredBlockTailCheck 4 3 5 3 bank initial state275 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state276 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 46]⟩
theorem state276_checked : filteredBlockTailCheck 4 3 5 3 bank initial state276 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state277 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 46]⟩
theorem state277_checked : filteredBlockTailCheck 4 3 5 3 bank initial state277 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state278 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 46]⟩
theorem state278_checked : filteredBlockTailCheck 4 3 5 3 bank initial state278 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state279 : FilteredScanState := ⟨[110, 111], [94, 46]⟩
theorem state279_checked : filteredBlockTailCheck 4 3 5 3 bank initial state279 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state280 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 46]⟩
theorem state280_checked : filteredBlockTailCheck 4 3 5 3 bank initial state280 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state281 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 46]⟩
theorem state281_checked : filteredBlockTailCheck 4 3 5 3 bank initial state281 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state282 : FilteredScanState := ⟨[111, 126, 127], [111, 46]⟩
theorem state282_checked : filteredBlockTailCheck 4 3 5 3 bank initial state282 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state283 : FilteredScanState := ⟨[126, 127], [126, 46]⟩
theorem state283_checked : filteredBlockTailCheck 4 3 5 3 bank initial state283 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state284 : FilteredScanState := ⟨[127], [127, 46]⟩
theorem state284_checked : filteredBlockTailCheck 4 3 5 3 bank initial state284 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state285 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 94, 95, 109, 110, 111, 126, 127], [47, 47]⟩
theorem state285_checked : filteredBlockTailCheck 4 3 5 3 bank initial state285 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state286 : FilteredScanState := ⟨[77, 78, 79, 94, 95, 110, 111], [62, 47]⟩
theorem state286_checked : filteredBlockTailCheck 4 3 5 3 bank initial state286 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state287 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 109, 110, 111, 127], [63, 47]⟩
theorem state287_checked : filteredBlockTailCheck 4 3 5 3 bank initial state287 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state288 : FilteredScanState := ⟨[77, 79, 95, 109, 111, 127], [77, 47]⟩
theorem state288_checked : filteredBlockTailCheck 4 3 5 3 bank initial state288 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state289 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 47]⟩
theorem state289_checked : filteredBlockTailCheck 4 3 5 3 bank initial state289 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state290 : FilteredScanState := ⟨[79, 94, 95, 109, 110, 111, 126, 127], [79, 47]⟩
theorem state290_checked : filteredBlockTailCheck 4 3 5 3 bank initial state290 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state291 : FilteredScanState := ⟨[110, 111], [94, 47]⟩
theorem state291_checked : filteredBlockTailCheck 4 3 5 3 bank initial state291 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state292 : FilteredScanState := ⟨[95, 109, 110, 111, 127], [95, 47]⟩
theorem state292_checked : filteredBlockTailCheck 4 3 5 3 bank initial state292 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state293 : FilteredScanState := ⟨[109, 110, 111, 126, 127], [109, 47]⟩
theorem state293_checked : filteredBlockTailCheck 4 3 5 3 bank initial state293 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state294 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 47]⟩
theorem state294_checked : filteredBlockTailCheck 4 3 5 3 bank initial state294 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state295 : FilteredScanState := ⟨[111, 126, 127], [111, 47]⟩
theorem state295_checked : filteredBlockTailCheck 4 3 5 3 bank initial state295 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state296 : FilteredScanState := ⟨[126, 127], [126, 47]⟩
theorem state296_checked : filteredBlockTailCheck 4 3 5 3 bank initial state296 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state297 : FilteredScanState := ⟨[127], [127, 47]⟩
theorem state297_checked : filteredBlockTailCheck 4 3 5 3 bank initial state297 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state298 : FilteredScanState := ⟨[77, 79, 95, 111], [77, 62]⟩
theorem state298_checked : filteredBlockTailCheck 4 3 5 3 bank initial state298 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state299 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111], [78, 62]⟩
theorem state299_checked : filteredBlockTailCheck 4 3 5 3 bank initial state299 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state300 : FilteredScanState := ⟨[79, 94, 95, 110, 111], [79, 62]⟩
theorem state300_checked : filteredBlockTailCheck 4 3 5 3 bank initial state300 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state301 : FilteredScanState := ⟨[110, 111], [94, 62]⟩
theorem state301_checked : filteredBlockTailCheck 4 3 5 3 bank initial state301 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state302 : FilteredScanState := ⟨[95, 110, 111], [95, 62]⟩
theorem state302_checked : filteredBlockTailCheck 4 3 5 3 bank initial state302 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state303 : FilteredScanState := ⟨[110, 111], [110, 62]⟩
theorem state303_checked : filteredBlockTailCheck 4 3 5 3 bank initial state303 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state304 : FilteredScanState := ⟨[111], [111, 62]⟩
theorem state304_checked : filteredBlockTailCheck 4 3 5 3 bank initial state304 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state305 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 109, 110, 111, 127], [63, 63]⟩
theorem state305_checked : filteredBlockTailCheck 4 3 5 3 bank initial state305 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state306 : FilteredScanState := ⟨[77, 79, 95, 109, 111, 127], [77, 63]⟩
theorem state306_checked : filteredBlockTailCheck 4 3 5 3 bank initial state306 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state307 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 127], [78, 63]⟩
theorem state307_checked : filteredBlockTailCheck 4 3 5 3 bank initial state307 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state308 : FilteredScanState := ⟨[79, 94, 95, 109, 110, 111, 127], [79, 63]⟩
theorem state308_checked : filteredBlockTailCheck 4 3 5 3 bank initial state308 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state309 : FilteredScanState := ⟨[110, 111], [94, 63]⟩
theorem state309_checked : filteredBlockTailCheck 4 3 5 3 bank initial state309 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state310 : FilteredScanState := ⟨[95, 109, 110, 111, 127], [95, 63]⟩
theorem state310_checked : filteredBlockTailCheck 4 3 5 3 bank initial state310 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state311 : FilteredScanState := ⟨[109, 110, 111, 127], [109, 63]⟩
theorem state311_checked : filteredBlockTailCheck 4 3 5 3 bank initial state311 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state312 : FilteredScanState := ⟨[110, 111, 127], [110, 63]⟩
theorem state312_checked : filteredBlockTailCheck 4 3 5 3 bank initial state312 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state313 : FilteredScanState := ⟨[111, 127], [111, 63]⟩
theorem state313_checked : filteredBlockTailCheck 4 3 5 3 bank initial state313 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state314 : FilteredScanState := ⟨[127], [127, 63]⟩
theorem state314_checked : filteredBlockTailCheck 4 3 5 3 bank initial state314 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state315 : FilteredScanState := ⟨[77, 79, 95, 109, 111, 127], [77, 77]⟩
theorem state315_checked : filteredBlockTailCheck 4 3 5 3 bank initial state315 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state316 : FilteredScanState := ⟨[79, 95, 109, 111, 127], [79, 77]⟩
theorem state316_checked : filteredBlockTailCheck 4 3 5 3 bank initial state316 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state317 : FilteredScanState := ⟨[95, 109, 111, 127], [95, 77]⟩
theorem state317_checked : filteredBlockTailCheck 4 3 5 3 bank initial state317 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state318 : FilteredScanState := ⟨[109, 111, 127], [109, 77]⟩
theorem state318_checked : filteredBlockTailCheck 4 3 5 3 bank initial state318 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state319 : FilteredScanState := ⟨[111, 127], [111, 77]⟩
theorem state319_checked : filteredBlockTailCheck 4 3 5 3 bank initial state319 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state320 : FilteredScanState := ⟨[127], [127, 77]⟩
theorem state320_checked : filteredBlockTailCheck 4 3 5 3 bank initial state320 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state321 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 78]⟩
theorem state321_checked : filteredBlockTailCheck 4 3 5 3 bank initial state321 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state322 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 78]⟩
theorem state322_checked : filteredBlockTailCheck 4 3 5 3 bank initial state322 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state323 : FilteredScanState := ⟨[110, 111], [94, 78]⟩
theorem state323_checked : filteredBlockTailCheck 4 3 5 3 bank initial state323 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state324 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 78]⟩
theorem state324_checked : filteredBlockTailCheck 4 3 5 3 bank initial state324 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state325 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 78]⟩
theorem state325_checked : filteredBlockTailCheck 4 3 5 3 bank initial state325 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state326 : FilteredScanState := ⟨[111, 126, 127], [111, 78]⟩
theorem state326_checked : filteredBlockTailCheck 4 3 5 3 bank initial state326 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state327 : FilteredScanState := ⟨[126, 127], [126, 78]⟩
theorem state327_checked : filteredBlockTailCheck 4 3 5 3 bank initial state327 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state328 : FilteredScanState := ⟨[127], [127, 78]⟩
theorem state328_checked : filteredBlockTailCheck 4 3 5 3 bank initial state328 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state329 : FilteredScanState := ⟨[79, 94, 95, 109, 110, 111, 126, 127], [79, 79]⟩
theorem state329_checked : filteredBlockTailCheck 4 3 5 3 bank initial state329 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state330 : FilteredScanState := ⟨[110, 111], [94, 79]⟩
theorem state330_checked : filteredBlockTailCheck 4 3 5 3 bank initial state330 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state331 : FilteredScanState := ⟨[95, 109, 110, 111, 127], [95, 79]⟩
theorem state331_checked : filteredBlockTailCheck 4 3 5 3 bank initial state331 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state332 : FilteredScanState := ⟨[109, 110, 111, 126, 127], [109, 79]⟩
theorem state332_checked : filteredBlockTailCheck 4 3 5 3 bank initial state332 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state333 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 79]⟩
theorem state333_checked : filteredBlockTailCheck 4 3 5 3 bank initial state333 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state334 : FilteredScanState := ⟨[111, 126, 127], [111, 79]⟩
theorem state334_checked : filteredBlockTailCheck 4 3 5 3 bank initial state334 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state335 : FilteredScanState := ⟨[126, 127], [126, 79]⟩
theorem state335_checked : filteredBlockTailCheck 4 3 5 3 bank initial state335 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state336 : FilteredScanState := ⟨[127], [127, 79]⟩
theorem state336_checked : filteredBlockTailCheck 4 3 5 3 bank initial state336 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state337 : FilteredScanState := ⟨[110, 111], [110, 94]⟩
theorem state337_checked : filteredBlockTailCheck 4 3 5 3 bank initial state337 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block041

end FiniteTopology.SortedLayerCatalogue.Shape435
