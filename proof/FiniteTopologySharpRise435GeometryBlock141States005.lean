module

public import FiniteTopologySharpRise435GeometryBlock141Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block141

private def lowerCached : Rows := [0, 48, 112, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state178 : FilteredScanState := ⟨[63, 77, 78, 79, 95, 111, 127], [63, 47]⟩
theorem state178_checked : filteredBlockTailCheck 4 3 5 3 bank initial state178 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state179 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 47]⟩
theorem state179_checked : filteredBlockTailCheck 4 3 5 3 bank initial state179 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state180 : FilteredScanState := ⟨[78, 79, 94, 95, 111, 127], [78, 47]⟩
theorem state180_checked : filteredBlockTailCheck 4 3 5 3 bank initial state180 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state181 : FilteredScanState := ⟨[79, 94, 95, 111, 127], [79, 47]⟩
theorem state181_checked : filteredBlockTailCheck 4 3 5 3 bank initial state181 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state182 : FilteredScanState := ⟨[94, 95, 111, 127], [94, 47]⟩
theorem state182_checked : filteredBlockTailCheck 4 3 5 3 bank initial state182 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state183 : FilteredScanState := ⟨[95, 111, 127], [95, 47]⟩
theorem state183_checked : filteredBlockTailCheck 4 3 5 3 bank initial state183 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state184 : FilteredScanState := ⟨[111, 127], [111, 47]⟩
theorem state184_checked : filteredBlockTailCheck 4 3 5 3 bank initial state184 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state185 : FilteredScanState := ⟨[127], [127, 47]⟩
theorem state185_checked : filteredBlockTailCheck 4 3 5 3 bank initial state185 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state186 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 126, 127], [62, 62]⟩
theorem state186_checked : filteredBlockTailCheck 4 3 5 3 bank initial state186 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state187 : FilteredScanState := ⟨[63, 77, 78, 79, 126, 127], [63, 62]⟩
theorem state187_checked : filteredBlockTailCheck 4 3 5 3 bank initial state187 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state188 : FilteredScanState := ⟨[77, 79, 127], [77, 62]⟩
theorem state188_checked : filteredBlockTailCheck 4 3 5 3 bank initial state188 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state189 : FilteredScanState := ⟨[78, 79, 126, 127], [78, 62]⟩
theorem state189_checked : filteredBlockTailCheck 4 3 5 3 bank initial state189 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state190 : FilteredScanState := ⟨[79, 126, 127], [79, 62]⟩
theorem state190_checked : filteredBlockTailCheck 4 3 5 3 bank initial state190 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state191 : FilteredScanState := ⟨[126, 127], [126, 62]⟩
theorem state191_checked : filteredBlockTailCheck 4 3 5 3 bank initial state191 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state192 : FilteredScanState := ⟨[127], [127, 62]⟩
theorem state192_checked : filteredBlockTailCheck 4 3 5 3 bank initial state192 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state193 : FilteredScanState := ⟨[63, 77, 78, 79, 95, 111, 126, 127], [63, 63]⟩
theorem state193_checked : filteredBlockTailCheck 4 3 5 3 bank initial state193 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state194 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 63]⟩
theorem state194_checked : filteredBlockTailCheck 4 3 5 3 bank initial state194 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state195 : FilteredScanState := ⟨[78, 79, 95, 111, 126, 127], [78, 63]⟩
theorem state195_checked : filteredBlockTailCheck 4 3 5 3 bank initial state195 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state196 : FilteredScanState := ⟨[79, 95, 111, 126, 127], [79, 63]⟩
theorem state196_checked : filteredBlockTailCheck 4 3 5 3 bank initial state196 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state197 : FilteredScanState := ⟨[95, 111, 126, 127], [95, 63]⟩
theorem state197_checked : filteredBlockTailCheck 4 3 5 3 bank initial state197 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state198 : FilteredScanState := ⟨[111, 126, 127], [111, 63]⟩
theorem state198_checked : filteredBlockTailCheck 4 3 5 3 bank initial state198 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state199 : FilteredScanState := ⟨[126, 127], [126, 63]⟩
theorem state199_checked : filteredBlockTailCheck 4 3 5 3 bank initial state199 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state200 : FilteredScanState := ⟨[127], [127, 63]⟩
theorem state200_checked : filteredBlockTailCheck 4 3 5 3 bank initial state200 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state201 : FilteredScanState := ⟨[77, 79, 95, 111, 127], [77, 77]⟩
theorem state201_checked : filteredBlockTailCheck 4 3 5 3 bank initial state201 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state202 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 77]⟩
theorem state202_checked : filteredBlockTailCheck 4 3 5 3 bank initial state202 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state203 : FilteredScanState := ⟨[95, 111, 127], [95, 77]⟩
theorem state203_checked : filteredBlockTailCheck 4 3 5 3 bank initial state203 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state204 : FilteredScanState := ⟨[111, 127], [111, 77]⟩
theorem state204_checked : filteredBlockTailCheck 4 3 5 3 bank initial state204 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state205 : FilteredScanState := ⟨[127], [127, 77]⟩
theorem state205_checked : filteredBlockTailCheck 4 3 5 3 bank initial state205 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state206 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 78]⟩
theorem state206_checked : filteredBlockTailCheck 4 3 5 3 bank initial state206 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state207 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 78]⟩
theorem state207_checked : filteredBlockTailCheck 4 3 5 3 bank initial state207 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state208 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 78]⟩
theorem state208_checked : filteredBlockTailCheck 4 3 5 3 bank initial state208 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state209 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 78]⟩
theorem state209_checked : filteredBlockTailCheck 4 3 5 3 bank initial state209 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state210 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 78]⟩
theorem state210_checked : filteredBlockTailCheck 4 3 5 3 bank initial state210 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state211 : FilteredScanState := ⟨[111, 126, 127], [111, 78]⟩
theorem state211_checked : filteredBlockTailCheck 4 3 5 3 bank initial state211 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state212 : FilteredScanState := ⟨[126, 127], [126, 78]⟩
theorem state212_checked : filteredBlockTailCheck 4 3 5 3 bank initial state212 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state213 : FilteredScanState := ⟨[127], [127, 78]⟩
theorem state213_checked : filteredBlockTailCheck 4 3 5 3 bank initial state213 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state214 : FilteredScanState := ⟨[79, 94, 95, 110, 111, 126, 127], [79, 79]⟩
theorem state214_checked : filteredBlockTailCheck 4 3 5 3 bank initial state214 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state215 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 79]⟩
theorem state215_checked : filteredBlockTailCheck 4 3 5 3 bank initial state215 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state216 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 79]⟩
theorem state216_checked : filteredBlockTailCheck 4 3 5 3 bank initial state216 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state217 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 79]⟩
theorem state217_checked : filteredBlockTailCheck 4 3 5 3 bank initial state217 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state218 : FilteredScanState := ⟨[111, 126, 127], [111, 79]⟩
theorem state218_checked : filteredBlockTailCheck 4 3 5 3 bank initial state218 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state219 : FilteredScanState := ⟨[126, 127], [126, 79]⟩
theorem state219_checked : filteredBlockTailCheck 4 3 5 3 bank initial state219 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state220 : FilteredScanState := ⟨[127], [127, 79]⟩
theorem state220_checked : filteredBlockTailCheck 4 3 5 3 bank initial state220 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state221 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 94]⟩
theorem state221_checked : filteredBlockTailCheck 4 3 5 3 bank initial state221 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state222 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 94]⟩
theorem state222_checked : filteredBlockTailCheck 4 3 5 3 bank initial state222 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state223 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 94]⟩
theorem state223_checked : filteredBlockTailCheck 4 3 5 3 bank initial state223 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state224 : FilteredScanState := ⟨[111, 126, 127], [111, 94]⟩
theorem state224_checked : filteredBlockTailCheck 4 3 5 3 bank initial state224 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state225 : FilteredScanState := ⟨[126, 127], [126, 94]⟩
theorem state225_checked : filteredBlockTailCheck 4 3 5 3 bank initial state225 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state226 : FilteredScanState := ⟨[127], [127, 94]⟩
theorem state226_checked : filteredBlockTailCheck 4 3 5 3 bank initial state226 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state227 : FilteredScanState := ⟨[95, 110, 111, 126, 127], [95, 95]⟩
theorem state227_checked : filteredBlockTailCheck 4 3 5 3 bank initial state227 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state228 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 95]⟩
theorem state228_checked : filteredBlockTailCheck 4 3 5 3 bank initial state228 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state229 : FilteredScanState := ⟨[111, 126, 127], [111, 95]⟩
theorem state229_checked : filteredBlockTailCheck 4 3 5 3 bank initial state229 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state230 : FilteredScanState := ⟨[126, 127], [126, 95]⟩
theorem state230_checked : filteredBlockTailCheck 4 3 5 3 bank initial state230 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state231 : FilteredScanState := ⟨[127], [127, 95]⟩
theorem state231_checked : filteredBlockTailCheck 4 3 5 3 bank initial state231 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state232 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 110]⟩
theorem state232_checked : filteredBlockTailCheck 4 3 5 3 bank initial state232 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state233 : FilteredScanState := ⟨[111, 126, 127], [111, 110]⟩
theorem state233_checked : filteredBlockTailCheck 4 3 5 3 bank initial state233 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state234 : FilteredScanState := ⟨[126, 127], [126, 110]⟩
theorem state234_checked : filteredBlockTailCheck 4 3 5 3 bank initial state234 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state235 : FilteredScanState := ⟨[127], [127, 110]⟩
theorem state235_checked : filteredBlockTailCheck 4 3 5 3 bank initial state235 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state236 : FilteredScanState := ⟨[111, 126, 127], [111, 111]⟩
theorem state236_checked : filteredBlockTailCheck 4 3 5 3 bank initial state236 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state237 : FilteredScanState := ⟨[126, 127], [126, 111]⟩
theorem state237_checked : filteredBlockTailCheck 4 3 5 3 bank initial state237 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state238 : FilteredScanState := ⟨[127], [127, 111]⟩
theorem state238_checked : filteredBlockTailCheck 4 3 5 3 bank initial state238 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state239 : FilteredScanState := ⟨[126, 127], [126, 126]⟩
theorem state239_checked : filteredBlockTailCheck 4 3 5 3 bank initial state239 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state240 : FilteredScanState := ⟨[127], [127, 126]⟩
theorem state240_checked : filteredBlockTailCheck 4 3 5 3 bank initial state240 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state241 : FilteredScanState := ⟨[127], [127, 127]⟩
theorem state241_checked : filteredBlockTailCheck 4 3 5 3 bank initial state241 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block141

end FiniteTopology.SortedLayerCatalogue.Shape435
