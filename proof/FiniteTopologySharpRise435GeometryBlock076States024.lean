module

public import FiniteTopologySharpRise435GeometryBlock076Setup
public import FiniteTopologySharpRise435TransposeCached
public import FiniteTopologySharpRise435SubstatePartition

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block076

private def lowerCached : Rows := [0, 0, 112, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state225 : FilteredScanState := ⟨[15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63, 77, 78, 79, 92, 93, 94, 95, 108, 109, 110, 111, 124, 125, 126, 127], [15, 15]⟩
private def state225_sub000 : FilteredScanState := ⟨[15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63, 77, 78, 79, 92, 93, 94, 95, 108, 109, 110, 111, 124, 125, 126, 127], [15, 15, 15]⟩
private theorem state225_sub000_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub000 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub001 : FilteredScanState := ⟨[29, 31, 45, 46, 47, 61, 63, 77, 78, 79, 93, 95, 108, 109, 110, 111, 125, 127], [29, 15, 15]⟩
private theorem state225_sub001_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub001 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub002 : FilteredScanState := ⟨[30, 31, 45, 46, 47, 62, 63, 77, 78, 79, 94, 95, 108, 109, 110, 111, 126, 127], [30, 15, 15]⟩
private theorem state225_sub002_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub002 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub003 : FilteredScanState := ⟨[31, 45, 46, 47, 61, 62, 63, 77, 78, 79, 93, 94, 95, 108, 109, 110, 111, 125, 126, 127], [31, 15, 15]⟩
private theorem state225_sub003_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub003 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub004 : FilteredScanState := ⟨[45, 47, 61, 63, 77, 78, 79, 92, 93, 94, 95, 109, 111, 125, 127], [45, 15, 15]⟩
private theorem state225_sub004_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub004 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub005 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 92, 93, 94, 95, 110, 111, 126, 127], [46, 15, 15]⟩
private theorem state225_sub005_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub005 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub006 : FilteredScanState := ⟨[47, 61, 62, 63, 77, 78, 79, 92, 93, 94, 95, 109, 110, 111, 125, 126, 127], [47, 15, 15]⟩
private theorem state225_sub006_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub006 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub007 : FilteredScanState := ⟨[60, 61, 62, 63, 77, 78, 79, 124, 125, 126, 127], [60, 15, 15]⟩
private theorem state225_sub007_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub007 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub008 : FilteredScanState := ⟨[61, 62, 63, 77, 78, 79, 93, 95, 109, 111, 124, 125, 126, 127], [61, 15, 15]⟩
private theorem state225_sub008_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub008 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub009 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 110, 111, 124, 125, 126, 127], [62, 15, 15]⟩
private theorem state225_sub009_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub009 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub010 : FilteredScanState := ⟨[63, 77, 78, 79, 93, 94, 95, 109, 110, 111, 124, 125, 126, 127], [63, 15, 15]⟩
private theorem state225_sub010_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub010 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub011 : FilteredScanState := ⟨[77, 79, 93, 95, 109, 111, 125, 127], [77, 15, 15]⟩
private theorem state225_sub011_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub011 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub012 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 15, 15]⟩
private theorem state225_sub012_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub012 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub013 : FilteredScanState := ⟨[79, 93, 94, 95, 109, 110, 111, 125, 126, 127], [79, 15, 15]⟩
private theorem state225_sub013_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub013 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub014 : FilteredScanState := ⟨[92, 93, 94, 95, 124, 125, 126, 127], [92, 15, 15]⟩
private theorem state225_sub014_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub014 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub015 : FilteredScanState := ⟨[93, 94, 95, 109, 111, 124, 125, 126, 127], [93, 15, 15]⟩
private theorem state225_sub015_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub015 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub016 : FilteredScanState := ⟨[94, 95, 110, 111, 124, 125, 126, 127], [94, 15, 15]⟩
private theorem state225_sub016_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub016 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub017 : FilteredScanState := ⟨[95, 109, 110, 111, 124, 125, 126, 127], [95, 15, 15]⟩
private theorem state225_sub017_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub017 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub018 : FilteredScanState := ⟨[108, 109, 110, 111, 124, 125, 126, 127], [108, 15, 15]⟩
private theorem state225_sub018_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub018 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub019 : FilteredScanState := ⟨[109, 110, 111, 124, 125, 126, 127], [109, 15, 15]⟩
private theorem state225_sub019_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub019 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub020 : FilteredScanState := ⟨[110, 111, 124, 125, 126, 127], [110, 15, 15]⟩
private theorem state225_sub020_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub020 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub021 : FilteredScanState := ⟨[111, 124, 125, 126, 127], [111, 15, 15]⟩
private theorem state225_sub021_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub021 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub022 : FilteredScanState := ⟨[124, 125, 126, 127], [124, 15, 15]⟩
private theorem state225_sub022_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub022 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub023 : FilteredScanState := ⟨[125, 126, 127], [125, 15, 15]⟩
private theorem state225_sub023_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub023 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub024 : FilteredScanState := ⟨[126, 127], [126, 15, 15]⟩
private theorem state225_sub024_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub024 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_sub025 : FilteredScanState := ⟨[127], [127, 15, 15]⟩
private theorem state225_sub025_checked : filteredBlockTailCheck 4 3 5 2 bank initial state225_sub025 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state225_substates : List FilteredScanState := [
  state225_sub000, state225_sub001, state225_sub002, state225_sub003, state225_sub004, state225_sub005, state225_sub006, state225_sub007,
  state225_sub008, state225_sub009, state225_sub010, state225_sub011, state225_sub012, state225_sub013, state225_sub014, state225_sub015,
  state225_sub016, state225_sub017, state225_sub018, state225_sub019, state225_sub020, state225_sub021, state225_sub022, state225_sub023,
  state225_sub024, state225_sub025
]

private theorem state225_substates_exact : filteredScanPrefixes cache 1 state225 = state225_substates := by
  decide +kernel

theorem state225_checked : filteredBlockTailCheck 4 3 5 3 bank initial state225 = true := by
  apply filteredBlockTailCheck_of_substates (fixed := 1) (rest := 2) cache_exact
  rw [state225_substates_exact]
  simp only [state225_substates, List.all_cons, List.all_nil, Bool.true_and,
    state225_sub000_checked, state225_sub001_checked, state225_sub002_checked, state225_sub003_checked, state225_sub004_checked,
    state225_sub005_checked, state225_sub006_checked, state225_sub007_checked, state225_sub008_checked, state225_sub009_checked,
    state225_sub010_checked, state225_sub011_checked, state225_sub012_checked, state225_sub013_checked, state225_sub014_checked,
    state225_sub015_checked, state225_sub016_checked, state225_sub017_checked, state225_sub018_checked, state225_sub019_checked,
    state225_sub020_checked, state225_sub021_checked, state225_sub022_checked, state225_sub023_checked, state225_sub024_checked,
    state225_sub025_checked]

def state226 : FilteredScanState := ⟨[29, 31, 45, 46, 47, 61, 63, 77, 78, 79, 93, 95, 108, 109, 110, 111, 125, 127], [29, 15]⟩
private def state226_sub000 : FilteredScanState := ⟨[29, 31, 45, 46, 47, 61, 63, 77, 78, 79, 93, 95, 108, 109, 110, 111, 125, 127], [29, 29, 15]⟩
private theorem state226_sub000_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub000 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub001 : FilteredScanState := ⟨[31, 45, 46, 47, 61, 63, 77, 78, 79, 93, 95, 108, 109, 110, 111, 125, 127], [31, 29, 15]⟩
private theorem state226_sub001_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub001 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub002 : FilteredScanState := ⟨[45, 47, 61, 63, 77, 78, 79, 93, 95, 109, 111, 125, 127], [45, 29, 15]⟩
private theorem state226_sub002_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub002 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub003 : FilteredScanState := ⟨[46, 47, 63, 77, 78, 79, 93, 95, 110, 111, 127], [46, 29, 15]⟩
private theorem state226_sub003_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub003 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub004 : FilteredScanState := ⟨[47, 61, 63, 77, 78, 79, 93, 95, 109, 110, 111, 125, 127], [47, 29, 15]⟩
private theorem state226_sub004_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub004 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub005 : FilteredScanState := ⟨[61, 63, 77, 78, 79, 93, 95, 109, 111, 125, 127], [61, 29, 15]⟩
private theorem state226_sub005_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub005 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub006 : FilteredScanState := ⟨[63, 77, 78, 79, 93, 95, 109, 110, 111, 125, 127], [63, 29, 15]⟩
private theorem state226_sub006_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub006 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub007 : FilteredScanState := ⟨[77, 79, 93, 95, 109, 111, 125, 127], [77, 29, 15]⟩
private theorem state226_sub007_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub007 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub008 : FilteredScanState := ⟨[78, 79, 95, 110, 111, 127], [78, 29, 15]⟩
private theorem state226_sub008_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub008 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub009 : FilteredScanState := ⟨[79, 93, 95, 109, 110, 111, 125, 127], [79, 29, 15]⟩
private theorem state226_sub009_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub009 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub010 : FilteredScanState := ⟨[93, 95, 109, 111, 125, 127], [93, 29, 15]⟩
private theorem state226_sub010_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub010 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub011 : FilteredScanState := ⟨[95, 109, 110, 111, 125, 127], [95, 29, 15]⟩
private theorem state226_sub011_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub011 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub012 : FilteredScanState := ⟨[108, 109, 110, 111, 125, 127], [108, 29, 15]⟩
private theorem state226_sub012_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub012 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub013 : FilteredScanState := ⟨[109, 110, 111, 125, 127], [109, 29, 15]⟩
private theorem state226_sub013_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub013 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub014 : FilteredScanState := ⟨[110, 111, 125, 127], [110, 29, 15]⟩
private theorem state226_sub014_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub014 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub015 : FilteredScanState := ⟨[111, 125, 127], [111, 29, 15]⟩
private theorem state226_sub015_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub015 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub016 : FilteredScanState := ⟨[125, 127], [125, 29, 15]⟩
private theorem state226_sub016_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub016 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_sub017 : FilteredScanState := ⟨[127], [127, 29, 15]⟩
private theorem state226_sub017_checked : filteredBlockTailCheck 4 3 5 2 bank initial state226_sub017 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state226_substates : List FilteredScanState := [
  state226_sub000, state226_sub001, state226_sub002, state226_sub003, state226_sub004, state226_sub005, state226_sub006, state226_sub007,
  state226_sub008, state226_sub009, state226_sub010, state226_sub011, state226_sub012, state226_sub013, state226_sub014, state226_sub015,
  state226_sub016, state226_sub017
]

private theorem state226_substates_exact : filteredScanPrefixes cache 1 state226 = state226_substates := by
  decide +kernel

theorem state226_checked : filteredBlockTailCheck 4 3 5 3 bank initial state226 = true := by
  apply filteredBlockTailCheck_of_substates (fixed := 1) (rest := 2) cache_exact
  rw [state226_substates_exact]
  simp only [state226_substates, List.all_cons, List.all_nil, Bool.true_and,
    state226_sub000_checked, state226_sub001_checked, state226_sub002_checked, state226_sub003_checked, state226_sub004_checked,
    state226_sub005_checked, state226_sub006_checked, state226_sub007_checked, state226_sub008_checked, state226_sub009_checked,
    state226_sub010_checked, state226_sub011_checked, state226_sub012_checked, state226_sub013_checked, state226_sub014_checked,
    state226_sub015_checked, state226_sub016_checked, state226_sub017_checked]

def state227 : FilteredScanState := ⟨[30, 31, 45, 46, 47, 62, 63, 77, 78, 79, 94, 95, 108, 109, 110, 111, 126, 127], [30, 15]⟩
private def state227_sub000 : FilteredScanState := ⟨[30, 31, 45, 46, 47, 62, 63, 77, 78, 79, 94, 95, 108, 109, 110, 111, 126, 127], [30, 30, 15]⟩
private theorem state227_sub000_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub000 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub001 : FilteredScanState := ⟨[31, 45, 46, 47, 62, 63, 77, 78, 79, 94, 95, 108, 109, 110, 111, 126, 127], [31, 30, 15]⟩
private theorem state227_sub001_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub001 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub002 : FilteredScanState := ⟨[45, 47, 63, 77, 78, 79, 94, 95, 109, 111, 127], [45, 30, 15]⟩
private theorem state227_sub002_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub002 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub003 : FilteredScanState := ⟨[46, 47, 62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [46, 30, 15]⟩
private theorem state227_sub003_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub003 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub004 : FilteredScanState := ⟨[47, 62, 63, 77, 78, 79, 94, 95, 109, 110, 111, 126, 127], [47, 30, 15]⟩
private theorem state227_sub004_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub004 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub005 : FilteredScanState := ⟨[62, 63, 77, 78, 79, 94, 95, 110, 111, 126, 127], [62, 30, 15]⟩
private theorem state227_sub005_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub005 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub006 : FilteredScanState := ⟨[63, 77, 78, 79, 94, 95, 109, 110, 111, 126, 127], [63, 30, 15]⟩
private theorem state227_sub006_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub006 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub007 : FilteredScanState := ⟨[77, 79, 95, 109, 111, 127], [77, 30, 15]⟩
private theorem state227_sub007_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub007 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub008 : FilteredScanState := ⟨[78, 79, 94, 95, 110, 111, 126, 127], [78, 30, 15]⟩
private theorem state227_sub008_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub008 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub009 : FilteredScanState := ⟨[79, 94, 95, 109, 110, 111, 126, 127], [79, 30, 15]⟩
private theorem state227_sub009_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub009 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub010 : FilteredScanState := ⟨[94, 95, 110, 111, 126, 127], [94, 30, 15]⟩
private theorem state227_sub010_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub010 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub011 : FilteredScanState := ⟨[95, 109, 110, 111, 126, 127], [95, 30, 15]⟩
private theorem state227_sub011_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub011 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub012 : FilteredScanState := ⟨[108, 109, 110, 111, 126, 127], [108, 30, 15]⟩
private theorem state227_sub012_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub012 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub013 : FilteredScanState := ⟨[109, 110, 111, 126, 127], [109, 30, 15]⟩
private theorem state227_sub013_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub013 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub014 : FilteredScanState := ⟨[110, 111, 126, 127], [110, 30, 15]⟩
private theorem state227_sub014_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub014 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub015 : FilteredScanState := ⟨[111, 126, 127], [111, 30, 15]⟩
private theorem state227_sub015_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub015 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub016 : FilteredScanState := ⟨[126, 127], [126, 30, 15]⟩
private theorem state227_sub016_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub016 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_sub017 : FilteredScanState := ⟨[127], [127, 30, 15]⟩
private theorem state227_sub017_checked : filteredBlockTailCheck 4 3 5 2 bank initial state227_sub017 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

private def state227_substates : List FilteredScanState := [
  state227_sub000, state227_sub001, state227_sub002, state227_sub003, state227_sub004, state227_sub005, state227_sub006, state227_sub007,
  state227_sub008, state227_sub009, state227_sub010, state227_sub011, state227_sub012, state227_sub013, state227_sub014, state227_sub015,
  state227_sub016, state227_sub017
]

private theorem state227_substates_exact : filteredScanPrefixes cache 1 state227 = state227_substates := by
  decide +kernel

theorem state227_checked : filteredBlockTailCheck 4 3 5 3 bank initial state227 = true := by
  apply filteredBlockTailCheck_of_substates (fixed := 1) (rest := 2) cache_exact
  rw [state227_substates_exact]
  simp only [state227_substates, List.all_cons, List.all_nil, Bool.true_and,
    state227_sub000_checked, state227_sub001_checked, state227_sub002_checked, state227_sub003_checked, state227_sub004_checked,
    state227_sub005_checked, state227_sub006_checked, state227_sub007_checked, state227_sub008_checked, state227_sub009_checked,
    state227_sub010_checked, state227_sub011_checked, state227_sub012_checked, state227_sub013_checked, state227_sub014_checked,
    state227_sub015_checked, state227_sub016_checked, state227_sub017_checked]

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
