module

public import FiniteTopologySharpRise435GeometryBlock076Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block076

private def lowerCached : Rows := [0, 0, 112, 112, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state000 : FilteredScanState := ⟨[3, 7, 11, 12, 15, 31, 47, 60, 63, 79, 92, 95, 108, 111, 124, 127], [3, 3]⟩
theorem state000_checked : filteredBlockTailCheck 4 3 5 3 bank initial state000 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state001 : FilteredScanState := ⟨[7, 11, 15, 31, 47, 63, 79, 95, 111, 127], [7, 3]⟩
theorem state001_checked : filteredBlockTailCheck 4 3 5 3 bank initial state001 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state002 : FilteredScanState := ⟨[11, 15, 31, 47, 63, 79, 95, 111, 127], [11, 3]⟩
theorem state002_checked : filteredBlockTailCheck 4 3 5 3 bank initial state002 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state003 : FilteredScanState := ⟨[12, 15, 31, 47, 60, 63, 79, 92, 95, 108, 111, 124, 127], [12, 3]⟩
theorem state003_checked : filteredBlockTailCheck 4 3 5 3 bank initial state003 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state004 : FilteredScanState := ⟨[15, 31, 47, 60, 63, 79, 92, 95, 108, 111, 124, 127], [15, 3]⟩
theorem state004_checked : filteredBlockTailCheck 4 3 5 3 bank initial state004 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state005 : FilteredScanState := ⟨[31, 47, 63, 79, 95, 108, 111, 127], [31, 3]⟩
theorem state005_checked : filteredBlockTailCheck 4 3 5 3 bank initial state005 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state006 : FilteredScanState := ⟨[47, 63, 79, 92, 95, 111, 127], [47, 3]⟩
theorem state006_checked : filteredBlockTailCheck 4 3 5 3 bank initial state006 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state007 : FilteredScanState := ⟨[60, 63, 79, 124, 127], [60, 3]⟩
theorem state007_checked : filteredBlockTailCheck 4 3 5 3 bank initial state007 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state008 : FilteredScanState := ⟨[63, 79, 95, 111, 124, 127], [63, 3]⟩
theorem state008_checked : filteredBlockTailCheck 4 3 5 3 bank initial state008 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state009 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 3]⟩
theorem state009_checked : filteredBlockTailCheck 4 3 5 3 bank initial state009 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state010 : FilteredScanState := ⟨[92, 95, 124, 127], [92, 3]⟩
theorem state010_checked : filteredBlockTailCheck 4 3 5 3 bank initial state010 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state011 : FilteredScanState := ⟨[95, 111, 124, 127], [95, 3]⟩
theorem state011_checked : filteredBlockTailCheck 4 3 5 3 bank initial state011 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state012 : FilteredScanState := ⟨[108, 111, 124, 127], [108, 3]⟩
theorem state012_checked : filteredBlockTailCheck 4 3 5 3 bank initial state012 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state013 : FilteredScanState := ⟨[111, 124, 127], [111, 3]⟩
theorem state013_checked : filteredBlockTailCheck 4 3 5 3 bank initial state013 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state014 : FilteredScanState := ⟨[124, 127], [124, 3]⟩
theorem state014_checked : filteredBlockTailCheck 4 3 5 3 bank initial state014 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state015 : FilteredScanState := ⟨[127], [127, 3]⟩
theorem state015_checked : filteredBlockTailCheck 4 3 5 3 bank initial state015 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state016 : FilteredScanState := ⟨[5, 7, 10, 13, 15, 29, 31, 45, 47, 61, 63, 77, 79, 93, 95, 109, 111, 125, 127], [5, 5]⟩
theorem state016_checked : filteredBlockTailCheck 4 3 5 3 bank initial state016 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state017 : FilteredScanState := ⟨[7, 13, 15, 29, 31, 45, 47, 61, 63, 77, 79, 93, 95, 109, 111, 125, 127], [7, 5]⟩
theorem state017_checked : filteredBlockTailCheck 4 3 5 3 bank initial state017 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state018 : FilteredScanState := ⟨[10, 15, 31, 47, 63, 79, 95, 111, 127], [10, 5]⟩
theorem state018_checked : filteredBlockTailCheck 4 3 5 3 bank initial state018 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state019 : FilteredScanState := ⟨[13, 15, 29, 31, 45, 47, 61, 63, 77, 79, 93, 95, 109, 111, 125, 127], [13, 5]⟩
theorem state019_checked : filteredBlockTailCheck 4 3 5 3 bank initial state019 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state020 : FilteredScanState := ⟨[15, 29, 31, 45, 47, 61, 63, 77, 79, 93, 95, 109, 111, 125, 127], [15, 5]⟩
theorem state020_checked : filteredBlockTailCheck 4 3 5 3 bank initial state020 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state021 : FilteredScanState := ⟨[29, 31, 45, 47, 61, 63, 77, 79, 93, 95, 109, 111, 125, 127], [29, 5]⟩
theorem state021_checked : filteredBlockTailCheck 4 3 5 3 bank initial state021 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state022 : FilteredScanState := ⟨[31, 45, 47, 61, 63, 77, 79, 93, 95, 109, 111, 125, 127], [31, 5]⟩
theorem state022_checked : filteredBlockTailCheck 4 3 5 3 bank initial state022 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state023 : FilteredScanState := ⟨[45, 47, 61, 63, 77, 79, 93, 95, 109, 111, 125, 127], [45, 5]⟩
theorem state023_checked : filteredBlockTailCheck 4 3 5 3 bank initial state023 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block076

end FiniteTopology.SortedLayerCatalogue.Shape435
