module

public import FiniteTopologySharpRise435GeometryBlock016Setup
public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block016

private def lowerCached : Rows := [16, 32, 80, 96, 0, 0, 0]

private theorem lowerCached_exact : transposeRows initial = lowerCached := by decide +kernel

private theorem initialWidths : initial.all (· < 2 ^ initial.length) = true := by decide +kernel

def state000 : FilteredScanState := ⟨[3, 7, 11, 12, 15, 23, 31, 43, 47, 63, 79, 95, 111, 127], [3, 3]⟩
theorem state000_checked : filteredBlockTailCheck 4 3 5 3 bank initial state000 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state001 : FilteredScanState := ⟨[7, 11, 15, 23, 31, 43, 47, 63, 79, 95, 111, 127], [7, 3]⟩
theorem state001_checked : filteredBlockTailCheck 4 3 5 3 bank initial state001 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state002 : FilteredScanState := ⟨[11, 15, 23, 31, 43, 47, 63, 79, 95, 111, 127], [11, 3]⟩
theorem state002_checked : filteredBlockTailCheck 4 3 5 3 bank initial state002 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state003 : FilteredScanState := ⟨[12, 15, 31, 47, 63, 79, 95, 111, 127], [12, 3]⟩
theorem state003_checked : filteredBlockTailCheck 4 3 5 3 bank initial state003 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state004 : FilteredScanState := ⟨[15, 23, 31, 43, 47, 63, 79, 95, 111, 127], [15, 3]⟩
theorem state004_checked : filteredBlockTailCheck 4 3 5 3 bank initial state004 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state005 : FilteredScanState := ⟨[23, 31, 43, 47, 63, 79, 95, 111, 127], [23, 3]⟩
theorem state005_checked : filteredBlockTailCheck 4 3 5 3 bank initial state005 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state006 : FilteredScanState := ⟨[31, 43, 47, 63, 79, 95, 111, 127], [31, 3]⟩
theorem state006_checked : filteredBlockTailCheck 4 3 5 3 bank initial state006 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state007 : FilteredScanState := ⟨[43, 47, 63, 79, 95, 111, 127], [43, 3]⟩
theorem state007_checked : filteredBlockTailCheck 4 3 5 3 bank initial state007 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state008 : FilteredScanState := ⟨[47, 63, 79, 95, 111, 127], [47, 3]⟩
theorem state008_checked : filteredBlockTailCheck 4 3 5 3 bank initial state008 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state009 : FilteredScanState := ⟨[63, 79, 95, 111, 127], [63, 3]⟩
theorem state009_checked : filteredBlockTailCheck 4 3 5 3 bank initial state009 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state010 : FilteredScanState := ⟨[79, 95, 111, 127], [79, 3]⟩
theorem state010_checked : filteredBlockTailCheck 4 3 5 3 bank initial state010 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state011 : FilteredScanState := ⟨[95, 111, 127], [95, 3]⟩
theorem state011_checked : filteredBlockTailCheck 4 3 5 3 bank initial state011 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state012 : FilteredScanState := ⟨[111, 127], [111, 3]⟩
theorem state012_checked : filteredBlockTailCheck 4 3 5 3 bank initial state012 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state013 : FilteredScanState := ⟨[], [127, 3]⟩
theorem state013_checked : filteredBlockTailCheck 4 3 5 3 bank initial state013 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state014 : FilteredScanState := ⟨[5, 7, 10, 13, 15, 23, 29, 31, 47, 63, 77, 79, 93, 95, 111, 127], [5, 5]⟩
theorem state014_checked : filteredBlockTailCheck 4 3 5 3 bank initial state014 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state015 : FilteredScanState := ⟨[7, 13, 15, 23, 29, 31, 47, 63, 77, 79, 93, 95, 111, 127], [7, 5]⟩
theorem state015_checked : filteredBlockTailCheck 4 3 5 3 bank initial state015 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state016 : FilteredScanState := ⟨[10, 15, 31, 47, 63, 79, 95, 111, 127], [10, 5]⟩
theorem state016_checked : filteredBlockTailCheck 4 3 5 3 bank initial state016 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state017 : FilteredScanState := ⟨[13, 15, 23, 29, 31, 47, 63, 77, 79, 93, 95, 111, 127], [13, 5]⟩
theorem state017_checked : filteredBlockTailCheck 4 3 5 3 bank initial state017 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state018 : FilteredScanState := ⟨[15, 23, 29, 31, 47, 63, 77, 79, 93, 95, 111, 127], [15, 5]⟩
theorem state018_checked : filteredBlockTailCheck 4 3 5 3 bank initial state018 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state019 : FilteredScanState := ⟨[23, 31, 47, 63, 77, 79, 95, 111, 127], [23, 5]⟩
theorem state019_checked : filteredBlockTailCheck 4 3 5 3 bank initial state019 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state020 : FilteredScanState := ⟨[29, 31, 47, 63, 77, 79, 93, 95, 111, 127], [29, 5]⟩
theorem state020_checked : filteredBlockTailCheck 4 3 5 3 bank initial state020 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state021 : FilteredScanState := ⟨[31, 47, 63, 77, 79, 93, 95, 111, 127], [31, 5]⟩
theorem state021_checked : filteredBlockTailCheck 4 3 5 3 bank initial state021 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state022 : FilteredScanState := ⟨[47, 63, 77, 79, 93, 95, 111, 127], [47, 5]⟩
theorem state022_checked : filteredBlockTailCheck 4 3 5 3 bank initial state022 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state023 : FilteredScanState := ⟨[63, 77, 79, 93, 95, 111, 127], [63, 5]⟩
theorem state023_checked : filteredBlockTailCheck 4 3 5 3 bank initial state023 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state024 : FilteredScanState := ⟨[77, 79, 93, 95, 111, 127], [77, 5]⟩
theorem state024_checked : filteredBlockTailCheck 4 3 5 3 bank initial state024 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state025 : FilteredScanState := ⟨[79, 93, 95, 111, 127], [79, 5]⟩
theorem state025_checked : filteredBlockTailCheck 4 3 5 3 bank initial state025 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state026 : FilteredScanState := ⟨[111], [93, 5]⟩
theorem state026_checked : filteredBlockTailCheck 4 3 5 3 bank initial state026 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state027 : FilteredScanState := ⟨[95, 111, 127], [95, 5]⟩
theorem state027_checked : filteredBlockTailCheck 4 3 5 3 bank initial state027 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state028 : FilteredScanState := ⟨[111, 127], [111, 5]⟩
theorem state028_checked : filteredBlockTailCheck 4 3 5 3 bank initial state028 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state029 : FilteredScanState := ⟨[], [127, 5]⟩
theorem state029_checked : filteredBlockTailCheck 4 3 5 3 bank initial state029 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state030 : FilteredScanState := ⟨[6, 7, 9, 14, 15, 23, 31, 46, 47, 63, 78, 79, 95, 110, 111, 127], [6, 6]⟩
theorem state030_checked : filteredBlockTailCheck 4 3 5 3 bank initial state030 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state031 : FilteredScanState := ⟨[7, 14, 15, 23, 31, 46, 47, 63, 78, 79, 95, 110, 111, 127], [7, 6]⟩
theorem state031_checked : filteredBlockTailCheck 4 3 5 3 bank initial state031 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state032 : FilteredScanState := ⟨[9, 15, 31, 47, 63, 79, 95, 111, 127], [9, 6]⟩
theorem state032_checked : filteredBlockTailCheck 4 3 5 3 bank initial state032 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state033 : FilteredScanState := ⟨[14, 15, 23, 31, 46, 47, 63, 78, 79, 95, 110, 111, 127], [14, 6]⟩
theorem state033_checked : filteredBlockTailCheck 4 3 5 3 bank initial state033 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state034 : FilteredScanState := ⟨[15, 23, 31, 46, 47, 63, 78, 79, 95, 110, 111, 127], [15, 6]⟩
theorem state034_checked : filteredBlockTailCheck 4 3 5 3 bank initial state034 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state035 : FilteredScanState := ⟨[23, 31, 46, 47, 63, 78, 79, 95, 110, 111, 127], [23, 6]⟩
theorem state035_checked : filteredBlockTailCheck 4 3 5 3 bank initial state035 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state036 : FilteredScanState := ⟨[31, 46, 47, 63, 78, 79, 95, 110, 111, 127], [31, 6]⟩
theorem state036_checked : filteredBlockTailCheck 4 3 5 3 bank initial state036 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state037 : FilteredScanState := ⟨[46, 47, 63, 78, 79, 95, 110, 111, 127], [46, 6]⟩
theorem state037_checked : filteredBlockTailCheck 4 3 5 3 bank initial state037 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state038 : FilteredScanState := ⟨[47, 63, 78, 79, 95, 110, 111, 127], [47, 6]⟩
theorem state038_checked : filteredBlockTailCheck 4 3 5 3 bank initial state038 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state039 : FilteredScanState := ⟨[63, 78, 79, 95, 110, 111, 127], [63, 6]⟩
theorem state039_checked : filteredBlockTailCheck 4 3 5 3 bank initial state039 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state040 : FilteredScanState := ⟨[78, 79, 95, 110, 111, 127], [78, 6]⟩
theorem state040_checked : filteredBlockTailCheck 4 3 5 3 bank initial state040 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state041 : FilteredScanState := ⟨[79, 95, 110, 111, 127], [79, 6]⟩
theorem state041_checked : filteredBlockTailCheck 4 3 5 3 bank initial state041 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state042 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 6]⟩
theorem state042_checked : filteredBlockTailCheck 4 3 5 3 bank initial state042 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state043 : FilteredScanState := ⟨[], [110, 6]⟩
theorem state043_checked : filteredBlockTailCheck 4 3 5 3 bank initial state043 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state044 : FilteredScanState := ⟨[111, 127], [111, 6]⟩
theorem state044_checked : filteredBlockTailCheck 4 3 5 3 bank initial state044 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state045 : FilteredScanState := ⟨[], [127, 6]⟩
theorem state045_checked : filteredBlockTailCheck 4 3 5 3 bank initial state045 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state046 : FilteredScanState := ⟨[7, 11, 13, 14, 15, 23, 29, 31, 43, 46, 47, 63, 77, 78, 79, 93, 95, 110, 111, 127], [7, 7]⟩
theorem state046_checked : filteredBlockTailCheck 4 3 5 3 bank initial state046 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state047 : FilteredScanState := ⟨[11, 13, 14, 15, 23, 29, 31, 43, 46, 47, 63, 77, 78, 79, 93, 95, 110, 111, 127], [11, 7]⟩
theorem state047_checked : filteredBlockTailCheck 4 3 5 3 bank initial state047 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state048 : FilteredScanState := ⟨[13, 14, 15, 23, 29, 31, 43, 46, 47, 63, 77, 78, 79, 93, 95, 110, 111, 127], [13, 7]⟩
theorem state048_checked : filteredBlockTailCheck 4 3 5 3 bank initial state048 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state049 : FilteredScanState := ⟨[14, 15, 23, 29, 31, 43, 46, 47, 63, 77, 78, 79, 93, 95, 110, 111, 127], [14, 7]⟩
theorem state049_checked : filteredBlockTailCheck 4 3 5 3 bank initial state049 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state050 : FilteredScanState := ⟨[15, 23, 29, 31, 43, 46, 47, 63, 77, 78, 79, 93, 95, 110, 111, 127], [15, 7]⟩
theorem state050_checked : filteredBlockTailCheck 4 3 5 3 bank initial state050 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state051 : FilteredScanState := ⟨[23, 31, 43, 46, 47, 63, 77, 78, 79, 95, 110, 111, 127], [23, 7]⟩
theorem state051_checked : filteredBlockTailCheck 4 3 5 3 bank initial state051 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state052 : FilteredScanState := ⟨[29, 31, 43, 46, 47, 63, 77, 78, 79, 93, 95, 110, 111, 127], [29, 7]⟩
theorem state052_checked : filteredBlockTailCheck 4 3 5 3 bank initial state052 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state053 : FilteredScanState := ⟨[31, 43, 46, 47, 63, 77, 78, 79, 93, 95, 110, 111, 127], [31, 7]⟩
theorem state053_checked : filteredBlockTailCheck 4 3 5 3 bank initial state053 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state054 : FilteredScanState := ⟨[43, 47, 63, 77, 78, 79, 93, 95, 111, 127], [43, 7]⟩
theorem state054_checked : filteredBlockTailCheck 4 3 5 3 bank initial state054 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state055 : FilteredScanState := ⟨[46, 47, 63, 77, 78, 79, 93, 95, 110, 111, 127], [46, 7]⟩
theorem state055_checked : filteredBlockTailCheck 4 3 5 3 bank initial state055 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state056 : FilteredScanState := ⟨[47, 63, 77, 78, 79, 93, 95, 110, 111, 127], [47, 7]⟩
theorem state056_checked : filteredBlockTailCheck 4 3 5 3 bank initial state056 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state057 : FilteredScanState := ⟨[63, 77, 78, 79, 93, 95, 110, 111, 127], [63, 7]⟩
theorem state057_checked : filteredBlockTailCheck 4 3 5 3 bank initial state057 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state058 : FilteredScanState := ⟨[77, 79, 93, 95, 111, 127], [77, 7]⟩
theorem state058_checked : filteredBlockTailCheck 4 3 5 3 bank initial state058 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state059 : FilteredScanState := ⟨[78, 79, 95, 110, 111, 127], [78, 7]⟩
theorem state059_checked : filteredBlockTailCheck 4 3 5 3 bank initial state059 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state060 : FilteredScanState := ⟨[79, 93, 95, 110, 111, 127], [79, 7]⟩
theorem state060_checked : filteredBlockTailCheck 4 3 5 3 bank initial state060 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state061 : FilteredScanState := ⟨[111], [93, 7]⟩
theorem state061_checked : filteredBlockTailCheck 4 3 5 3 bank initial state061 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state062 : FilteredScanState := ⟨[95, 110, 111, 127], [95, 7]⟩
theorem state062_checked : filteredBlockTailCheck 4 3 5 3 bank initial state062 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

def state063 : FilteredScanState := ⟨[], [110, 7]⟩
theorem state063_checked : filteredBlockTailCheck 4 3 5 3 bank initial state063 = true :=
  filteredBlockTailCheck_from_cached_transpose cache_exact lowerCached_exact initialWidths (by decide +kernel)

end Block016

end FiniteTopology.SortedLayerCatalogue.Shape435
