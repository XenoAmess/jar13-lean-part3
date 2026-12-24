module

public import FiniteTopologySharpRise435GeometryBlock156Setup
public import FiniteTopologySharpRise435CoveragePrune

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Block156

def state064 : FilteredScanState := ⟨[31, 127], [31, 31]⟩
theorem state064_checked : filteredBlockTailCheck 4 3 5 3 bank initial state064 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state065 : FilteredScanState := ⟨[127], [127, 31]⟩
theorem state065_checked : filteredBlockTailCheck 4 3 5 3 bank initial state065 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

def state066 : FilteredScanState := ⟨[127], [127, 127]⟩
theorem state066_checked : filteredBlockTailCheck 4 3 5 3 bank initial state066 = true :=
  filteredBlockTailCheck_from_pruned cache_exact (by decide +kernel)

end Block156

end FiniteTopology.SortedLayerCatalogue.Shape435
