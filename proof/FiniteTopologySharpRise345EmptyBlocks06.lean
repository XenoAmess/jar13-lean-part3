module

public import FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport

@[expose] public section

namespace FiniteTopology.HighTarget.Shape345

open SortedLayerCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem emptyGeometryBlock345_24 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 7, 6, 23, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_24

theorem emptyGeometryBlock345_25 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 7, 7, 6, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_25

theorem emptyGeometryBlock345_26 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 7, 7, 7, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_26

end FiniteTopology.HighTarget.Shape345
