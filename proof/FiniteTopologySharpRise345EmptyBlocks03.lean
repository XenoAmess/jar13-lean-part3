module

public import FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport

@[expose] public section

namespace FiniteTopology.HighTarget.Shape345

open SortedLayerCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem emptyGeometryBlock345_12 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 6, 6, 15, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_12

theorem emptyGeometryBlock345_13 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 6, 6, 23, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_13

theorem emptyGeometryBlock345_14 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 6, 6, 30, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_14

theorem emptyGeometryBlock345_15 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 6, 7, 6, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_15

end FiniteTopology.HighTarget.Shape345
