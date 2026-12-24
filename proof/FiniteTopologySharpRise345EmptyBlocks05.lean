module

public import FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport

@[expose] public section

namespace FiniteTopology.HighTarget.Shape345

open SortedLayerCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem emptyGeometryBlock345_20 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 6, 15, 15, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_20

theorem emptyGeometryBlock345_21 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 7, 5, 6, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_21

theorem emptyGeometryBlock345_22 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 7, 6, 6, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_22

theorem emptyGeometryBlock345_23 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 7, 6, 7, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_23

end FiniteTopology.HighTarget.Shape345
