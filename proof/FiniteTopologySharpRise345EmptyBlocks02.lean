module

public import FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport

@[expose] public section

namespace FiniteTopology.HighTarget.Shape345

open SortedLayerCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem emptyGeometryBlock345_08 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 5, 15, 6, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_08

theorem emptyGeometryBlock345_09 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 6, 5, 6, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_09

theorem emptyGeometryBlock345_10 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 6, 6, 6, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_10

theorem emptyGeometryBlock345_11 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 6, 6, 7, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_11

end FiniteTopology.HighTarget.Shape345
