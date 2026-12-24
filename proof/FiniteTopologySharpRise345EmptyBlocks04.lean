module

public import FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport

@[expose] public section

namespace FiniteTopology.HighTarget.Shape345

open SortedLayerCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem emptyGeometryBlock345_16 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 6, 7, 7, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_16

theorem emptyGeometryBlock345_17 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 6, 7, 15, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_17

theorem emptyGeometryBlock345_18 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 6, 15, 6, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_18

theorem emptyGeometryBlock345_19 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 6, 15, 7, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_19

end FiniteTopology.HighTarget.Shape345
