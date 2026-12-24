module

public import FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport

@[expose] public section

namespace FiniteTopology.HighTarget.Shape345

open SortedLayerCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem emptyGeometryBlock345_00 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 3, 5, 6, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_00

theorem emptyGeometryBlock345_01 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 5, 5, 6, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_01

theorem emptyGeometryBlock345_02 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 5, 6, 6, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_02

theorem emptyGeometryBlock345_03 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 5, 6, 7, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_03

end FiniteTopology.HighTarget.Shape345
