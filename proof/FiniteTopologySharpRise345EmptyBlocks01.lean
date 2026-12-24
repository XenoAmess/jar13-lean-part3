module

public import FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport

@[expose] public section

namespace FiniteTopology.HighTarget.Shape345

open SortedLayerCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem emptyGeometryBlock345_04 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 5, 6, 15, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_04

theorem emptyGeometryBlock345_05 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 5, 6, 23, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_05

theorem emptyGeometryBlock345_06 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 5, 6, 31, 31] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_06

theorem emptyGeometryBlock345_07 :
    filteredPrunedSupportLowerBlock 3 4 5 (RelabelBank.flat #[] .empty) [0, 0, 0, 5, 7, 6, 63] = true := by
  decide +kernel

#print axioms emptyGeometryBlock345_07

end FiniteTopology.HighTarget.Shape345
