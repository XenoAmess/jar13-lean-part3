module

public import FiniteTopologyArchiveComplete12CheckedModern
public import FiniteTopologyOrder13OrientedTerminalWithSaturation
public import FiniteTopologyOrder13Saturated463CertifiedGeometry
public import FiniteTopologyLSComputedEndpointSpectrum13OfCoresWithRetained

@[expose] public section

namespace FiniteTopology

theorem ArchiveClassificationCompatible.completeObstructions13_of_checked_oriented_coordinates
    (checked : ∀ cell ∈ archivedOrder13OrientedGeometryCells,
      cell ≠ archivedOrder13Saturated463Coordinate → ArchivedOrder13OrientedGeometryCovered cell) :
    WeakObstructionComplete 13 Order13.certificates :=
  completeObstructions13_of_oriented_cells_with_saturation checked Order13Saturated463.saturated_463_checked

namespace MarkedOrder

theorem binaryOrderCriterion13_of_core13
    (core13 : WeakObstructionComplete 13 Order13.certificates) : BinaryOrderCriterion 13 :=
  binaryOrderCriterion13_of_cores ArchiveClassificationCompatible.complete12 core13

theorem computed_marked_atlas_through13_of_core13
    (core13 : WeakObstructionComplete 13 Order13.certificates)
    (M : MarkedOrder.{0}) [Finite M.Point] {n : Nat}
    (size : Nat.card M.Point = n+1) (positive : 0 < n) (small : n+1 ≤ 13)
    (a i b j : Nat) :
    HasAtlasProfile M a i b j ↔
      ∃! row, row ∈ atlasRowsOfProfile n a i b j ∧
        ∃ order : StrictOrder (n+1) row, ∃ iso : CategoryOrder order ≃o M.Point,
          iso (Fin.last n) = M.mark :=
  computed_marked_atlas_through13_of_cores ArchiveClassificationCompatible.complete12 core13
    M size positive small a i b j

theorem computed_endpoint_spectrum_through13_of_core13_and_depth {n a i b j : Nat}
    (core13 : WeakObstructionComplete 13 Order13.certificates)
    (depthBound : WeakTwoDepthBoundThrough13)
    (positive : 0 < n) (small : n + 1 ≤ 13) :
    ((a, i), (b, j)) ∈ endpointSpectrumThrough13 n ↔
      ConnectedWeakTwoNonDiagonalProfileAt (n + 1) a i b j :=
  computed_endpoint_spectrum_through13_of_cores_and_depth
    ArchiveClassificationCompatible.complete12 core13 depthBound positive small

#print axioms ArchiveClassificationCompatible.completeObstructions13_of_checked_oriented_coordinates
#print axioms binaryOrderCriterion13_of_core13
#print axioms computed_marked_atlas_through13_of_core13
#print axioms computed_endpoint_spectrum_through13_of_core13_and_depth

end MarkedOrder
end FiniteTopology
