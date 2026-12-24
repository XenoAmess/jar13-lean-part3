module

public import FiniteTopologyArchiveCompleteObstructions13CheckedModern
public import FiniteTopologyLSWeakTwoDepthBoundThrough13Modern

@[expose] public section

namespace FiniteTopology.MarkedOrder

theorem computed_endpoint_spectrum_through13 {n a i b j : Nat}
    (positive : 0 < n) (small : n + 1 ≤ 13) :
    ((a, i), (b, j)) ∈ endpointSpectrumThrough13 n ↔
      ConnectedWeakTwoNonDiagonalProfileAt (n + 1) a i b j :=
  computed_endpoint_spectrum_through13_of_core13_and_depth
    ArchiveClassificationCompatible.completeObstructions13 weakTwoDepthBoundThrough13 positive small

theorem computed_marked_atlas_through13
    (M : MarkedOrder.{0}) [Finite M.Point] {n : Nat}
    (size : Nat.card M.Point = n + 1) (positive : 0 < n) (small : n + 1 ≤ 13)
    (a i b j : Nat) :
    HasAtlasProfile M a i b j ↔
      ∃! row, row ∈ atlasRowsOfProfile n a i b j ∧
        ∃ order : StrictOrder (n + 1) row, ∃ iso : CategoryOrder order ≃o M.Point,
          iso (Fin.last n) = M.mark :=
  computed_marked_atlas_through13_of_core13
    ArchiveClassificationCompatible.completeObstructions13 M size positive small a i b j

#print axioms computed_endpoint_spectrum_through13
#print axioms computed_marked_atlas_through13

end FiniteTopology.MarkedOrder
