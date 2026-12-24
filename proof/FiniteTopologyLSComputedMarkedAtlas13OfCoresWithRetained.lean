module

public import FiniteTopologyLSMarkedFiniteAtlasRows
public import FiniteTopologyBinaryAcyclicSplitThrough13OfCoresWithRetained

@[expose] public section

namespace FiniteTopology.MarkedOrder

theorem binaryOrderCriterion13_of_cores
    (core12 : BinaryCoreComplete 12 Order12.certificates)
    (core13 : WeakObstructionComplete 13 Order13.certificates) : BinaryOrderCriterion 13 := by
  intro n r order positive small
  exact BinaryAcyclicDecisionThrough13OfCores.binaryAcyclic_iff_weaklyContractible
    core12 core13 order positive small

#print axioms binaryOrderCriterion13_of_cores

/-- Each actual marked source has a unique accepted representative of the
same size and exact endpoint label in the computed finite atlas. -/
theorem computed_marked_atlas_through13_of_cores
    (core12 : BinaryCoreComplete 12 Order12.certificates)
    (core13 : WeakObstructionComplete 13 Order13.certificates)
    (M : MarkedOrder.{0}) [Finite M.Point] {n : Nat}
    (size : Nat.card M.Point = n+1) (positive : 0 < n) (small : n+1 ≤ 13)
    (a i b j : Nat) :
    HasAtlasProfile M a i b j ↔
      ∃! row, row ∈ atlasRowsOfProfile n a i b j ∧
        ∃ order : StrictOrder (n+1) row, ∃ iso : CategoryOrder order ≃o M.Point,
          iso (Fin.last n) = M.mark := by
  simpa only [mem_atlasRowsOfProfile] using
    canonicalAtlas_exact M (binaryOrderCriterion13_of_cores core12 core13) size positive small a i b j

#print axioms computed_marked_atlas_through13_of_cores

end FiniteTopology.MarkedOrder
