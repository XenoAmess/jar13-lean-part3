module

public import FiniteTopologyLSComputedMarkedAtlas13OfCoresWithRetained
public import FiniteTopologyObstructionStructure

@[expose] public section

namespace FiniteTopology

def ConnectedWeakTwoNonDiagonalProfileAt (n a i b j : Nat) : Prop :=
  (a, i) ≠ (b, j) ∧
  ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P) (_ : DecidableEq P) (x : P),
    Nat.card P = n ∧ orderComponentCount P = 1 ∧ IsWeakPoint x ∧
      OrderCategoryDepthAt P 2 2 a i ∧ OrderCategoryDepthAt {y : P // y ≠ x} 2 2 b j

namespace MarkedOrder

open Topology ObstructionStructure

theorem endpoint_realized_iff_atlas_nonempty {n cap : Nat} (criterion : BinaryOrderCriterion cap)
    (positive : 0 < n) (small : n + 1 ≤ cap)
    (a i b j : Nat) :
    ConnectedWeakTwoNonDiagonalProfileAt (n + 1) a i b j ↔
      (atlasRowsOfProfile n a i b j).Nonempty := by
  constructor
  · rintro ⟨changed, P, order, finite, equality, x, size, connected, weak, before, after⟩
    let M : MarkedOrder.{0} := ⟨P, order, x⟩
    letI : Finite M.Point := inferInstanceAs (Finite P)
    have profile : HasAtlasProfile M a i b j :=
      ⟨changed, inferInstance, connected, finite, equality, weak, before, after⟩
    obtain ⟨row, ⟨checked, _, _, _⟩, _⟩ :=
      (canonicalAtlas_exact M criterion size positive small a i b j).mp profile
    exact ⟨row, (mem_atlasRowsOfProfile n a i b j row).mpr checked⟩
  · rintro ⟨row, listed⟩
    have checked := (mem_atlasRowsOfProfile n a i b j row).mp listed
    have profile := (Bool.and_eq_true_iff.mp checked).2
    have legal : orderCheck (n + 1) row = true := by
      by_contra invalid
      simp [markedPairCheck, invalid] at profile
    let order := orderCheck_sound legal
    let M := ofRows order (Fin.last n)
    obtain ⟨changed, _, connected, profiles⟩ :=
      (markedPairCheck_iff criterion order positive small a i b j).mp profile
    obtain ⟨finite, equality, holds⟩ := profiles
    obtain ⟨weak, before, after⟩ := holds
    have size : Nat.card M.Point = n + 1 := by
      change Nat.card (Fin (n + 1)) = n + 1
      simp
    exact ⟨changed, M.Point, M.order, finite, equality, M.mark,
      size, connected, weak, before, after⟩

def WeakTwoDepthBoundThrough13 : Prop :=
  ∀ (P : Type) [PartialOrder P] [Finite P], Nat.card P ≤ 13 →
    ∀ stable : HasStableCategory P 2, leastStableSubdivisionDepth stable ≤ 2

theorem spectrum_coordinates_bounded_of_depth_bound
    (depthBound : WeakTwoDepthBoundThrough13) {n a i b j : Nat} (small : n + 1 ≤ 13)
    (realized : ConnectedWeakTwoNonDiagonalProfileAt (n + 1) a i b j) :
    a ≤ n + 1 ∧ i ≤ 2 ∧ b ≤ n ∧ j ≤ 2 := by
  obtain ⟨_, P, _, _, _, x, size, _, _, source, target⟩ := realized
  let Q := {z : P // z ≠ x}
  have qsize : Nat.card Q = n := by
    have pcount : Fintype.card P = n + 1 := Nat.card_eq_fintype_card.symm.trans size
    simp only [Q, Nat.card_eq_fintype_card, ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  have sourceMaximum : (maxima P).card ≤ n + 1 :=
    (Finset.card_le_univ _).trans (Nat.card_eq_fintype_card.symm.trans size).le
  have targetMaximum : (maxima Q).card ≤ n :=
    (Finset.card_le_univ _).trans (Nat.card_eq_fintype_card.symm.trans qsize).le
  obtain ⟨ordinaryP, _, stableP, depthP⟩ := source
  obtain ⟨ordinaryQ, _, stableQ, depthQ⟩ := target
  refine ⟨?_, depthP ▸ depthBound P (size.symm ▸ small) stableP, ?_, ?_⟩
  · exact (Nat.le_of_not_gt fun h => ordinaryP.2 _ h (hasCategoricalOpenCover_maxima P)).trans
      sourceMaximum
  · exact (Nat.le_of_not_gt fun h => ordinaryQ.2 _ h (hasCategoricalOpenCover_maxima Q)).trans
      targetMaximum
  · exact depthQ ▸ depthBound Q (by omega) stableQ

abbrev EndpointCoordinates := (Nat × Nat) × (Nat × Nat)

def boundedEndpointCoordinates (n : Nat) : Finset EndpointCoordinates :=
  ((Finset.range (n + 2)).product (Finset.range 3)).product
    ((Finset.range (n + 1)).product (Finset.range 3))

def endpointSpectrumThrough13 (n : Nat) : Finset EndpointCoordinates :=
  (boundedEndpointCoordinates n).filter fun label =>
    (atlasRowsOfProfile n label.1.1 label.1.2 label.2.1 label.2.2).Nonempty

theorem mem_endpointSpectrumThrough13_of_depth_bound {n : Nat}
    (criterion : BinaryOrderCriterion 13) (depthBound : WeakTwoDepthBoundThrough13)
    (positive : 0 < n) (small : n + 1 ≤ 13) (a i b j : Nat) :
    ((a, i), (b, j)) ∈ endpointSpectrumThrough13 n ↔
      ConnectedWeakTwoNonDiagonalProfileAt (n + 1) a i b j := by
  rw [endpointSpectrumThrough13, Finset.mem_filter]
  constructor
  · intro member
    exact (endpoint_realized_iff_atlas_nonempty criterion positive small a i b j).mpr member.2
  · intro profile
    obtain ⟨ordinaryP, depthP, ordinaryQ, depthQ⟩ :=
      spectrum_coordinates_bounded_of_depth_bound depthBound small profile
    refine ⟨?_, (endpoint_realized_iff_atlas_nonempty criterion positive small a i b j).mp profile⟩
    have aBound : a < n + 2 := Nat.lt_succ_of_le ordinaryP
    have bBound : b < n + 1 := Nat.lt_succ_of_le ordinaryQ
    have iBound : i < 3 := Nat.lt_succ_of_le depthP
    have jBound : j < 3 := Nat.lt_succ_of_le depthQ
    exact Finset.mem_product.mpr ⟨
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr aBound, Finset.mem_range.mpr iBound⟩,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr bBound, Finset.mem_range.mpr jBound⟩⟩

theorem computed_endpoint_spectrum_through13_of_cores_and_depth {n a i b j : Nat}
    (core12 : BinaryCoreComplete 12 Order12.certificates)
    (core13 : WeakObstructionComplete 13 Order13.certificates)
    (depthBound : WeakTwoDepthBoundThrough13)
    (positive : 0 < n) (small : n + 1 ≤ 13) :
    ((a, i), (b, j)) ∈ endpointSpectrumThrough13 n ↔
      ConnectedWeakTwoNonDiagonalProfileAt (n + 1) a i b j :=
  mem_endpointSpectrumThrough13_of_depth_bound (binaryOrderCriterion13_of_cores core12 core13)
    depthBound positive small a i b j

#print axioms endpoint_realized_iff_atlas_nonempty
#print axioms spectrum_coordinates_bounded_of_depth_bound
#print axioms computed_endpoint_spectrum_through13_of_cores_and_depth

end MarkedOrder
end FiniteTopology
