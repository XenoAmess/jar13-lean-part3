module

public import FiniteTopologyLSWeakDeletionHighTargetAddEight
public import FiniteTopologyWeakDeletionComponents
public import FiniteTopologyOrderComponentComplement
public import FiniteTopologySmallLSSubdivisionSum
public import FiniteTopologySmallLSComponentsAdditivity
public import FiniteTopologySmallLSCategoryBounds

@[expose] public section

/-! The sharp cardinal lower bound also holds on a disconnected source. -/

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u

/-- A strict ordinary increase to (b) under an actual weak point
deletion costs at least (b+8) points. Other components contribute
their own categories and at least as many points. -/
theorem card_ge_targetOrdinary_add_eight_of_weakDeletion_rise
    {P : Type u} [PartialOrder P] [Finite P] {p : P} (weak : IsWeakPoint p)
    {a b : Nat} (before : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {x : P // x ≠ p}) b) (rise : a < b) :
    b + 8 ≤ Nat.card P := by
  classical
  let i : OrderComponent P := Quotient.mk (comparabilitySetoid P) p
  let A : Set P := orderComponentSet i
  let localPoint : A := ⟨p, rfl⟩
  let Rest := (↑Aᶜ : Type u)
  let closed := orderComponentSet_comparability_closed i
  by_cases other : Nonempty Rest
  · letI : Nonempty A := ⟨localPoint⟩
    letI : Nonempty Rest := other
    let D := {x : A // x ≠ localPoint}
    have localWeak := (isWeakPoint_orderComponent_iff localPoint).mpr weak
    letI : Nonempty D := nonempty_delete_weakPoint localPoint localWeak
    letI : Fintype A := Fintype.ofFinite A
    letI : Fintype D := Fintype.ofFinite D
    letI : Fintype Rest := Fintype.ofFinite Rest
    obtain ⟨aLocal, beforeLocal⟩ := (hasCategoricalOpenCover_maxima A).exists_ordinaryCategory
    obtain ⟨bLocal, afterLocal⟩ := (hasCategoricalOpenCover_maxima D).exists_ordinaryCategory
    obtain ⟨c, restCategory⟩ := (hasCategoricalOpenCover_maxima Rest).exists_ordinaryCategory
    have former := before.unique ((beforeLocal.sum restCategory).of_homeomorph
      ((lowerSetHomeomorph (orderIso_sumCompl A closed).symm).trans (lowerSet_sum_homeomorph _ _)))
    have later := after.unique ((afterLocal.sum restCategory).of_homeomorph
      (lowerSet_delete_orderComponent_homeomorph localPoint))
    have positive := beforeLocal.1.positive
    have localRise : aLocal < bLocal := by omega
    have localSize : bLocal + 8 ≤ Nat.card A :=
      connected_card_ge_targetOrdinary_add_eight_of_weakDeletion_rise
      localWeak (orderComponentCount_componentSet_eq_one i) (by omega)
      beforeLocal afterLocal localRise
    have restCap : c ≤ Nat.card Rest := by
      have maximaCap : c ≤ (maxima Rest).card :=
        Nat.le_of_not_gt fun tooFew => restCategory.2 _ tooFew (hasCategoricalOpenCover_maxima Rest)
      rw [Nat.card_eq_fintype_card]
      exact maximaCap.trans (Finset.card_le_univ _)
    have total : Nat.card A + Nat.card Rest = Nat.card P := by
      simpa only [Nat.card_sum] using Nat.card_congr (orderIso_sumCompl A closed).toEquiv
    omega
  · have connected : orderComponentCount P = 1 := by
      apply (orderComponentCount_eq_one_iff_connected p).mpr
      intro q
      have here : q ∈ A := Classical.byContradiction (fun absent => other ⟨(⟨q, absent⟩ : Rest)⟩)
      exact Quotient.exact here
    letI : Nonempty P := ⟨p⟩
    have positive := before.1.positive
    exact connected_card_ge_targetOrdinary_add_eight_of_weakDeletion_rise
      weak connected (by omega) before after rise

#print axioms card_ge_targetOrdinary_add_eight_of_weakDeletion_rise

end FiniteTopology
