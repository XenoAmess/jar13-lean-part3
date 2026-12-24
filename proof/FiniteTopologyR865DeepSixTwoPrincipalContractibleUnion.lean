module

public import FiniteTopologyR865DeepSixRepeatedMiddleFourMinimumCommonOutside

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology ContinuousMap

/-- A finite order covered by two principal lower ideals is contractible when
their intersection has a greatest point. -/
theorem contractible_two_principal_when_common_has_top {P : Type*} [PartialOrder P] [Finite P]
    {left right center : P} (covered : ∀ p : P, p ≤ left ∨ p ≤ right)
    (toLeft : center ≤ left) (toRight : center ≤ right)
    (largest : ∀ p : P, p ≤ left → p ≤ right → p ≤ center) :
    ContractibleSpace (WithLowerSet P) := by
  let I := {p : P // p ≤ left ∧ p ≤ right}
  let upper : I := ⟨center,toLeft,toRight⟩
  have contracted : ContractibleSpace (WithLowerSet I) := by
    apply (contractible_iff_id_nullhomotopic _).mpr
    refine ⟨WithLowerSet.toLowerSet upper,?_⟩
    have constantEq : WithLowerSet.map (OrderHom.const I upper) =
        const (WithLowerSet I) (WithLowerSet.toLowerSet upper) := by ext p; rfl
    rw [← constantEq]
    simpa only [WithLowerSet.map_id] using lowerSet_homotopic_of_pointwise_le
      (OrderHom.id : I →o I) (OrderHom.const I upper)
      (fun p => largest p.val p.property.1 p.property.2)
  have union := contractible_pair_union_of_contractible_common_lower contracted
  let allToP : {p : P // p ≤ left ∨ p ≤ right} ≃o P :=
    ⟨⟨Subtype.val,fun p => ⟨p,covered p⟩,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  exact (lowerSetHomeomorph allToP).contractibleSpace_iff.mp union

theorem four_points_categorically_separated_require_four {X : Type*} [TopologicalSpace X]
    (representatives : Fin 4 → X)
    (separation : ∀ i j : Fin 4, i ≠ j → ∀ U : Set X,
      representatives i ∈ U → representatives j ∈ U → ¬ IsCategoricalOpen U)
    {b : Nat} (cover : HasCategoricalOpenCover X b) : 4 ≤ b := by
  obtain ⟨opens,categorical,covers⟩ := cover
  choose position present using fun i : Fin 4 => covers (representatives i)
  have inj : Function.Injective position := by
    intro i j equal
    by_contra off
    have other : representatives j ∈ opens (position i) := equal.symm ▸ present j
    exact separation i j off (opens (position i)) (present i) other (categorical (position i))
  have count := Fintype.card_le_of_injective position inj
  simpa only [Fintype.card_fin] using count

#print axioms contractible_two_principal_when_common_has_top
#print axioms four_points_categorically_separated_require_four

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle
