module

public import FiniteTopologyLSMarkedThirteenDualPathModernAtlasSupport
public import FiniteTopologyLSSubdivisionCover
public import FiniteTopologyWeakPointLink

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ContinuousMap ThirteenDualPath

private theorem lower_contractible_of_comparable_point {P : Type*} [PartialOrder P]
    (p : P) (comparable : ∀ x : P, x ≤ p ∨ p ≤ x) :
    ContractibleSpace (WithLowerSet P) := by
  classical
  let h : P →o P :=
    ⟨fun x => if x ≤ p then p else x, by
      intro x y le
      by_cases yo : y ≤ p
      · have xo := le.trans yo
        simp [xo,yo]
      · by_cases xo : x ≤ p
        · simpa [xo,yo] using (comparable y).resolve_left yo
        · simpa [xo,yo] using le⟩
  have dominates : ∀ x, OrderHom.id x ≤ h x := by
    intro x
    change x ≤ (if x ≤ p then p else x)
    by_cases le : x ≤ p
    · simpa only [ite_eq_left le] using le
    · simp only [ite_eq_right le,le_rfl]
  have above : ∀ x, OrderHom.const P p x ≤ h x := by
    intro x
    change p ≤ (if x ≤ p then p else x)
    by_cases le : x ≤ p
    · simp only [ite_eq_left le,le_rfl]
    · simpa only [ite_eq_right le] using (comparable x).resolve_left le
  exact (contractible_iff_id_nullhomotopic _).mpr
    ⟨WithLowerSet.toLowerSet p, (lowerSet_homotopic_of_pointwise_le _ _ dominates).trans
      (lowerSet_homotopic_of_pointwise_le _ _ above).symm⟩

theorem actual_single_outsider_depth_bound
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    i ≤ 1 ∧ j ≤ 1 := by
  classical
  let _ : Fintype M.Point := Fintype.ofFinite _
  have weak : IsWeakPoint M.mark := by
    obtain ⟨_,_,_,profiles⟩ := actual
    exact profiles.holds.1
  obtain ⟨outside,only⟩ := Nat.card_eq_one_iff_exists.mp one
  let z := outside.val
  have near (x : M.Point) (notZ : x ≠ z) : x ≤ M.mark ∨ M.mark ≤ x := by
    by_contra failure
    have incomparable : ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x :=
      ⟨fun h => failure (Or.inl h),fun h => failure (Or.inr h)⟩
    exact notZ (congrArg Subtype.val (only ⟨x,incomparable⟩))
  let mPastZ : {x : M.Point // x ≠ z} :=
    ⟨M.mark,fun mZ => outside.property.2 (le_of_eq mZ)⟩
  have sourceContraction : ContractibleSpace (WithLowerSet {x : M.Point // x ≠ z}) :=
    lower_contractible_of_comparable_point mPastZ (fun x => near x.val x.property)
  let zPastM : {x : M.Point // x ≠ M.mark} :=
    ⟨z,fun equal => outside.property.1 (le_of_eq equal)⟩
  let savedLink : {x : {y : M.Point // y ≠ M.mark} // x ≠ zPastM} ≃o ComparableLink M.mark :=
    ⟨⟨fun x => ⟨x.val.val,by
        rcases near x.val.val (fun equal => x.property (Subtype.ext equal)) with le | le
        · exact Or.inl (lt_of_le_of_ne le x.val.property)
        · exact Or.inr (lt_of_le_of_ne le x.val.property.symm)⟩,
      fun x => ⟨⟨x.val,x.property.elim ne_of_lt (fun lt => (ne_of_lt lt).symm)⟩,by
        intro equal
        have atZ : x.val = z := congrArg Subtype.val equal
        rcases x.property with lt | lt
        · apply outside.property.1
          change z ≤ M.mark
          rw [←atZ]
          exact lt.le
        · apply outside.property.2
          change M.mark ≤ z
          rw [←atZ]
          exact lt.le⟩,
      fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  have linkContractible :=
    (contractible_upperSet_iff_lowerSet (ComparableLink M.mark)).mp
      (comparableLink_contractible_of_weakPoint M.mark weak)
  have targetContraction :
      ContractibleSpace (WithLowerSet {x : {y : M.Point // y ≠ M.mark} // x ≠ zPastM}) :=
    (lowerSetHomeomorph savedLink).contractibleSpace_iff.mpr linkContractible
  have sourceFirst : HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision M.Point)) 2 :=
    hasCategoricalOpenCover_two_iff.mpr
      (subdivision_hasTwoCategoricalOpens_of_contractible_deletion z sourceContraction)
  have targetFirst :
      HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision {x : M.Point // x ≠ M.mark})) 2 :=
    hasCategoricalOpenCover_two_iff.mpr
      (subdivision_hasTwoCategoricalOpens_of_contractible_deletion zPastM targetContraction)
  obtain ⟨_,_,_,before,after⟩ := actual_endpoints M actual
  exact ⟨Nat.le_of_not_gt (fun later => before.2.2.2 1 later sourceFirst),
    Nat.le_of_not_gt (fun later => after.2.2.2 1 later targetFirst)⟩

#print axioms actual_single_outsider_depth_bound

end FiniteTopology.MarkedOrder.ThirteenOneSide