module

public import FiniteTopologyLSMarkedSingleOutsiderDepth
import all FiniteTopologyLSMarkedSingleOutsiderDepth
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology ThirteenDualPath
open private lower_contractible_of_comparable_point from FiniteTopologyLSMarkedSingleOutsiderDepth

theorem single_outsider_first_covers_of_weak_point
    (M : MarkedOrder.{0}) [Finite M.Point] (weak : IsWeakPoint M.mark)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision M.Point 1)) 2 ∧
      HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision {x : M.Point // x ≠ M.mark} 1)) 2 := by
  classical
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
  exact ⟨sourceFirst,targetFirst⟩

theorem EndpointAt.depth_eq_of_first_cover {P : Type*} [PartialOrder P] {a i : Nat}
    (profile : EndpointAt P a i)
    (cover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2) :
    i = if a = 2 then 0 else 1 := by
  obtain ⟨ordinary,stable,first,earlier⟩ := profile
  have bound : i ≤ 1 := Nat.le_of_not_gt (fun later => earlier 1 later cover)
  by_cases two : a = 2
  · subst a
    change i = 0
    exact Nat.eq_zero_of_not_pos (fun hi => earlier 0 hi ordinary.1)
  · have notBelow : 2 ≤ a := Nat.le_of_not_gt (fun small => stable.2 0 a small ordinary.1)
    have notZero : i ≠ 0 := by
      intro zero
      subst i
      exact ordinary.2 2 (by omega) first
    simpa only [ite_eq_right two] using (show i = 1 by omega)

theorem actual_single_outsider_depths_determined_by_ordinary
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    i = (if a = 2 then 0 else 1) ∧ j = (if b = 2 then 0 else 1) := by
  have weak : IsWeakPoint M.mark := by
    classical
    let _ : Fintype M.Point := Fintype.ofFinite _
    obtain ⟨_,_,_,profiles⟩ := actual
    exact profiles.holds.1
  obtain ⟨coverBefore,coverAfter⟩ := single_outsider_first_covers_of_weak_point M weak one
  obtain ⟨_,_,_,before,after⟩ := actual_endpoints M actual
  exact ⟨EndpointAt.depth_eq_of_first_cover before coverBefore,EndpointAt.depth_eq_of_first_cover after coverAfter⟩

#print axioms single_outsider_first_covers_of_weak_point
#print axioms actual_single_outsider_depths_determined_by_ordinary

end FiniteTopology.MarkedOrder.ThirteenOneSide
