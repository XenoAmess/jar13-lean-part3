module

public import FiniteTopologyLSSubdivisionColourCover
public import FiniteTopologyLSMarkedMaximalOutsiderCover
public import FiniteTopologyLSMarkedSingleOutsiderDepth
import all FiniteTopologyLSMarkedSingleOutsiderDepth
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Set Topology ContinuousMap ThirteenDualPath
open private lower_contractible_of_comparable_point from FiniteTopologyLSMarkedSingleOutsiderDepth

private theorem joined_lower_of_le {P : Type*} [PartialOrder P] {x y : P} (le : x ≤ y) :
    Joined (WithLowerSet.toLowerSet x) (WithLowerSet.toLowerSet y) := by
  let left : Unit →o P := OrderHom.const Unit x
  let right : Unit →o P := OrderHom.const Unit y
  obtain ⟨deform⟩ := lowerSet_homotopic_of_pointwise_le left right (fun _ => le)
  let point := WithLowerSet.toLowerSet ()
  exact ⟨{
    toFun := fun t => deform (t,point)
    continuous_toFun := deform.continuous.comp (continuous_id.prodMk continuous_const)
    source' := deform.map_zero_left point
    target' := deform.map_one_left point
  }⟩

private theorem joined_after_weak_deletion {P : Type*} [PartialOrder P] [Finite P] (m : P)
    (connected : orderComponentCount P = 1) (weak : IsWeakPoint m) :
    ∃ base : {x : P // x ≠ m}, ∀ x : {x : P // x ≠ m},
      Joined (WithLowerSet.toLowerSet x) (WithLowerSet.toLowerSet base) := by
  classical
  let D := {x : P // x ≠ m}
  let C := ComparableLink m
  have hc : ContractibleSpace (WithLowerSet C) :=
    (contractible_upperSet_iff_lowerSet C).mp (comparableLink_contractible_of_weakPoint m weak)
  let : ContractibleSpace (WithLowerSet C) := hc
  obtain ⟨p⟩ := (inferInstance : Nonempty (WithLowerSet C))
  let inc : C →o D := ⟨fun x => ⟨x.val,x.property.elim ne_of_lt (fun h => h.ne.symm)⟩,fun _ _ h => h⟩
  let base := inc p.ofLowerSet
  let replace (x : P) : D := if h : x = m then base else ⟨x,h⟩
  have link (x : C) : Joined (WithLowerSet.toLowerSet (inc x)) (WithLowerSet.toLowerSet base) :=
    (PathConnectedSpace.joined (WithLowerSet.toLowerSet x) p).map (WithLowerSet.map inc).continuous
  have edge {x y : P} (le : x ≤ y) :
      Joined (WithLowerSet.toLowerSet (replace x)) (WithLowerSet.toLowerSet (replace y)) := by
    by_cases atX : x = m <;> by_cases atY : y = m
    · simp [replace,atX,atY,Joined.refl]
    · have lt : m < y := lt_of_le_of_ne (atX ▸ le) (Ne.symm atY)
      let c : C := ⟨y,Or.inr lt⟩
      have image : inc c = replace y := Subtype.ext (by
        change y = (replace y).val
        simp [replace,atY])
      rw [show replace x = base from dite_eq_left atX, ←image]
      exact (link c).symm
    · have lt : x < m := lt_of_le_of_ne (atY ▸ le) atX
      let c : C := ⟨x,Or.inl lt⟩
      have image : inc c = replace x := Subtype.ext (by
        change x = (replace x).val
        simp [replace,atX])
      rw [show replace y = base from dite_eq_left atY, ←image]
      exact link c
    · apply joined_lower_of_le
      change (replace x).val ≤ (replace y).val
      simpa only [replace,atX,atY,dite_false] using le
  have transfer {x y : P} (path : Relation.ReflTransGen (fun a b : P => a ≤ b ∨ b ≤ a) x y) :
      Joined (WithLowerSet.toLowerSet (replace x)) (WithLowerSet.toLowerSet (replace y)) := by
    induction path with
    | refl => exact Joined.refl _
    | tail _ step ih => exact ih.trans (step.elim (fun h => edge h) (fun h => (edge h).symm))
  refine ⟨base,fun x => ?_⟩
  have reaches := (orderComponentCount_eq_one_iff_connected m).mp connected x.val
  simpa only [replace,x.property,dite_false,dite_true] using transfer reaches

private theorem joined_lower_of_order_connected {P : Type*} [PartialOrder P] [Finite P] {p : P}
    (connected : orderComponentCount P = 1) (x : P) :
    Joined (WithLowerSet.toLowerSet x) (WithLowerSet.toLowerSet p) := by
  have reaches := (orderComponentCount_eq_one_iff_connected p).mp connected x
  induction reaches with
  | refl => exact Joined.refl _
  | tail _ step ih =>
    exact ih.trans (step.elim (fun h => joined_lower_of_le h) (fun h => (joined_lower_of_le h).symm))

/-- Antichain outsiders force two categorical opens by the second subdivision at each
end of an actual weak deletion, regardless of the number of outsiders. -/
theorem actual_outsider_antichain_depth_bound
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j)
    (anti : ∀ x y : {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x}, x ≤ y → x = y) :
    i ≤ 2 ∧ j ≤ 2 := by
  classical
  let m := M.mark
  let P := M.Point
  let D := {x : P // x ≠ m}
  let C := ComparableLink m
  let A : Set P := {x | x ≤ m ∨ m ≤ x}
  let B : Set P := {x | ¬ x ≤ m ∧ ¬ m ≤ x}
  let CInD : Set D := {x | x.val < m ∨ m < x.val}
  let BInD : Set D := {x | x.val ∈ B}
  have markedWeak : IsWeakPoint m := by
    let _ : Fintype P := Fintype.ofFinite _
    obtain ⟨_,_,_,profiles⟩ := actual
    exact profiles.holds.1
  obtain ⟨_,connected,_,before,after⟩ := actual_endpoints M actual
  have coverP : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 2)) 2 := by
    change HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision (BarycentricSubdivision P))) 2
    apply subdivision_two_has_categorical_cover_of_contractible_antichain A B m
    · intro x
      by_cases a : x ≤ m
      · exact Or.inl (Or.inl a)
      by_cases b : m ≤ x
      · exact Or.inl (Or.inr b)
      exact Or.inr ⟨a,b⟩
    · exact lower_contractible_of_comparable_point ⟨m,Or.inl le_rfl⟩ (fun x => x.property)
    · exact anti
    · intro x
      exact joined_lower_of_order_connected connected x.val
  have lifted : CInD ≃o C :=
    ⟨⟨fun x => ⟨x.val.val,x.property⟩,
      fun x => ⟨⟨x.val,x.property.elim ne_of_lt (fun h => h.ne.symm)⟩,x.property⟩,
      fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  obtain ⟨bD,reaches⟩ := joined_after_weak_deletion m connected markedWeak
  have coverD : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision D 2)) 2 := by
    change HasCategoricalOpenCover (WithLowerSet (BarycentricSubdivision (BarycentricSubdivision D))) 2
    apply subdivision_two_has_categorical_cover_of_contractible_antichain CInD BInD bD
    · intro x
      by_cases a : x.val ≤ m
      · exact Or.inl (Or.inl (lt_of_le_of_ne a x.property))
      by_cases b : m ≤ x.val
      · exact Or.inl (Or.inr (lt_of_le_of_ne b x.property.symm))
      exact Or.inr ⟨a,b⟩
    · exact (lowerSetHomeomorph lifted).contractibleSpace_iff.mpr
        ((contractible_upperSet_iff_lowerSet C).mp (comparableLink_contractible_of_weakPoint m markedWeak))
    · intro x y le
      exact Subtype.ext (Subtype.ext (congrArg (fun z : B => z.val)
        (anti ⟨x.val.val,x.property⟩ ⟨y.val.val,y.property⟩ le)))
    · intro x
      exact reaches x.val
  exact ⟨Nat.le_of_not_gt fun later => before.2.2.2 2 later coverP,
    Nat.le_of_not_gt fun later => after.2.2.2 2 later coverD⟩

theorem maximal_mark_two_outsiders_depth_and_ordinary_bounds
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j) (markMax : IsMax M.mark)
    (contract : ContractibleSpace (WithUpperSet {x : M.Point // x < M.mark}))
    (two : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 2) :
    a ≤ 3 ∧ b ≤ 3 ∧ i ≤ 2 ∧ j ≤ 2 := by
  obtain ⟨anti,source,target⟩ := actual_maximal_mark_two_outsiders M actual markMax contract two
  exact ⟨source,target,actual_outsider_antichain_depth_bound M actual anti⟩

#print axioms actual_outsider_antichain_depth_bound
#print axioms maximal_mark_two_outsiders_depth_and_ordinary_bounds

private theorem EndpointAt.small_colour_endpoint {P : Type*} [PartialOrder P] {a i : Nat}
    (exact : EndpointAt P a i) (ordinaryCap : a ≤ 3) (depthCap : i ≤ 2) :
    (a,i) = (2,0) ∨ (a,i) = (3,1) ∨ (a,i) = (3,2) := by
  obtain ⟨ordinary,stable,attains,earlier⟩ := exact
  have two : 2 ≤ a := Nat.le_of_not_gt (fun lower => stable.2 0 a lower ordinary.1)
  have zero : i = 0 ↔ a = 2 := by
    constructor
    · intro equal
      subst i
      exact Nat.le_antisymm (Nat.le_of_not_gt (fun more => ordinary.2 2 more attains)) two
    · intro equal
      subst a
      exact Nat.eq_zero_of_not_pos (fun later => earlier 0 later ordinary.1)
  have pick : (a = 2 ∧ i = 0) ∨ (a = 3 ∧ i = 1) ∨ (a = 3 ∧ i = 2) := by omega
  rcases pick with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- With empty strict upper link and two outsiders, every actual endpoint lies in this
three-element set. The actual change condition requires distinct source and target pairs. -/
theorem actual_maximal_two_outsider_endpoint_constraint
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j)
    (contract : ContractibleSpace (WithUpperSet {x : M.Point // x < M.mark}))
    (upperEmpty : Nat.card {x : M.Point // M.mark < x} = 0)
    (two : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 2) :
    ((a,i) = (2,0) ∨ (a,i) = (3,1) ∨ (a,i) = (3,2)) ∧
      ((b,j) = (2,0) ∨ (b,j) = (3,1) ∨ (b,j) = (3,2)) ∧ (a,i) ≠ (b,j) := by
  have maxMark : IsMax M.mark := by
    intro x h
    by_contra notBelow
    have nonempty : Nonempty {y : M.Point // M.mark < y} := ⟨⟨x,lt_of_le_not_ge h notBelow⟩⟩
    have positive : 0 < Nat.card {y : M.Point // M.mark < y} :=
      Nat.card_pos_iff.mpr ⟨nonempty,inferInstance⟩
    omega
  obtain ⟨aCap,bCap,iCap,jCap⟩ :=
    maximal_mark_two_outsiders_depth_and_ordinary_bounds M actual maxMark contract two
  obtain ⟨different,_,_,before,after⟩ := actual_endpoints M actual
  exact ⟨EndpointAt.small_colour_endpoint before aCap iCap,
    EndpointAt.small_colour_endpoint after bCap jCap,different⟩

#print axioms actual_maximal_two_outsider_endpoint_constraint
end FiniteTopology.MarkedOrder.ThirteenOneSide