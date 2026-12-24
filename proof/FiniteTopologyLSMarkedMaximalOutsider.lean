module

public import FiniteTopologyLSMarkedThirteenDualPathModernAtlasSupport
public import FiniteTopologyLSSubdivisionCover
import all FiniteTopologyLSDiscreteMaxima
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Set Topology ContinuousMap ThirteenDualPath
open private DiscreteMaxima.principal_lower_categorical from FiniteTopologyLSDiscreteMaxima

private theorem categorical_contractible_downset {P : Type*} [PartialOrder P]
    (W : Set P) (lower : IsLowerSet W) (contractible : ContractibleSpace (WithLowerSet W)) :
    IsCategoricalOpen {z : WithLowerSet P | z.ofLowerSet ∈ W} := by
  let U : Set (WithLowerSet P) := {z | z.ofLowerSet ∈ W}
  let restrict : U →o W := ⟨fun z => ⟨z.val.ofLowerSet,z.property⟩, fun _ _ h => h⟩
  let includeOrder : W →o P := ⟨Subtype.val,fun _ _ h => h⟩
  let into := (WithLowerSet.map restrict).comp (liftLowerSubspace U)
  let intoAmbient := WithLowerSet.map includeOrder
  obtain ⟨point,contract⟩ := (contractible_iff_id_nullhomotopic _).mp contractible
  have homotopy := ((Homotopic.refl into).hcomp contract).hcomp (Homotopic.refl intoAmbient)
  refine ⟨IsLowerSet.isOpen_iff_isLowerSet.mpr (fun _ _ h z => lower h z),intoAmbient point,?_⟩
  exact homotopy

private theorem complete_endpoint_two {P : Type*} [PartialOrder P] {a i : Nat}
    (value : EndpointAt P a i) (two : HasCategoricalOpenCover (WithLowerSet P) 2) : (a,i) = (2,0) := by
  obtain ⟨ordinary,stable,_,earliest⟩ := value
  have coverUpper : a ≤ 2 := Nat.le_of_not_gt (fun larger => ordinary.2 2 larger two)
  have coverLower : 2 ≤ a := Nat.le_of_not_gt (fun tooSmall => stable.2 0 a tooSmall ordinary.1)
  have depth : i = 0 := Nat.eq_zero_of_not_pos (fun later => earliest 0 later two)
  exact Prod.ext (Nat.le_antisymm coverUpper coverLower) depth

theorem no_profile_with_lower_link_and_coprincipal_cover
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j)
    (lower : ContractibleSpace (WithUpperSet {x : M.Point // x < M.mark}))
    (cap : M.Point) (distinct : cap ≠ M.mark)
    (covered : ∀ x : M.Point, x ≤ M.mark ∨ x ≤ cap) :
    False := by
  let m := M.mark
  let D := {x : M.Point // x ≠ m}
  let W : Set D := {x | x.val < m}
  let capInD : D := ⟨cap,distinct⟩
  have beforeTwo : HasCategoricalOpenCover (WithLowerSet M.Point) 2 := by
    apply hasCategoricalOpenCover_two_iff.mpr
    refine ⟨Iic (WithLowerSet.toLowerSet m),Iic (WithLowerSet.toLowerSet cap),
      DiscreteMaxima.principal_lower_categorical _,DiscreteMaxima.principal_lower_categorical _,?_⟩
    exact eq_univ_of_forall fun x => covered x.ofLowerSet
  let shapes : W ≃o {x : M.Point // x < m} :=
    ⟨⟨fun x => ⟨x.val.val,x.property⟩,fun x => ⟨⟨x.val,ne_of_lt x.property⟩,x.property⟩,
      fun _ => rfl, fun _ => rfl⟩,Iff.rfl⟩
  have contractW : ContractibleSpace (WithLowerSet W) :=
    (lowerSetHomeomorph shapes).contractibleSpace_iff.mpr
      ((contractible_upperSet_iff_lowerSet _).mp lower)
  have afterTwo : HasCategoricalOpenCover (WithLowerSet D) 2 := by
    apply hasCategoricalOpenCover_two_iff.mpr
    refine ⟨{x | x.ofLowerSet ∈ W},Iic (WithLowerSet.toLowerSet capInD),
      categorical_contractible_downset W (fun _ _ h w => lt_of_le_of_lt h w) contractW,
      DiscreteMaxima.principal_lower_categorical _,?_⟩
    apply eq_univ_of_forall
    intro x
    rcases covered x.ofLowerSet.val with h | h
    · exact Or.inl (lt_of_le_of_ne h x.ofLowerSet.property)
    · exact Or.inr h
  obtain ⟨changed,_,_,before,after⟩ := actual_endpoints M actual
  exact changed ((complete_endpoint_two before beforeTwo).trans (complete_endpoint_two after afterTwo).symm)

theorem no_maximal_profile_single_outsider
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j)
    (lower : ContractibleSpace (WithUpperSet {x : M.Point // x < M.mark}))
    (none : Nat.card {x : M.Point // M.mark < x} = 0)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    False := by
  obtain ⟨cap,only⟩ := Nat.card_eq_one_iff_exists.mp one
  apply no_profile_with_lower_link_and_coprincipal_cover M actual lower cap.val
    (fun eq => cap.property.1 (le_of_eq eq))
  intro x
  by_cases below : x ≤ M.mark
  · exact Or.inl below
  have notAbove : ¬ M.mark ≤ x := by
    intro above
    have lt : M.mark < x := lt_of_le_not_ge above below
    have positive : 0 < Nat.card {z : M.Point // M.mark < z} :=
      Nat.card_pos_iff.mpr ⟨⟨⟨x,lt⟩⟩,inferInstance⟩
    omega
  have same : x = cap.val := congrArg Subtype.val (only ⟨x,below,notAbove⟩)
  exact Or.inr (le_of_eq same)

#print axioms no_profile_with_lower_link_and_coprincipal_cover
#print axioms no_maximal_profile_single_outsider

end FiniteTopology.MarkedOrder.ThirteenOneSide