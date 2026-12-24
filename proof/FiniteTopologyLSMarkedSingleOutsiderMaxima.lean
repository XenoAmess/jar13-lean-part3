module

public import FiniteTopologyLSMarkedSingleOutsiderDepth
public import FiniteTopologyLSMarkedMaximalOutsider
import all FiniteTopologyLSMarkedSingleOutsiderDepth
import all FiniteTopologyLSMarkedMaximalOutsider
import all FiniteTopologyLSDiscreteMaxima
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology Set ThirteenDualPath
open private lower_contractible_of_comparable_point from FiniteTopologyLSMarkedSingleOutsiderDepth
open private categorical_contractible_downset complete_endpoint_two from FiniteTopologyLSMarkedMaximalOutsider
open private DiscreteMaxima.principal_lower_categorical from FiniteTopologyLSDiscreteMaxima

private theorem cover_two_principal {P : Type*} [PartialOrder P] (u v : P)
    (cover : ∀ x : P, x ≤ u ∨ x ≤ v) : HasCategoricalOpenCover (WithLowerSet P) 2 :=
  hasCategoricalOpenCover_two_iff.mpr
    ⟨Iic (WithLowerSet.toLowerSet u),Iic (WithLowerSet.toLowerSet v),
      DiscreteMaxima.principal_lower_categorical _,DiscreteMaxima.principal_lower_categorical _,
      eq_univ_of_forall fun x => cover x.ofLowerSet⟩

theorem singleton_outsider_has_upper_successor
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat} (actual : HasAtlasProfile M a i b j)
    (z : M.Point) (outsider : ¬ z ≤ M.mark ∧ ¬ M.mark ≤ z)
    (only : ∀ x : M.Point, ¬ x ≤ M.mark → ¬ M.mark ≤ x → x = z) :
    ∃ y : M.Point, M.mark < y ∧ z ≤ y := by
  classical
  let _ : Fintype M.Point := Fintype.ofFinite _
  have weak : IsWeakPoint M.mark := by
    obtain ⟨_,_,_,profiles⟩ := actual
    exact profiles.holds.1
  have near (x : M.Point) (away : x ≠ z) : x ≤ M.mark ∨ M.mark ≤ x := by
    by_contra neg
    exact away (only x (fun h => neg (Or.inl h)) (fun h => neg (Or.inr h)))
  by_contra noSuccessor
  have cannotReach (x : M.Point) (away : x ≠ z) : ¬ z ≤ x := by
    intro bound
    rcases near x away with below | above
    · exact outsider.1 (bound.trans below)
    · have strict : M.mark < x := lt_of_le_of_ne above
        (fun equal => outsider.1 (bound.trans (le_of_eq equal.symm)))
      exact noSuccessor ⟨x,strict,bound⟩
  let W : Set M.Point := {x | x ≠ z}
  have lowerW : IsLowerSet W := by
    intro higher lower lesser outsideHigher
    exact fun eq => cannotReach higher outsideHigher (eq ▸ lesser)
  let markInW : W := ⟨M.mark,fun eq => outsider.2 (le_of_eq eq)⟩
  have contractW : ContractibleSpace (WithLowerSet W) :=
    lower_contractible_of_comparable_point markInW (fun x => near x.val x.property)
  have coverSource : HasCategoricalOpenCover (WithLowerSet M.Point) 2 := by
    apply hasCategoricalOpenCover_two_iff.mpr
    refine ⟨{x | x.ofLowerSet ∈ W},Iic (WithLowerSet.toLowerSet z),
      categorical_contractible_downset W lowerW contractW,DiscreteMaxima.principal_lower_categorical _,?_⟩
    apply eq_univ_of_forall
    intro x
    by_cases eq : x.ofLowerSet = z
    · exact Or.inr (le_of_eq eq)
    · exact Or.inl eq
  let D := {x : M.Point // x ≠ M.mark}
  let S : Set D := {x | x.val ≠ z}
  let zInD : D := ⟨z,fun eq => outsider.1 (le_of_eq eq)⟩
  have lowerS : IsLowerSet S := by
    intro higher lower lesser outsideHigher
    exact fun eq => cannotReach higher.val outsideHigher (eq ▸ (show lower.val ≤ higher.val from lesser))
  let matched : S ≃o ComparableLink M.mark :=
    ⟨⟨fun x => ⟨x.val.val,by
        rcases near x.val.val x.property with h | h
        · exact Or.inl (lt_of_le_of_ne h x.val.property)
        · exact Or.inr (lt_of_le_of_ne h x.val.property.symm)⟩,
      fun x => ⟨⟨x.val,x.property.elim ne_of_lt (fun lt => (ne_of_lt lt).symm)⟩,by
        intro equal
        rcases x.property with lt | lt
        · exact outsider.1 (equal ▸ lt.le)
        · exact outsider.2 (equal ▸ lt.le)⟩,
      fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  have contractS : ContractibleSpace (WithLowerSet S) :=
    (lowerSetHomeomorph matched).contractibleSpace_iff.mpr
      ((contractible_upperSet_iff_lowerSet _).mp (comparableLink_contractible_of_weakPoint M.mark weak))
  have coverTarget : HasCategoricalOpenCover (WithLowerSet D) 2 := by
    apply hasCategoricalOpenCover_two_iff.mpr
    refine ⟨{x | x.ofLowerSet ∈ S},Iic (WithLowerSet.toLowerSet zInD),
      categorical_contractible_downset S lowerS contractS,DiscreteMaxima.principal_lower_categorical _,?_⟩
    apply eq_univ_of_forall
    intro x
    by_cases eq : x.ofLowerSet.val = z
    · exact Or.inr (show x.ofLowerSet ≤ zInD from le_of_eq (Subtype.ext eq))
    · exact Or.inl eq
  obtain ⟨changed,_,_,before,after⟩ := actual_endpoints M actual
  exact changed ((complete_endpoint_two before coverSource).trans (complete_endpoint_two after coverTarget).symm)

theorem actual_single_outsider_no_two_upper_caps
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1)
    (u v : {x : M.Point // M.mark < x})
    (cover : ∀ y : {x : M.Point // M.mark < x}, y ≤ u ∨ y ≤ v) :
    False := by
  obtain ⟨z,unique⟩ := Nat.card_eq_one_iff_exists.mp one
  have only : ∀ x : M.Point, ¬ x ≤ M.mark → ¬ M.mark ≤ x → x = z.val :=
    fun x low high => congrArg Subtype.val (unique ⟨x,low,high⟩)
  obtain ⟨y,yAbove,zBelow⟩ := singleton_outsider_has_upper_successor M actual z.val z.property only
  have all (x : M.Point) : x ≤ u.val ∨ x ≤ v.val := by
    by_cases low : x ≤ M.mark
    · exact Or.inl (low.trans u.property.le)
    by_cases high : M.mark ≤ x
    · exact cover ⟨x,lt_of_le_not_ge high low⟩
    · have equal := only x low high
      rcases cover ⟨y,yAbove⟩ with bound | bound
      · exact Or.inl ((le_of_eq equal).trans (zBelow.trans bound))
      · exact Or.inr ((le_of_eq equal).trans (zBelow.trans bound))
  let uCut : {x : M.Point // x ≠ M.mark} := ⟨u.val,(ne_of_lt u.property).symm⟩
  let vCut : {x : M.Point // x ≠ M.mark} := ⟨v.val,(ne_of_lt v.property).symm⟩
  obtain ⟨changed,_,_,before,after⟩ := actual_endpoints M actual
  have source := complete_endpoint_two before (cover_two_principal u.val v.val all)
  have target := complete_endpoint_two after (cover_two_principal uCut vCut (fun x => all x.val))
  exact changed (source.trans target.symm)

theorem actual_single_outsider_upper_maxima_at_least_three
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    3 ≤ Nat.card {x : {y : M.Point // M.mark < y} // IsMax x} := by
  classical
  let U := {x : M.Point // M.mark < x}
  let H := {x : U // IsMax x}
  obtain ⟨z,unique⟩ := Nat.card_eq_one_iff_exists.mp one
  have only : ∀ x : M.Point, ¬ x ≤ M.mark → ¬ M.mark ≤ x → x = z.val :=
    fun x low high => congrArg Subtype.val (unique ⟨x,low,high⟩)
  obtain ⟨y,above,_⟩ := singleton_outsider_has_upper_successor M actual z.val z.property only
  have aboveCap (x : U) : ∃ p : H, x ≤ p.val := by
    obtain ⟨p,le,best⟩ := (Set.toFinite (univ : Set U)).exists_le_maximal (mem_univ x)
    exact ⟨⟨p,fun q h => best.le_of_ge (mem_univ q) h⟩,le⟩
  obtain ⟨p,_⟩ := aboveCap ⟨y,above⟩
  have positive : 0 < Nat.card H := Nat.card_pos_iff.mpr ⟨⟨p⟩,inferInstance⟩
  apply Nat.le_of_not_gt
  intro tooFew
  change Nat.card H < 3 at tooFew
  have few : Nat.card H = 1 ∨ Nat.card H = 2 := by omega
  rcases few with single | pair
  · obtain ⟨u,only⟩ := Nat.card_eq_one_iff_exists.mp single
    apply actual_single_outsider_no_two_upper_caps M actual one u.val u.val
    intro x
    obtain ⟨cap,bound⟩ := aboveCap x
    exact Or.inl ((only cap) ▸ bound)
  · obtain ⟨u,v,_,only⟩ := Nat.card_eq_two_iff.mp pair
    apply actual_single_outsider_no_two_upper_caps M actual one u.val v.val
    intro x
    obtain ⟨cap,bound⟩ := aboveCap x
    have inPair : cap ∈ ({u,v} : Set H) := only.symm ▸ mem_univ cap
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using inPair : cap = u ∨ cap = v) with h | h
    · exact Or.inl (h ▸ bound)
    · exact Or.inr (h ▸ bound)

theorem actual_single_outsider_upper_link_at_least_three
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1) :
    3 ≤ Nat.card {x : M.Point // M.mark < x} := by
  have maxima := actual_single_outsider_upper_maxima_at_least_three M actual one
  exact maxima.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

theorem actual_single_outsider_upper_link_three_all_maximal
    (M : MarkedOrder.{0}) [Finite M.Point] {a i b j : Nat}
    (actual : HasAtlasProfile M a i b j)
    (one : Nat.card {x : M.Point // ¬ x ≤ M.mark ∧ ¬ M.mark ≤ x} = 1)
    (three : Nat.card {x : M.Point // M.mark < x} = 3) :
    ∀ x : {y : M.Point // M.mark < y}, IsMax x := by
  let U := {y : M.Point // M.mark < y}
  let H := {x : U // IsMax x}
  have maxima : 3 ≤ Nat.card H := actual_single_outsider_upper_maxima_at_least_three M actual one
  have natural : Nat.card U ≤ Nat.card H := three.trans_le maxima
  have complete : Function.Bijective (Subtype.val : H → U) :=
    Subtype.val_injective.bijective_of_nat_card_le natural
  intro x
  obtain ⟨value,rfl⟩ := complete.surjective x
  exact value.property
#print axioms singleton_outsider_has_upper_successor
#print axioms actual_single_outsider_upper_maxima_at_least_three
#print axioms actual_single_outsider_upper_link_at_least_three
#print axioms actual_single_outsider_upper_link_three_all_maximal

end FiniteTopology.MarkedOrder.ThirteenOneSide