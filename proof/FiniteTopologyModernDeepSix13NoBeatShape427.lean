module

public import FiniteTopologyModernDeepSix13NoBeatPeakOpenLift
public import FiniteTopologyModernDeepSix13NoBeatThreeMinima
public import FiniteTopologyModernDeepSix13NoBeatSourceLevels
import all FiniteTopologyR139MinimalTwoMiddleCategoryFloorShared
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Preorder.Finite

@[expose] public section

namespace FiniteTopology.R139TwoMiddle

open Topology ObstructionStructure Set

variable {P : Type*} [PartialOrder P] [Fintype P] {x : P}

/-- With no target chart meeting both private branches and their common
maximum, one mixed chart at the common maximum and two charts per other
color cover the source. A chart meeting all three allows two principal
source charts to be removed. -/
theorem source_ordinary_bound_of_two_middle_upper_link (L : TwoMiddleUpperLink x)
    (clean : NoBeat P)
    {a b : Nat} (ordinary : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasCategoricalOpenCover (WithLowerSet {q : P // q ≠ x}) b) :
    a ≤ 2*b - 1 ∨ (a ≤ (maxima P).card - 2 ∧ (minima P).card ≠ 3) := by
  classical
  obtain ⟨chart,cat,covers⟩ := after
  let Q := {q : P // q ≠ x}
  let center : Q := ⟨L.common,maximal_survives_link_mark L (shared_upper_is_maximal L)⟩
  by_cases shared : ∃ i : Fin b, WithLowerSet.toLowerSet center ∈ chart i ∧
      ∃ p q : P,
        (p ∈ survivorChartTips L (chart i) ∧ L.left < p ∧ ¬ L.right ≤ p) ∧
        (q ∈ survivorChartTips L (chart i) ∧ L.right < q ∧ ¬ L.left ≤ q)
  · obtain ⟨i,centerIn,p,q,⟨⟨pMax,pIn⟩,lp,noRP⟩,⟨⟨qMax,qIn⟩,rq,noLQ⟩⟩ := shared
    have pq : p ≠ q := fun equal => noRP (equal.symm ▸ rq.le)
    have pc : p ≠ L.common := fun equal => noRP (equal.symm ▸ L.right_lt_common.le)
    have qc : q ≠ L.common := fun equal => noLQ (equal.symm ▸ L.left_lt_common.le)
    have chartP := source_triple_of_shared_center_chart L pMax qMax lp noRP rq noLQ (cat i) pIn qIn centerIn
    refine Or.inr ⟨Nat.le_of_not_gt (fun small => ordinary.2 _ small
      (cover_two_fewer_of_categorical_triple pMax qMax (shared_upper_is_maximal L) pq pc qc chartP)),?_⟩
    intro three
    exact no_shared_center_chart_of_three_minima L clean three pMax qMax lp noRP rq noLQ
      (cat i) pIn qIn centerIn
  · obtain ⟨i, centerIn⟩ := covers (WithLowerSet.toLowerSet center)
    let K := TwoMiddleUpperLink.swapSides L
    let Other := {z : Fin b // z ≠ i}
    let Index := Option (Other × Bool)
    let side (z : Bool) := if z then L else K
    let tips (j : Fin b) (z : Bool) : Set P :=
      survivorChartTips (side z) (chart j) ∩ {p | p ≠ L.common ∧ ¬ (side z).right ≤ p}
    have onlyCommon {p : P} (pMax : IsMax p) (lp : L.left ≤ p) (rp : L.right ≤ p) : p = L.common := by
      have strictL := lt_of_le_of_ne lp (fun eq => pMax.not_lt (eq ▸ L.left_lt_common))
      have strictR := lt_of_le_of_ne rp (fun eq => pMax.not_lt (eq ▸ L.right_lt_common))
      exact L.common_unique p strictL strictR
    have noBranches : IsCategoricalOpen (peaksOpen (survivorChartTips L (chart i))) := by
      by_cases leftPresent : ∃ p : P, p ∈ survivorChartTips L (chart i) ∧ L.left < p ∧ ¬ L.right ≤ p
      · obtain ⟨p,hp⟩ := leftPresent
        apply source_open_of_one_side_and_center L (cat i) (Subset.rfl)
        intro q qIn rq
        by_contra! diff
        have qMax : IsMax q := by
          obtain ⟨maximal,_⟩ := qIn
          exact maximal
        have strict : L.right < q := lt_of_le_of_ne rq (fun eq => qMax.not_lt (eq ▸ L.right_lt_common))
        have missing : ¬ L.left ≤ q := fun h => diff (onlyCommon qMax h rq)
        exact shared ⟨i,centerIn,p,q,hp,qIn,strict,missing⟩
      · have sameTips : survivorChartTips K (chart i) = survivorChartTips L (chart i) := by rfl
        rw [← sameTips]
        apply source_open_of_one_side_and_center K (cat i) (Subset.rfl)
        intro q qIn lq
        by_contra! diff
        have qMax : IsMax q := by
          obtain ⟨maximal,_⟩ := qIn
          exact maximal
        have strict : L.left < q := lt_of_le_of_ne lq (fun eq => qMax.not_lt (eq ▸ L.left_lt_common))
        have missing : ¬ L.right ≤ q := fun h => diff (onlyCommon qMax lq h)
        exact leftPresent ⟨q,sameTips ▸ qIn,strict,missing⟩
    let charts (j : Index) : Set (WithLowerSet P) :=
      match j with
      | none => peaksOpen (survivorChartTips L (chart i))
      | some (c,z) => peaksOpen (tips c.val z)
    have chartCategorical (j : Index) : IsCategoricalOpen (charts j) := by
      cases j with
      | none => exact noBranches
      | some cz =>
        obtain ⟨c,z⟩ := cz
        apply source_open_of_one_side_and_center (side z) (cat c.val) (T := tips c.val z)
        · intro p qualified
          exact qualified.1
        · intro p qualified high
          exact (qualified.2.2 high).elim
    have chartCovers (z : WithLowerSet P) : ∃ j : Index, z ∈ charts j := by
      obtain ⟨p,zp,top⟩ := (Set.toFinite (Ici z.ofLowerSet)).exists_maximalFor id _ ⟨z.ofLowerSet,le_rfl⟩
      have pMax : IsMax p := fun _ h => top (zp.trans h) h
      by_cases pCenter : p = L.common
      · exact ⟨none,p,⟨pMax,pCenter.symm ▸ centerIn⟩,zp⟩
      · obtain ⟨j,pIn⟩ := covers (WithLowerSet.toLowerSet (⟨p,maximal_survives_link_mark L pMax⟩ : Q))
        by_cases ji : j = i
        · exact ⟨none,p,⟨pMax,ji ▸ pIn⟩,zp⟩
        · by_cases high : L.right ≤ p
          · have noL : ¬ L.left ≤ p := fun l => pCenter (onlyCommon pMax l high)
            exact ⟨some (⟨j,ji⟩,false),p,⟨⟨pMax,pIn⟩,pCenter,noL⟩,zp⟩
          · exact ⟨some (⟨j,ji⟩,true),p,⟨⟨pMax,pIn⟩,pCenter,high⟩,zp⟩
    have otherCard : Fintype.card Other = b-1 := by
      simp [Other, Fintype.card_subtype_compl]
    have indexCard : Fintype.card Index = (b-1)*2+1 := by
      simp [Index,otherCard]
    have nonempty : 0 < b := Nat.zero_lt_of_lt i.isLt
    have size : Fintype.card Index = 2*b-1 := by omega
    have assembled : HasCategoricalOpenCover (WithLowerSet P) (Fintype.card Index) := by
      let e := Fintype.equivFin Index
      refine ⟨charts ∘ e.symm, fun j => chartCategorical _, ?_⟩
      intro z
      obtain ⟨j,zIn⟩ := chartCovers z
      exact ⟨e j, by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using zIn⟩
    exact Or.inl (Nat.le_of_not_gt fun small => ordinary.2 _ (size.symm ▸ small) assembled)

#print axioms source_ordinary_bound_of_two_middle_upper_link

end FiniteTopology.R139TwoMiddle

namespace FiniteTopology.MarkedOrder.DeepSix13NoBeat

open Topology ObstructionStructure

/-- Seven maxima and two middle points, with source category six, force at
least four target categorical opens after a weak deletion. -/
private theorem floor_of_two_middle_shape {m k : Nat} (pattern : m = 3 ∨ k ≤ 7) :
    ShapeFloor m 2 k := by
  intro M _ _ b j _ clean actual mins mids peaks
  classical
  have profile := actual.2.choose_spec.2.holds
  rcases noBeat_weak_extremal_of_middle_le_two clean mids.le profile.1 with minimal | maximal
  · rcases profile.1 with below | above
    · letI := below
      obtain ⟨p⟩ : Nonempty (WithUpperSet {q : M.Point // q < M.mark}) := inferInstance
      exact (minimal.not_lt p.ofUpperSet.property).elim
    · obtain ⟨L⟩ := twoMiddleUpperLink_of_contractible clean mids.le above
      have floor := R139TwoMiddle.source_ordinary_bound_of_two_middle_upper_link L clean profile.2.1.1 profile.2.2.1.1
      rcases floor with finiteCover | triple
      · omega
      · rcases pattern with three | small
        · exact (triple.2 (mins.trans three)).elim
        · have bound := triple.1
          omega
  · have bound := ordinary_le_succ_of_maximal_deletion maximal profile.2.1.1 profile.2.2.1.1
    omega

theorem target_floor_shape427 : ShapeFloor 4 2 7 :=
  floor_of_two_middle_shape (.inr le_rfl)

theorem target_floor_shape328 : ShapeFloor 3 2 8 :=
  floor_of_two_middle_shape (.inl rfl)

#print axioms target_floor_shape427
#print axioms target_floor_shape328

end FiniteTopology.MarkedOrder.DeepSix13NoBeat
