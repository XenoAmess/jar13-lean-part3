module

public import FiniteTopologyModernDeepSix13NoBeatShape427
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

/-- Any lower cone with a greatest point must have the mark as that point. -/
def ProperSupports (x : P) : Prop :=
  ∀ a m : P, m ≠ x → m < a → ∃ v, v < a ∧ ¬ v ≤ m

omit [Fintype P] in
private theorem private_base (L : TwoMiddleUpperLink x) (proper : ProperSupports x)
    {a : P} (left : L.left < a) (noR : ¬ L.right ≤ a) :
    ∃ v, IsMin v ∧ v ≤ a ∧ ¬ v ≤ L.left := by
  obtain ⟨v,va,missing⟩ := proper a L.left L.x_lt_left.ne.symm left
  refine ⟨v,?_,va.le,missing⟩
  by_contra notMin
  rcases L.middle_cases v ⟨notMin,fun h => h.not_lt va⟩ with e | e
  · exact missing e.le
  · exact noR (e ▸ va.le)

/-- A shared chart forces two private minima. Any surviving non-beat
middle supplies a further minimum, different from those two and the mark. -/
theorem four_minima_of_rigid_shared_center (L : TwoMiddleUpperLink x)
    (proper : ProperSupports x) (stable : ∃ v : P, IsMiddle v ∧ ¬ DownBeat v)
    {a b : P} (aMax : IsMax a) (bMax : IsMax b)
    (left : L.left < a) (noR : ¬ L.right ≤ a)
    (right : L.right < b) (noL : ¬ L.left ≤ b)
    {C : Set (WithLowerSet {p : P // p ≠ x})} (cat : IsCategoricalOpen C)
    (aIn : WithLowerSet.toLowerSet (⟨a,maximal_survives_link_mark L aMax⟩ : {p : P // p ≠ x}) ∈ C)
    (bIn : WithLowerSet.toLowerSet (⟨b,maximal_survives_link_mark L bMax⟩ : {p : P // p ≠ x}) ∈ C)
    (centerIn : WithLowerSet.toLowerSet (⟨L.common,maximal_survives_link_mark L (shared_upper_is_maximal L)⟩ : {p : P // p ≠ x}) ∈ C) :
    4 ≤ (minima P).card := by
  classical
  let K := TwoMiddleUpperLink.swapSides L
  obtain ⟨u,uMin,ua,noUL⟩ := private_base L proper left noR
  obtain ⟨v,vMin,vb,noVR⟩ := private_base K proper right noL
  change ¬ v ≤ L.right at noVR
  have noUB : ¬ u ≤ b := fun h =>
    noUL (cross_overlap_below_left L aMax bMax left noR right cat aIn bIn centerIn u ua h)
  have noVA : ¬ v ≤ a := fun h =>
    noVR (cross_overlap_below_left K bMax aMax right noL left cat bIn aIn centerIn v vb h)
  obtain ⟨m,hm,live⟩ := stable
  have xm : x < m := (L.middle_cases m hm).elim
    (fun e => e.symm ▸ L.x_lt_left) (fun e => e.symm ▸ L.x_lt_right)
  have outside : ∃ z, z < m ∧ ¬ z ≤ x := by
    by_contra! h
    exact live ⟨x,xm,h⟩
  obtain ⟨w,wm,wx⟩ := outside
  have wMin : IsMin w := by
    by_contra no
    have choices := L.middle_cases w ⟨no,fun h => h.not_lt wm⟩
    rcases choices with e | e <;> rcases L.middle_cases m hm with f | f <;>
      rw [e,f] at wm
    · exact lt_irrefl _ wm
    · exact L.off_left wm.le
    · exact L.off_right wm.le
    · exact lt_irrefl _ wm
  have xMin : IsMin x := by
    by_contra no
    rcases L.middle_cases x ⟨no,fun h => h.not_lt xm⟩ with e | e
    · exact L.x_lt_left.ne e
    · exact L.x_lt_right.ne e
  have xu : x ≠ u := fun h => noUL (h ▸ L.x_lt_left.le)
  have xv : x ≠ v := fun h => noVR (h ▸ L.x_lt_right.le)
  have xw : x ≠ w := fun h => wx h.ge
  have uv : u ≠ v := fun h => noUB (h.symm ▸ vb)
  have uw : u ≠ w := by
    rintro rfl
    rcases L.middle_cases m hm with e | e
    · exact noUL (e ▸ wm.le)
    · exact noUB (wm.le.trans (e.symm ▸ right.le))
  have vw : v ≠ w := by
    rintro rfl
    rcases L.middle_cases m hm with e | e
    · exact noVA (wm.le.trans (e.symm ▸ left.le))
    · exact noVR (e ▸ wm.le)
  have sub : ({x,u,v,w} : Finset P) ⊆ minima P := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact mem_minima.mpr xMin
    · exact mem_minima.mpr uMin
    · exact mem_minima.mpr vMin
    · exact mem_minima.mpr wMin
  simpa [xu,xv,xw,uv,uw,vw] using Finset.card_le_card sub

#print axioms four_minima_of_rigid_shared_center

/-- With no target chart meeting both private branches and their common
maximum, one mixed chart at the common maximum and two charts per other
color cover the source. A chart meeting all three allows two principal
source charts to be removed. -/
theorem source_bound_of_locally_rigid_link (L : TwoMiddleUpperLink x)
    (proper : ProperSupports x) (stable : ∃ v : P, IsMiddle v ∧ ¬ DownBeat v)
    {a b : Nat} (ordinary : HasOrdinaryCategory (WithLowerSet P) a)
    (after : HasCategoricalOpenCover (WithLowerSet {q : P // q ≠ x}) b) :
    a ≤ 2*b - 1 ∨ (a ≤ (maxima P).card - 2 ∧ 4 ≤ (minima P).card) := by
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
    exact four_minima_of_rigid_shared_center L proper stable pMax qMax lp noRP rq noLQ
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

#print axioms source_bound_of_locally_rigid_link

end FiniteTopology.R139TwoMiddle
