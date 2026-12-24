module

public import FiniteTopologyLSSharedMinimalFoldCut
import all FiniteTopologyLSDiscreteMaxima
import Batteries.Tactic.OpenPrivate

@[expose] public section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

/-! The shared-minimum fold lifts a cover with at most one split per
chart and preserves a chart containing the shared upper neighbor. -/

namespace FiniteTopology.SharedMinimalFold

open Set Topology SimpleGraph
open private DiscreteMaxima.principal_lower_categorical from FiniteTopologyLSDiscreteMaxima

variable {P : Type*} [PartialOrder P] [Finite P] {x y z : P}

/-- For a height-one retained order, two additions above the same minimal
weak mark require at most twice the ordinary target cover size minus one
charts to cover the retained order. -/
theorem hasCategoricalOpenCover_two_mul_sub_one_of_shared_minimum
    (minimum : IsMin x) (xy : x < y) (xz : x < z) (different : y ≠ z)
    (first : BeatDominatedBy y x) (second : BeatDominatedBy z x) (weak : IsWeakPoint x)
    (height : HeightLEOne (Retained y z))
    (base : Retained y z) (connected : ∀ u, (comparabilitySetoid (Retained y z)).r u base)
    {b : Nat} (after : HasCategoricalOpenCover (WithLowerSet (Survivor x)) b) :
    HasCategoricalOpenCover (WithLowerSet (Retained y z)) (2*b-1) := by
  classical
  let C := Retained y z
  let Q := Survivor x
  let g := foldPoint xy.ne xz.ne
  obtain ⟨covered,h,⟨yh,zh⟩,_⟩ :=
    upperLink_of_two_attached_points_over_heightOne minimum different xy xz first second height weak
  have ht := heightLEOne_after_delete_shared_minimal_dominator minimum xy xz first second height
  let shared : Q := ⟨h,(xy.trans yh).ne.symm⟩
  let sharedCore : C := ⟨h,yh.ne.symm,zh.ne.symm⟩
  let markCore : C := ⟨x,xy.ne,xz.ne⟩
  have sharedMax : IsMax shared := by
    intro u le
    rcases lt_or_eq_of_le le with high | eq
    · exact (ht (show (⟨y,xy.ne.symm⟩ : Q) < shared from yh) high).elim
    · exact eq.symm.le
  obtain ⟨tips,maximal,allMax,categorical⟩ := after.exists_maximal_hulls
  obtain ⟨good,sharedTip⟩ := allMax shared sharedMax
  have old (i : Fin b) (v : Q) (member : v ∈ tips i) : v.val ≠ y ∧ v.val ≠ z := by
    have max := maximal i v member
    exact ⟨fun eq => max.not_lt (show v.val < shared.val from eq.symm ▸ yh),
      fun eq => max.not_lt (show v.val < shared.val from eq.symm ▸ zh)⟩
  have forests (i : Fin b) : (hasse (lowerHull (tips i))).IsAcyclic :=
    hasse_acyclic_of_heightOne_categoricalOpen ht (categorical i)
  have alternative (i : Fin b) : ∃ remaining : Set Q, ∃ removed : Q,
      (hasse (lowerHull (g '' remaining))).IsAcyclic ∧
      ∀ v ∈ tips i, v ∈ remaining ∨ (i ≠ good ∧ v = removed) := by
    by_cases same : i = good
    · subst i
      exact ⟨tips good,shared,
        foldedHull_isAcyclic_of_foldPreservesForest minimum xy xz different first second
          height covered (old good) (forests good)
          (foldPreservesForest_of_common_upper_in_tips ht sharedTip yh zh),
        fun v member => Or.inl member⟩
    · rcases foldedHull_acyclic_or_remove_maximal minimum xy xz different first second
        height covered (old i) (forests i) with forest | ⟨removed,_,forest⟩
      · exact ⟨tips i,shared,forest,fun _ member => Or.inl member⟩
      · refine ⟨tips i \ {removed},removed,forest,fun v member => ?_⟩
        by_cases selected : v = removed
        · exact Or.inr ⟨same,selected⟩
        · exact Or.inl ⟨member,fun eq => selected (Set.mem_singleton_iff.mp eq)⟩
  choose remaining removed asForest transfers using alternative
  let Index := Fin b ⊕ {i : Fin b // i ≠ good}
  have indexCount : Fintype.card Index = 2*b-1 := by
    have count := Fintype.card_subtype_compl (fun i : Fin b => i = good)
    rw [Fintype.card_subtype_eq good,Fintype.card_fin] at count
    dsimp only [Index]
    rw [Fintype.card_sum, Fintype.card_fin,count]
    have positive : 0 < b := Nat.zero_lt_of_lt good.isLt
    omega
  let labels : Index ≃ Fin (2*b-1) := Fintype.equivFinOfCardEq indexCount
  let chart : Index → Set (WithLowerSet C) := Sum.elim
    (fun i => {p | p.ofLowerSet ∈ lowerHull (g '' remaining i)})
    (fun i => Iic (WithLowerSet.toLowerSet (g (removed i.val))))
  have chartGood (i : Index) : IsCategoricalOpen (chart i) := by
    rcases i with i | i
    · exact isCategoricalOpen_of_acyclic_hasse base connected _ (lowerHull_isLowerSet _)
        height.subtype (asForest i)
    · exact DiscreteMaxima.principal_lower_categorical _
  refine ⟨fun k => chart (labels.symm k),fun k => chartGood (labels.symm k),?_⟩
  intro q
  obtain ⟨v,qv,maximalV⟩ := (Set.toFinite (Ici q.ofLowerSet)).exists_maximal ⟨q.ofLowerSet,le_rfl⟩
  have vMax : IsMax v := fun u le => maximalV (qv.trans le) le
  have vAway : v.val ≠ x := by
    intro eq
    have eq' : v = markCore := Subtype.ext eq
    exact vMax.not_lt (show v < sharedCore from eq'.symm ▸ (show markCore < sharedCore from xy.trans yh))
  let oldTarget : Q := ⟨v.val,vAway⟩
  have alignment := old_vertex_maximal_of_shared_minimal_dominator minimum xy xz first second
    vAway v.property.1 v.property.2
  have vMaxTarget : IsMax oldTarget := alignment.2.mpr (alignment.1.mp vMax)
  obtain ⟨i,member⟩ := allMax oldTarget vMaxTarget
  have same : g oldTarget = v := foldPoint_of_old xy.ne xz.ne oldTarget v.property
  rcases transfers i oldTarget member with survives | ⟨outside,removedEq⟩
  · refine ⟨labels (Sum.inl i),?_⟩
    change q ∈ chart (labels.symm (labels (Sum.inl i)))
    rw [Equiv.symm_apply_apply]
    exact ⟨v,⟨oldTarget,survives,same⟩,qv⟩
  · refine ⟨labels (Sum.inr ⟨i,outside⟩),?_⟩
    change q ∈ chart (labels.symm (labels (Sum.inr ⟨i,outside⟩)))
    rw [Equiv.symm_apply_apply]
    have hit : g (removed i) = v := removedEq ▸ same
    exact (show q.ofLowerSet ≤ g (removed i) from hit.symm ▸ qv)

theorem ordinary_le_two_mul_target_sub_one_of_shared_minimum
    (minimum : IsMin x) (xy : x < y) (xz : x < z) (different : y ≠ z)
    (first : BeatDominatedBy y x) (second : BeatDominatedBy z x) (weak : IsWeakPoint x)
    (height : HeightLEOne (Retained y z))
    (base : Retained y z) (connected : ∀ u, (comparabilitySetoid (Retained y z)).r u base)
    {a b : Nat} (before : HasOrdinaryCategory (WithLowerSet (Retained y z)) a)
    (after : HasCategoricalOpenCover (WithLowerSet (Survivor x)) b) :
    a ≤ 2*b-1 := by
  by_contra! small
  exact before.2 _ small (hasCategoricalOpenCover_two_mul_sub_one_of_shared_minimum minimum
    xy xz different first second weak height base connected after)

#print axioms hasCategoricalOpenCover_two_mul_sub_one_of_shared_minimum
#print axioms ordinary_le_two_mul_target_sub_one_of_shared_minimum

end FiniteTopology.SharedMinimalFold
