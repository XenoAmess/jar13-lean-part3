module

public import FiniteTopologyModernThirteenDeepSevenSameLargerCoreScreen
public import FiniteTopologyDeepEightPeakPair
import all FiniteTopologyDeepEightPeakPair
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open DeepSevenMaximalAttachments DeepEightScreen Topology ObstructionStructure
open private chart_topology_categorical from FiniteTopologyDeepEightPeakPair

set_option maxHeartbeats 0
set_option linter.style.haveILetI false

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

def choiceRows {n k m : Nat} (base : Rows) (lower : Fin k → Nat) (keep : Fin m ↪ Fin k) : Rows :=
  maximalAttachmentRows n m base (lower ∘ keep)

def choiceLabel {n k m : Nat} (keep : Fin m ↪ Fin k) (i : Fin (n+m)) : Fin (n+k) :=
  finSumFinEquiv (Sum.map id keep (finSumFinEquiv.symm i))

theorem choiceLabel_injective {n k m : Nat} (keep : Fin m ↪ Fin k) :
    Function.Injective (choiceLabel (n := n) keep) := by
  intro a b equal
  have matchSum := finSumFinEquiv.injective equal
  apply finSumFinEquiv.symm.injective
  generalize finSumFinEquiv.symm a = x at matchSum ⊢
  generalize finSumFinEquiv.symm b = y at matchSum ⊢
  cases x <;> cases y <;> simp only [Sum.map_inl,Sum.map_inr,id_eq,Sum.inl.injEq,Sum.inr.injEq,
    Sum.inl_ne_inr,Sum.inr_ne_inl,EmbeddingLike.apply_eq_iff_eq] at matchSum
  · exact congrArg Sum.inl matchSum
  · exact congrArg Sum.inr matchSum

theorem choice_strict_eq {n k m : Nat} (base : Rows) (lower : Fin k → Nat)
    (keep : Fin m ↪ Fin k) (x y : Fin (n+m)) :
    strict (choiceRows (n := n) base lower keep) x y =
      strict (maximalAttachmentRows n k base lower) (choiceLabel keep x) (choiceLabel keep y) := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective y
  simp only [choiceRows,choiceLabel,Equiv.symm_apply_apply,strict_maximalAttachmentRows]
  cases a <;> cases b <;> rfl

theorem choiceOrder {n k m : Nat} {base : Rows} {lower : Fin k → Nat}
    (full : StrictOrder (n+k) (maximalAttachmentRows n k base lower)) (keep : Fin m ↪ Fin k) :
    StrictOrder (n+m) (choiceRows (n := n) base lower keep) where
  irrefl x := (choice_strict_eq base lower keep x x).trans (full.irrefl (choiceLabel keep x))
  trans x y z xy yz := (choice_strict_eq base lower keep x z).trans
    (full.trans _ _ _ ((choice_strict_eq base lower keep x y).symm ▸ xy)
      ((choice_strict_eq base lower keep y z).symm ▸ yz))

theorem choiceLabel_mem_range_of_le_tip {n k m : Nat} {base : Rows} {lower : Fin k → Nat}
    (ord : StrictOrder (n+k) (maximalAttachmentRows n k base lower))
    (keep : Fin m ↪ Fin k) (tip : Fin m) (x : CategoryOrder ord)
    (below : x ≤ (show CategoryOrder ord from finSumFinEquiv (Sum.inr (keep tip)))) :
    ∃ p : Fin (n+m), choiceLabel keep p = x := by
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective (show Fin (n+k) from x)
  cases a with
  | inl a => exact ⟨finSumFinEquiv (Sum.inl a),by simp [choiceLabel]⟩
  | inr a =>
    change finSumFinEquiv (Sum.inr a) = finSumFinEquiv (Sum.inr (keep tip)) ∨
      strict (maximalAttachmentRows n k base lower) (finSumFinEquiv (Sum.inr a))
        (finSumFinEquiv (Sum.inr (keep tip))) = true at below
    rw [strict_maximalAttachmentRows] at below
    have same : a = keep tip :=
      Sum.inr.inj (finSumFinEquiv.injective (below.resolve_right Bool.false_ne_true))
    subst a
    exact ⟨finSumFinEquiv (Sum.inr tip),by simp [choiceLabel]⟩

noncomputable def choicePairChartIso {n k m : Nat} {base : Rows} {lower : Fin k → Nat}
    (ord : StrictOrder (n+k) (maximalAttachmentRows n k base lower)) (keep : Fin m ↪ Fin k)
    (a b : Fin m) :
    {x : CategoryOrder (choiceOrder ord keep) //
      x ≤ (show CategoryOrder (choiceOrder ord keep) from finSumFinEquiv (Sum.inr a)) ∨
      x ≤ (show CategoryOrder (choiceOrder ord keep) from finSumFinEquiv (Sum.inr b))} ≃o
    {x : CategoryOrder ord //
      x ≤ (show CategoryOrder ord from finSumFinEquiv (Sum.inr (keep a))) ∨
      x ≤ (show CategoryOrder ord from finSumFinEquiv (Sum.inr (keep b)))} := by
  classical
  let P := CategoryOrder (choiceOrder ord keep)
  let Q := CategoryOrder ord
  let pick (x : P) : Q := choiceLabel keep x
  have injective : Function.Injective pick := choiceLabel_injective keep
  have compare (x y : P) : pick x ≤ pick y ↔ x ≤ y := by
    change pick x = pick y ∨ strict (maximalAttachmentRows n k base lower) (show Fin (n+k) from pick x).val
      (show Fin (n+k) from pick y).val = true ↔
      x = y ∨ strict (choiceRows (n := n) base lower keep) (show Fin (n+m) from x).val (show Fin (n+m) from y).val = true
    exact or_congr injective.eq_iff (by rw [choice_strict_eq])
  let sourceTip (i : Fin m) : P := finSumFinEquiv (Sum.inr i)
  let targetTip (i : Fin m) : Q := finSumFinEquiv (Sum.inr (keep i))
  have mapped (i : Fin m) : pick (sourceTip i) = targetTip i := by
    simp only [pick,sourceTip,targetTip,choiceLabel,Equiv.symm_apply_apply,Sum.map_inr]
    rfl
  let A := {x : P // x ≤ sourceTip a ∨ x ≤ sourceTip b}
  let B := {x : Q // x ≤ targetTip a ∨ x ≤ targetTip b}
  have membership (x : P) :
      (pick x ≤ targetTip a ∨ pick x ≤ targetTip b) ↔
      (x ≤ sourceTip a ∨ x ≤ sourceTip b) := by
    rw [← mapped a,← mapped b]
    exact or_congr (compare x (sourceTip a)) (compare x (sourceTip b))
  let map (x : A) : B := ⟨pick x.val,(membership x.val).mpr x.property⟩
  have onto : Function.Surjective map := by
    intro x
    have inRange : ∃ y : Fin (n+m), choiceLabel keep y = x.val :=
      x.property.elim (choiceLabel_mem_range_of_le_tip ord keep a x.val)
        (choiceLabel_mem_range_of_le_tip ord keep b x.val)
    obtain ⟨y,hy⟩ := inRange
    have yes : (pick y ≤ targetTip a ∨ pick y ≤ targetTip b) := by
      change pick (show P from y) = x.val at hy
      rw [hy]
      exact x.property
    exact ⟨⟨y,(membership y).mp yes⟩,Subtype.ext hy⟩
  exact ⟨Equiv.ofBijective map ⟨fun x y eq => Subtype.ext (injective (congrArg Subtype.val eq)),onto⟩,
    fun {x y} => compare x.val y.val⟩

theorem no_contractible_choice_pair {n k m : Nat} {base : Rows} {lower : Fin k → Nat}
    (ord : StrictOrder (n+k) (maximalAttachmentRows n k base lower)) (keep : Fin m ↪ Fin k)
    (a b : Fin m) (apart : a ≠ b)
    (maximaCount : (maxima (CategoryOrder ord)).card = 7)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 7) :
    ¬ ContractibleSpace (WithLowerSet {x : CategoryOrder (choiceOrder ord keep) //
      x ≤ (show CategoryOrder (choiceOrder ord keep) from finSumFinEquiv (Sum.inr a)) ∨
      x ≤ (show CategoryOrder (choiceOrder ord keep) from finSumFinEquiv (Sum.inr b))}) := by
  intro canFold
  let point (i : Fin m) : CategoryOrder ord := finSumFinEquiv (Sum.inr (keep i))
  have top (i : Fin m) : IsMax (point i) := by
    intro y above
    obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective (show Fin (n+k) from y)
    change point i = finSumFinEquiv u ∨
      strict (maximalAttachmentRows n k base lower) (finSumFinEquiv (Sum.inr (keep i)))
        (finSumFinEquiv u) = true at above
    rw [strict_maximalAttachmentRows] at above
    cases u <;> exact (above.resolve_right Bool.false_ne_true).symm.le
  have different : point a ≠ point b := fun eq =>
    apart (keep.injective (Sum.inr.inj (finSumFinEquiv.injective eq)))
  have categorical := chart_topology_categorical canFold (choicePairChartIso ord keep a b).symm
  have six := merged_categorical_downsets_cover (top a) (top b) different categorical
  rw [maximaCount] at six
  exact ordinary.2 (7-1) (by decide) six

def checkedPairUnion (n : Nat) (rows : Rows) (a b : Fin n) : Bool :=
  let chart := pairChartLabels rows (List.range n) a.val b.val
  greedyBeatContraction rows chart.length chart

theorem pair_union_contractible_of_check {n : Nat} {rows : Rows}
    (ord : StrictOrder n rows) (a b : Fin n) (checked : checkedPairUnion n rows a b = true) :
    ContractibleSpace (WithLowerSet {x : CategoryOrder ord // x ≤ (show CategoryOrder ord from a) ∨
      x ≤ (show CategoryOrder ord from b)}) := by
  let chart := pairChartLabels rows (List.range n) a.val b.val
  let restricted := activeOrder ord chart
  letI : PartialOrder (ActiveVertices n chart) := restricted
  have selected : chart.Sublist (List.range n) := List.filter_sublist
  have bounded (i) (inside : i ∈ chart) : i < n := List.mem_range.mp (selected.subset inside)
  have canFold := (greedyBeatContraction_iff ord (List.nodup_range.sublist selected) bounded
    (Nat.le_succ _)).mp checked
  have lower : @ContractibleSpace (WithLowerSet (ActiveVertices n chart))
      (@WithLowerSet.instTopologicalSpace (ActiveVertices n chart) restricted.toPreorder) :=
    (@contractible_upperSet_iff_lowerSet (ActiveVertices n chart) restricted _).mp canFold
  have membership (u : Fin n) : u.val ∈ chart ↔
      (show CategoryOrder ord from u) ≤ (show CategoryOrder ord from a) ∨
      (show CategoryOrder ord from u) ≤ (show CategoryOrder ord from b) := by
    simp only [chart,pairChartLabels,List.mem_filter,List.mem_range,u.isLt,true_and,
      Bool.or_eq_true,beq_iff_eq]
    exact or_congr (or_congr Fin.ext_iff.symm Iff.rfl) (or_congr Fin.ext_iff.symm Iff.rfl)
  let S := {x : CategoryOrder ord // x ≤ (show CategoryOrder ord from a) ∨
       x ≤ (show CategoryOrder ord from b)}
  let own : PartialOrder S := inferInstance
  let e : @OrderIso S (ActiveVertices n chart) own.toLE restricted.toLE :=
    ⟨⟨fun u => ⟨u.val,(membership u.val).mpr u.property⟩,
       fun u => ⟨u.val,(membership u.val).mp u.property⟩,
       fun _ => Subtype.ext rfl,fun _ => Subtype.ext rfl⟩,Iff.rfl⟩
  exact (@Homeomorph.contractibleSpace_iff (WithLowerSet S) (WithLowerSet (ActiveVertices n chart))
    (@WithLowerSet.instTopologicalSpace S own.toPreorder)
    (@WithLowerSet.instTopologicalSpace (ActiveVertices n chart) restricted.toPreorder)
    (@lowerSetHomeomorph S (ActiveVertices n chart) own.toPreorder restricted.toPreorder e)).mpr lower
def pairedAttachmentMasksCheck {n k : Nat} (base : Rows) (lower : Fin k → Nat)
    (select : Fin 2 ↪ Fin k) : Bool :=
  checkedPairUnion (n + 2) (choiceRows (n := n) base lower select)
    (finSumFinEquiv (Sum.inr (0 : Fin 2))) (finSumFinEquiv (Sum.inr (1 : Fin 2)))

theorem paired_attachment_masks_check_false {n k : Nat} {base : Rows} {lower : Fin k → Nat}
    (ord : StrictOrder (n+k) (maximalAttachmentRows n k base lower)) (select : Fin 2 ↪ Fin k)
    (maximaCount : (maxima (CategoryOrder ord)).card = 7)
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 7) :
    pairedAttachmentMasksCheck (n := n) base lower select = false := by
  apply Bool.eq_false_iff.mpr
  intro detected
  exact no_contractible_choice_pair ord select 0 1 (by decide) maximaCount ordinary
    (pair_union_contractible_of_check (choiceOrder ord select) _ _ detected)

#print axioms choice_strict_eq
#print axioms choicePairChartIso
#print axioms no_contractible_choice_pair
#print axioms pair_union_contractible_of_check
#print axioms paired_attachment_masks_check_false

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame
