module

public import FiniteTopologyLSMarkedThirteenElevenUpperMasks
public import FiniteTopologyLSMarkedStrictLinkAugmentationPackedRelabel
import all FiniteTopologyLSMarkedStrictLinkRoster
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenOneSide

open Topology StrictLinkRoster
open private fullActiveIso from FiniteTopologyLSMarkedStrictLinkRoster

def elevenUpperLinkTest (n : Nat) (r : Rows) : Bool :=
  !hasGreatest n r &&
    decide (3 ≤ ((List.finRange n).filter fun p => predecessorMask n r p == 0).length) &&
    greedyBeatContraction r n (List.range n)

structure ElevenUpperLinkConditions (P : Type) [PartialOrder P] [Finite P] : Prop where
  noDown : ∀ x : P, ¬ DownBeat x
  noGreatest : ∀ x : P, ¬ ∀ y : P, y ≤ x
  contracts : ContractibleSpace (WithUpperSet P)
  minCount : 3 ≤ Nat.card {x : P // IsMin x}

def CoversElevenUpperLinks (n : Nat) (roster : List Rows) : Prop :=
  ∀ (P : Type) [PartialOrder P] [Finite P], Nat.card P = n → ElevenUpperLinkConditions P →
    ∃ row ∈ roster, ∃ order : StrictOrder n row, Nonempty (CategoryOrder order ≃o P)

theorem predecessorMask_eq_zero_iff_isMin {n : Nat} {r : Rows} {p : Fin n}
    (order : StrictOrder n r) :
    predecessorMask n r p = 0 ↔ IsMin (show CategoryOrder order from p) := by
  unfold predecessorMask
  constructor
  · intro zero q qp
    rcases (le_iff_eq_or_lt.mp qp) with same | lt
    · exact le_of_eq same.symm
    have hit := congrArg (fun t : Nat => t.testBit (show Fin n from q)) zero
    rw [ThirteenDualPath.Arithmetic.bits_testBit _ (show Fin n from q).isLt,
      Nat.zero_testBit] at hit
    exact False.elim (Bool.false_ne_true (hit.symm.trans lt))
  · intro min
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases valid : i < n
    · rw [ThirteenDualPath.Arithmetic.bits_testBit _ valid]
      apply Bool.eq_false_iff.mpr
      intro lt
      let q : CategoryOrder order := (⟨i,valid⟩ : Fin n)
      have edge : q < (show CategoryOrder order from p) := lt
      exact (not_le_of_gt edge) (min edge.le)
    · have stored := ThirteenDualPath.Arithmetic.bits_bound (fun i => strict r i p) n
      have limit : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt valid)
      exact Nat.testBit_lt_two_pow (stored.trans_le limit)

theorem countMinimalRows {n : Nat} {r : Rows} (order : StrictOrder n r)
    (P : Type) [PartialOrder P] [Finite P] (labels : CategoryOrder order ≃o P) :
    ((List.finRange n).filter fun p => predecessorMask n r p == 0).length =
      Nat.card {x : P // IsMin x} := by
  classical
  let tests := (List.finRange n).filter fun p => predecessorMask n r p == 0
  let minima := tests.toFinset
  let compare := Equiv.subtypeEquiv (p := fun x : Fin n => x ∈ minima)
    (q := fun x : P => IsMin x) labels.toEquiv (fun x => by
      change x ∈ tests.toFinset ↔ IsMin (labels x)
      rw [List.mem_toFinset,List.mem_filter]
      simp only [List.mem_finRange,true_and,beq_iff_eq]
      exact (predecessorMask_eq_zero_iff_isMin order).trans labels.isMin_apply.symm)
  change tests.length = _
  rw [← (Nat.card_congr compare),Nat.card_eq_fintype_card,Fintype.card_coe]
  change tests.length = tests.toFinset.card
  exact (
    List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)).symm

theorem elevenUpperLinkTest_of_conditions {n : Nat} {r : Rows}
    (order : StrictOrder n r) (P : Type) [PartialOrder P] [Finite P]
    (labels : CategoryOrder order ≃o P) (condition : ElevenUpperLinkConditions P) :
    elevenUpperLinkTest n r = true := by
  have noTop : hasGreatest n r = false := by
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨j,_,dominating⟩ := List.any_eq_true.mp found
    apply condition.noGreatest (labels j)
    intro z
    let i : CategoryOrder order := labels.symm z
    have hit := List.all_eq_true.mp dominating (show Fin n from i) (List.mem_finRange _)
    have localLe : i ≤ (show CategoryOrder order from j) :=
      (Bool.or_eq_true_iff.mp hit).elim (fun same => Or.inl (beq_iff_eq.mp same)) Or.inr
    simpa [i] using labels.monotone localLe
  let active := activeOrder order (List.range n)
  let homeo := @upperSetHomeomorph (ActiveVertices n (List.range n)) (CategoryOrder order)
    active.toPreorder order.toPartialOrder.toPreorder (fullActiveIso order)
  have contracts : greedyBeatContraction r n (List.range n) = true :=
    (greedyBeatContraction_iff order (fuel := n) List.nodup_range
      (fun i valid => List.mem_range.mp valid) (by simp)).mpr
      ((@Homeomorph.contractibleSpace_iff _ _ (@Topology.upperSet _ active.toPreorder)
        (@Topology.upperSet _ order.toPartialOrder.toPreorder) homeo).mpr
        ((upperSetHomeomorph labels).contractibleSpace_iff.mpr condition.contracts))
  simpa [elevenUpperLinkTest,noTop,contracts,countMinimalRows order P labels] using condition.minCount

#print axioms predecessorMask_eq_zero_iff_isMin
#print axioms countMinimalRows
#print axioms elevenUpperLinkTest_of_conditions

end FiniteTopology.MarkedOrder.ThirteenOneSide
