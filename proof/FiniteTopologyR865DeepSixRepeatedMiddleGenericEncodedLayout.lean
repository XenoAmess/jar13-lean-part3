module

public import FiniteTopologyR865DeepSixRepeatedMiddleLayout
import all FiniteTopologyR490ArchivedCoverGate
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle

open Topology ObstructionStructure WeakDeletionLevelLayouts
open R490FloorChecks R490FloorChecks.CoverGate
open private R490FloorChecks.CoverGate.col_lt_of_bounded from FiniteTopologyR490ArchivedCoverGate

set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

def repeatedForkColumns (t support : Nat) : List Nat :=
  List.replicate 3 0 ++ List.replicate t support

def repeatedForkLabels (t k : Nat) (perm : Fin 3 ≃ Fin 3) :
    (Fin 3 ⊕ Fin t ⊕ Fin k) ≃ Fin (3+(t+k)) :=
  (Equiv.sumCongr perm (finSumFinEquiv : Fin t ⊕ Fin k ≃ Fin (t+k))).trans
    (finSumFinEquiv : Fin 3 ⊕ Fin (t+k) ≃ Fin (3+(t+k)))

theorem repeatedFork_label_low {t k : Nat} (perm : Fin 3 ≃ Fin 3) (i : Fin 3) :
    (repeatedForkLabels t k perm (.inl i)).val = (perm i).val := rfl

theorem repeatedFork_label_mid {t k : Nat} (perm : Fin 3 ≃ Fin 3) (i : Fin t) :
    (repeatedForkLabels t k perm (.inr (.inl i))).val = 3+i.val := rfl

theorem repeatedFork_label_peak {t k : Nat} (perm : Fin 3 ≃ Fin 3) (i : Fin k) :
    (repeatedForkLabels t k perm (.inr (.inr i))).val = 3+(t+i.val) := rfl

def layout_from_repeated_columns {t k support : Nat} {top : List Nat}
    (ord : StrictOrder (3+(t+k)) (rowsFromLower (3+(t+k)) (repeatedForkColumns t support ++ top)))
    (fitted : ∀ c ∈ repeatedForkColumns t support ++ top, c < 2^(3+t))
    (peakCount : (maxima (CategoryOrder ord)).card = k)
    (perm : Fin 3 ≃ Fin 3) (anyMid : Fin t)
    (bits : ∀ i : Fin (3+(t+k)), support.testBit i.val = true ↔
      i.val = (perm 0).val ∨ i.val = (perm 1).val) : Layout (CategoryOrder ord) t k := by
  let base := repeatedForkColumns t support
  let labels : (Fin 3 ⊕ Fin t ⊕ Fin k) ≃ CategoryOrder ord := repeatedForkLabels t k perm
  have baseLen : base.length = 3+t := by
    simp only [base, repeatedForkColumns, List.length_append, List.length_replicate]
  have peakMax (i : Fin k) : IsMax (labels (.inr (.inr i))) := by
    intro p le
    by_contra notLe
    have lt : labels (.inr (.inr i)) < p := lt_of_le_of_ne le (fun eq => notLe (le_of_eq eq.symm))
    let source : Fin (3+(t+k)) := repeatedForkLabels t k perm (.inr (.inr i))
    have index : 3+t ≤ source.val := by simp [source, repeatedFork_label_peak]
    have strictEdge : strict (rowsFromLower (3+(t+k)) (base ++ top)) source.val p.val = true := lt
    have edge := (strict_rowsFromLower (3+(t+k)) (base ++ top) source
      (show Fin (3+(t+k)) from p)).symm.trans strictEdge
    have colBound : ∀ c ∈ base ++ top, c < 2 ^ base.length := by
      simpa only [baseLen] using fitted
    have bound : ((base ++ top)[p.val]?.getD 0) < 2 ^ base.length := by
      cases h : (base ++ top)[p.val]? with
      | none => simp [h, Nat.two_pow_pos]
      | some col =>
          obtain ⟨valid, atIndex⟩ := List.getElem?_eq_some_iff.mp h
          simpa only [h, Option.getD_some] using colBound col (atIndex ▸ List.getElem_mem valid)
    rw [baseLen] at bound
    have no := Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) index))
    exact Bool.false_ne_true (no.symm.trans edge)
  let tips : Fin k ↪ CategoryOrder ord :=
    ⟨fun i => labels (.inr (.inr i)), fun _ _ h => Sum.inr.inj (Sum.inr.inj (labels.injective h))⟩
  let tipsSet := Finset.univ.map tips
  have tipsCard : tipsSet.card = k := by simp [tipsSet]
  have tipsSubset : tipsSet ⊆ maxima (CategoryOrder ord) := by
    intro x hit
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hit
    exact mem_maxima.mpr (peakMax i)
  have everyMax : tipsSet = maxima (CategoryOrder ord) :=
    Finset.eq_of_subset_of_card_le tipsSubset (by rw [tipsCard, peakCount])
  refine ⟨labels, anyMid, ?_, peakMax, ?_, ?_⟩
  · intro j p le
    rcases lt_or_eq_of_le le with lt | eq
    · let q : Fin (3+(t+k)) := repeatedForkLabels t k perm (.inl j)
      have bound : q.val < 3 := by simpa [q, repeatedFork_label_low] using (perm j).isLt
      have inBase : q.val < base.length := by rw [baseLen]; omega
      have column : (base ++ top)[q.val]?.getD 0 = 0 := by
        rw [List.getElem?_append_left inBase]
        change ((List.replicate 3 0 ++ List.replicate t support)[q.val]?.getD 0) = 0
        rw [List.getElem?_append_left (by simpa using bound)]
        have index : q.val < (List.replicate 3 0).length := by
          simpa only [List.length_replicate] using bound
        rw [List.getElem?_eq_getElem index]
        exact List.getElem_replicate index
      have strictEdge : strict (rowsFromLower (3+(t+k)) (base ++ top)) p.val q.val = true := lt
      have edge := (strict_rowsFromLower (3+(t+k)) (base ++ top)
        (show Fin (3+(t+k)) from p) q).symm.trans strictEdge
      simp [column] at edge
    · exact eq.ge
  · intro i maximal
    have hit : labels (.inr (.inl i)) ∈ tipsSet := by
      rw [everyMax]
      exact mem_maxima.mpr maximal
    obtain ⟨j, _, eq⟩ := Finset.mem_map.mp hit
    change labels (.inr (.inr j)) = labels (.inr (.inl i)) at eq
    have clash : (Sum.inr j : Fin t ⊕ Fin k) = Sum.inl i := Sum.inr.inj (labels.injective eq)
    exact Sum.inr_ne_inl clash
  · intro i p
    let q : Fin (3+(t+k)) := repeatedForkLabels t k perm (.inr (.inl i))
    have index : q.val = 3+i.val := repeatedFork_label_mid perm i
    have inside : q.val < base.length := by rw [index, baseLen]; exact Nat.add_lt_add_left i.isLt _
    have column : (base ++ top)[q.val]?.getD 0 = support := by
      rw [List.getElem?_append_left inside]
      change ((List.replicate 3 0 ++ List.replicate t support)[q.val]?.getD 0) = support
      rw [List.getElem?_append_right (by simpa only [List.length_replicate,index] using Nat.le_add_right 3 i.val)]
      simp [List.getElem?_replicate, index, i.isLt]
    change strict (rowsFromLower (3+(t+k)) (base ++ top)) p.val q.val = true ↔ _
    have rel := strict_rowsFromLower (3+(t+k)) (base ++ top) (show Fin (3+(t+k)) from p) q
    have equals : strict (rowsFromLower (3+(t+k)) (base ++ top)) p.val q.val =
        support.testBit p.val :=
      rel.trans (congrArg (fun col : Nat => col.testBit p.val) column)
    rw [equals,bits (show Fin (3+(t+k)) from p)]
    exact or_congr ⟨fun h => Fin.ext h, congrArg Fin.val⟩ ⟨fun h => Fin.ext h, congrArg Fin.val⟩

#print axioms layout_from_repeated_columns

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle
