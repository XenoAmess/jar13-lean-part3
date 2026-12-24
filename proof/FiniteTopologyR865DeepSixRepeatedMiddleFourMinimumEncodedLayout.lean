module

public import FiniteTopologyR865DeepSixRepeatedMiddleFourMinimumActualFloor
import all FiniteTopologyR490ArchivedCoverGate
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FourMinimumLayout

open Topology ObstructionStructure WeakDeletionLevelLayouts
open R490FloorChecks R490FloorChecks.CoverGate
open private R490FloorChecks.CoverGate.col_lt_of_bounded from FiniteTopologyR490ArchivedCoverGate

set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

def repeatedForkColumns (t support : Nat) : List Nat :=
  List.replicate 4 0 ++ List.replicate t support

def repeatedForkLabels (t k : Nat) (perm : Fin 4 ≃ Fin 4) :
    (Fin 4 ⊕ Fin t ⊕ Fin k) ≃ Fin (4+(t+k)) :=
  (Equiv.sumCongr perm (finSumFinEquiv : Fin t ⊕ Fin k ≃ Fin (t+k))).trans
    (finSumFinEquiv : Fin 4 ⊕ Fin (t+k) ≃ Fin (4+(t+k)))

theorem repeatedFork_label_low {t k : Nat} (perm : Fin 4 ≃ Fin 4) (i : Fin 4) :
    (repeatedForkLabels t k perm (.inl i)).val = (perm i).val := rfl

theorem repeatedFork_label_mid {t k : Nat} (perm : Fin 4 ≃ Fin 4) (i : Fin t) :
    (repeatedForkLabels t k perm (.inr (.inl i))).val = 4+i.val := rfl

theorem repeatedFork_label_peak {t k : Nat} (perm : Fin 4 ≃ Fin 4) (i : Fin k) :
    (repeatedForkLabels t k perm (.inr (.inr i))).val = 4+(t+i.val) := rfl

def layout_from_repeated_columns {support : Nat} {top : List Nat}
    (ord : StrictOrder (13) (rowsFromLower (13) (repeatedForkColumns 3 support ++ top)))
    (fitted : ∀ c ∈ repeatedForkColumns 3 support ++ top, c < 2^(7))
    (peakCount : (maxima (CategoryOrder ord)).card = 6)
    (perm : Fin 4 ≃ Fin 4)
    (bits : ∀ i : Fin (13), support.testBit i.val = true ↔
      i.val = (perm 0).val ∨ i.val = (perm 1).val) : FourMinimumLayout (CategoryOrder ord) := by
  let base := repeatedForkColumns 3 support
  let labels : (Fin 4 ⊕ Fin 3 ⊕ Fin 6) ≃ CategoryOrder ord := repeatedForkLabels 3 6 perm
  have baseLen : base.length = 7 := by
    simp only [base, repeatedForkColumns, List.length_append, List.length_replicate]
  have peakMax (i : Fin 6) : IsMax (labels (.inr (.inr i))) := by
    intro p le
    by_contra notLe
    have lt : labels (.inr (.inr i)) < p := lt_of_le_of_ne le (fun eq => notLe (le_of_eq eq.symm))
    let source : Fin (13) := repeatedForkLabels 3 6 perm (.inr (.inr i))
    have index : 7 ≤ source.val := by
      change 7 ≤ (repeatedForkLabels 3 6 perm (.inr (.inr i))).val
      rw [repeatedFork_label_peak (t := 3) (k := 6)]
      omega
    have strictEdge : strict (rowsFromLower (13) (base ++ top)) source.val p.val = true := lt
    have edge := (strict_rowsFromLower (13) (base ++ top) source
      (show Fin (13) from p)).symm.trans strictEdge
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
  let tips : Fin 6 ↪ CategoryOrder ord :=
    ⟨fun i => labels (.inr (.inr i)), fun _ _ h => Sum.inr.inj (Sum.inr.inj (labels.injective h))⟩
  let tipsSet := Finset.univ.map tips
  have tipsCard : tipsSet.card = 6 := by simp [tipsSet]
  have tipsSubset : tipsSet ⊆ maxima (CategoryOrder ord) := by
    intro x hit
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hit
    exact mem_maxima.mpr (peakMax i)
  have everyMax : tipsSet = maxima (CategoryOrder ord) :=
    Finset.eq_of_subset_of_card_le tipsSubset (by rw [tipsCard, peakCount])
  refine ⟨labels, ?_, peakMax, ?_, ?_⟩
  · intro j p le
    rcases lt_or_eq_of_le le with lt | eq
    · let q : Fin (13) := repeatedForkLabels 3 6 perm (.inl j)
      have bound : q.val < 4 := by
        change (repeatedForkLabels 3 6 perm (.inl j)).val < 4
        rw [repeatedFork_label_low (t := 3) (k := 6)]
        exact (perm j).isLt
      have inBase : q.val < base.length := by rw [baseLen]; omega
      have column : (base ++ top)[q.val]?.getD 0 = 0 := by
        rw [List.getElem?_append_left inBase]
        change ((List.replicate 4 0 ++ List.replicate 3 support)[q.val]?.getD 0) = 0
        rw [List.getElem?_append_left (by simpa using bound)]
        have index : q.val < (List.replicate 4 0).length := by
          simpa only [List.length_replicate] using bound
        rw [List.getElem?_eq_getElem index]
        exact List.getElem_replicate index
      have strictEdge : strict (rowsFromLower (13) (base ++ top)) p.val q.val = true := lt
      have edge := (strict_rowsFromLower (13) (base ++ top)
        (show Fin (13) from p) q).symm.trans strictEdge
      simp [column] at edge
    · exact eq.ge
  · intro i maximal
    have hit : labels (.inr (.inl i)) ∈ tipsSet := by
      rw [everyMax]
      exact mem_maxima.mpr maximal
    obtain ⟨j, _, eq⟩ := Finset.mem_map.mp hit
    change labels (.inr (.inr j)) = labels (.inr (.inl i)) at eq
    have clash : (Sum.inr j : Fin 3 ⊕ Fin 6) = Sum.inl i := Sum.inr.inj (labels.injective eq)
    exact Sum.inr_ne_inl clash
  · intro i p
    let q : Fin (13) := repeatedForkLabels 3 6 perm (.inr (.inl i))
    have index : q.val = 4+i.val := repeatedFork_label_mid perm i
    have inside : q.val < base.length := by rw [index, baseLen]; exact Nat.add_lt_add_left i.isLt _
    have column : (base ++ top)[q.val]?.getD 0 = support := by
      rw [List.getElem?_append_left inside]
      change ((List.replicate 4 0 ++ List.replicate 3 support)[q.val]?.getD 0) = support
      rw [List.getElem?_append_right (by simpa only [List.length_replicate,index] using Nat.le_add_right 4 i.val)]
      have atMid : q.val - (List.replicate 4 (0 : Nat)).length < (List.replicate 3 support).length := by
        rw [index, List.length_replicate, List.length_replicate]
        have := i.isLt
        omega
      rw [List.getElem?_eq_getElem atMid]
      exact List.getElem_replicate atMid
    change strict (rowsFromLower (13) (base ++ top)) p.val q.val = true ↔ _
    have rel := strict_rowsFromLower (13) (base ++ top) (show Fin (13) from p) q
    have equals : strict (rowsFromLower (13) (base ++ top)) p.val q.val =
        support.testBit p.val :=
      rel.trans (congrArg (fun col : Nat => col.testBit p.val) column)
    rw [equals,bits (show Fin (13) from p)]
    exact or_congr ⟨fun h => Fin.ext h, congrArg Fin.val⟩ ⟨fun h => Fin.ext h, congrArg Fin.val⟩


def HasRepeatedSupport (base : List Nat) : Prop :=
  ∃ support ∈ [3,5,6,9,10,12], base = repeatedForkColumns 3 support

theorem repeated_support_labels {support : Nat} (listed : support ∈ [3,5,6,9,10,12]) :
    ∃ perm : Fin 4 ≃ Fin 4, ∀ i : Fin 13, support.testBit i.val = true ↔
      i.val = (perm 0).val ∨ i.val = (perm 1).val := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Equiv.refl (Fin 4),by decide⟩
  · exact ⟨Equiv.swap (1 : Fin 4) 2,by decide⟩
  · exact ⟨Equiv.swap (0 : Fin 4) 2,by decide⟩
  · exact ⟨Equiv.swap (1 : Fin 4) 3,by decide⟩
  · exact ⟨Equiv.swap (0 : Fin 4) 3,by decide⟩
  · exact ⟨(Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3),by decide⟩

theorem repeated_shape436_floor {base top : List Nat} (repeated : HasRepeatedSupport base)
    (ord : StrictOrder 13 (rowsFromLower 13 (base ++ top)))
    (fitted : ∀ col ∈ base ++ top, col < 128)
    (peaks : (maxima (CategoryOrder ord)).card = 6)
    (clean : NoBeat (CategoryOrder ord))
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 6)
    (mark : CategoryOrder ord) (weak : IsWeakPoint mark)
    (connected : ∀ p, (comparabilitySetoid (CategoryOrder ord)).r p mark)
    {b : Nat} (after : HasCategoricalOpenCover (WithLowerSet {p : CategoryOrder ord // p≠mark}) b) :
    4 ≤ b := by
  obtain ⟨support,listed,rfl⟩ := repeated
  obtain ⟨perm,bits⟩ := repeated_support_labels listed
  let g := layout_from_repeated_columns ord fitted peaks perm bits
  have conn (p q : CategoryOrder ord) : (comparabilitySetoid (CategoryOrder ord)).r p q :=
    (comparabilitySetoid (CategoryOrder ord)).trans (connected p)
      ((comparabilitySetoid (CategoryOrder ord)).symm (connected q))
  exact g.repeated_middle_four_minima_target_floor clean conn peaks ordinary mark weak after

#print axioms layout_from_repeated_columns
#print axioms repeated_shape436_floor

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.FourMinimumLayout
