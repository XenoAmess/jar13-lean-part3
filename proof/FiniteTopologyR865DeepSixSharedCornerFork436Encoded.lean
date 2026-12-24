module

public import FiniteTopologyR865DeepSixSharedCornerFork436ActualFloor
public import FiniteTopologyR865DeepSixRepeatedMiddleFourMinimumEncodedLayout
import Mathlib.Tactic.FinCases
import all FiniteTopologyR490ArchivedCoverGate
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Fork436Layout

open Topology ObstructionStructure WeakDeletionLevelLayouts FourMinimumLayout
open R490FloorChecks R490FloorChecks.CoverGate
open private R490FloorChecks.CoverGate.col_lt_of_bounded from FiniteTopologyR490ArchivedCoverGate

set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

def sharedForkColumns (support : Nat) : List Nat := [0, 0, 0, 0, support, support, support ||| 48]

def layout_from_shared_fork_columns {support : Nat} {top : List Nat}
    (ord : StrictOrder (13) (rowsFromLower (13) (sharedForkColumns support ++ top)))
    (fitted : ∀ c ∈ sharedForkColumns support ++ top, c < 2^(7))
    (peakCount : (maxima (CategoryOrder ord)).card = 6)
    (perm : Fin 4 ≃ Fin 4)
    (bits : ∀ i : Fin (13), support.testBit i.val = true ↔
      i.val = (perm 0).val ∨ i.val = (perm 1).val) : Fork436Layout (CategoryOrder ord) := by
  let base := sharedForkColumns support
  let labels : (Fin 4 ⊕ Fin 3 ⊕ Fin 6) ≃ CategoryOrder ord := repeatedForkLabels 3 6 perm
  have baseLen : base.length = 7 := by
    rfl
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
  have lowMinimum (j : Fin 4) : IsMin (labels (.inl j)) := by
    intro p le
    rcases lt_or_eq_of_le le with lt | eq
    · let q : Fin (13) := repeatedForkLabels 3 6 perm (.inl j)
      have bound : q.val < 4 := by
        change (repeatedForkLabels 3 6 perm (.inl j)).val < 4
        rw [repeatedFork_label_low (t := 3) (k := 6)]
        exact (perm j).isLt
      have inBase : q.val < base.length := by rw [baseLen]; omega
      have column : (base ++ top)[q.val]?.getD 0 = 0 := by
        rw [List.getElem?_append_left inBase]
        change ((List.replicate 4 0 ++ [support,support,support ||| 48])[q.val]?.getD 0) = 0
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
  have middleNotMax (i : Fin 3) : ¬ IsMax (labels (.inr (.inl i))) := by
    intro maximal
    have hit : labels (.inr (.inl i)) ∈ tipsSet := by
      rw [everyMax]
      exact mem_maxima.mpr maximal
    obtain ⟨j, _, eq⟩ := Finset.mem_map.mp hit
    change labels (.inr (.inr j)) = labels (.inr (.inl i)) at eq
    have clash : (Sum.inr j : Fin 3 ⊕ Fin 6) = Sum.inl i := Sum.inr.inj (labels.injective eq)
    exact Sum.inr_ne_inl clash
  have rawBit (i : Fin 3) (p : CategoryOrder ord) :
      p < labels (.inr (.inl i)) ↔
        (if i = 2 then support ||| 48 else support).testBit p.val = true := by
    let q : Fin 13 := repeatedForkLabels 3 6 perm (.inr (.inl i))
    have index : q.val = 4 + i.val := repeatedFork_label_mid perm i
    have inside : q.val < base.length := by rw [index, baseLen]; exact Nat.add_lt_add_left i.isLt _
    have column : (base ++ top)[q.val]?.getD 0 = if i=2 then support ||| 48 else support := by
      rw [List.getElem?_append_left inside]
      change (sharedForkColumns support)[q.val]?.getD 0 = _
      rw [index]
      fin_cases i <;> rfl
    change strict (rowsFromLower 13 (base ++ top)) p.val q.val = true ↔ _
    have equation := (strict_rowsFromLower 13 (base ++ top) (show Fin 13 from p) q).trans
      (congrArg (fun c : Nat => c.testBit p.val) column)
    rw [equation]
  have lowBits (p : CategoryOrder ord) :
      support.testBit p.val = true ↔ p = labels (.inl 0) ∨ p = labels (.inl 1) := by
    rw [bits (show Fin 13 from p)]
    exact or_congr ⟨fun h => Fin.ext h, congrArg Fin.val⟩ ⟨fun h => Fin.ext h, congrArg Fin.val⟩
  refine ⟨labels, lowMinimum, peakMax, middleNotMax, ?_, ?_, ?_⟩
  · intro p
    exact (rawBit 0 p).trans (by simpa only [show (0:Fin 3) ≠ 2 from by decide, if_false] using lowBits p)
  · intro p
    exact (rawBit 1 p).trans (by simpa only [show (1:Fin 3) ≠ 2 from by decide, if_false] using lowBits p)
  · intro p
    rw [rawBit 2 p, if_pos rfl, Nat.testBit_or, Bool.or_eq_true, lowBits]
    have upperBit : (48 : Nat).testBit p.val = true ↔
        p = labels (.inr (.inl 0)) ∨ p = labels (.inr (.inl 1)) := by
      have mask : ∀ i : Fin 13, (48 : Nat).testBit i.val = true ↔ i.val=4 ∨ i.val=5 := by decide
      rw [mask (show Fin 13 from p)]
      exact or_congr ⟨fun h => Fin.ext h, congrArg Fin.val⟩ ⟨fun h => Fin.ext h, congrArg Fin.val⟩
    rw [upperBit]
    exact or_assoc

def HasSharedForkSupport (base : List Nat) : Prop :=
  ∃ support ∈ [3,5,6,9,10,12], base = sharedForkColumns support

theorem shared_fork_shape436_floor {base top : List Nat} (identified : HasSharedForkSupport base)
    (ord : StrictOrder 13 (rowsFromLower 13 (base ++ top)))
    (fitted : ∀ col ∈ base ++ top, col < 128)
    (peaks : (maxima (CategoryOrder ord)).card = 6)
    (clean : NoBeat (CategoryOrder ord))
    (ordinary : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 6)
    (mark : CategoryOrder ord) (weak : IsWeakPoint mark)
    (connected : ∀ p, (comparabilitySetoid (CategoryOrder ord)).r p mark)
    {b : Nat} (after : HasCategoricalOpenCover (WithLowerSet {p : CategoryOrder ord // p≠mark}) b) :
    4 ≤ b := by
  obtain ⟨support,listed,rfl⟩ := identified
  obtain ⟨perm,bits⟩ := repeated_support_labels listed
  let g := layout_from_shared_fork_columns ord fitted peaks perm bits
  have conn (p q : CategoryOrder ord) : (comparabilitySetoid (CategoryOrder ord)).r p q :=
    (comparabilitySetoid (CategoryOrder ord)).trans (connected p)
      ((comparabilitySetoid (CategoryOrder ord)).symm (connected q))
  exact g.fork436_target_floor clean conn peaks ordinary mark weak after

#print axioms layout_from_shared_fork_columns
#print axioms shared_fork_shape436_floor

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.Fork436Layout
