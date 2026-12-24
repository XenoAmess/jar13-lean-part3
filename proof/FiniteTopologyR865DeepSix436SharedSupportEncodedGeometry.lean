module

public import FiniteTopologyR865DeepSix436SharedSupportPairLayout
public import FiniteTopologyR865DeepSixRepeatedMiddleFourMinimumEncodedLayout
import Mathlib.Tactic.FinCases
import all FiniteTopologyR490ArchivedCoverGate
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436

open Topology ObstructionStructure WeakDeletionLevelLayouts FourMinimumLayout
open R490FloorChecks R490FloorChecks.CoverGate
open private R490FloorChecks.CoverGate.col_lt_of_bounded from FiniteTopologyR490ArchivedCoverGate

set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

def pairedLowerColumns (pair other : Nat) (first : Bool) : List Nat :=
  [0, 0, 0, 0] ++ if first then [pair,pair,other] else [other,pair,pair]

def initialPairMiddleLabels : Fin 2 ⊕ Unit ≃ Fin 3 where
  toFun := fun i => i.elim Fin.castSucc (fun _ => 2)
  invFun := fun i => if h : i.val < 2 then .inl ⟨i.val,h⟩ else .inr ()
  left_inv := by
    rintro (i | terminal)
    · simp [i.isLt]
    · cases terminal
      rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

def pairMiddleLabels (first : Bool) : Fin 2 ⊕ Unit ≃ Fin 3 :=
  if first then initialPairMiddleLabels else
    initialPairMiddleLabels.trans ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2))

def pairLevelLabels (first : Bool) (perm : Fin 4 ≃ Fin 4) :
    (Fin 4 ⊕ (Fin 2 ⊕ Unit) ⊕ Fin 6) ≃ Fin 13 :=
  (Equiv.sumCongr (Equiv.refl (Fin 4)) (Equiv.sumCongr (pairMiddleLabels first) (Equiv.refl (Fin 6)))).trans
    (repeatedForkLabels 3 6 perm)

theorem pair_level_low (first : Bool) (perm : Fin 4 ≃ Fin 4) (i : Fin 4) :
    (pairLevelLabels first perm (.inl i)).val = (perm i).val := rfl

theorem pair_level_mid (first : Bool) (perm : Fin 4 ≃ Fin 4) (i : Fin 2 ⊕ Unit) :
    (pairLevelLabels first perm (.inr (.inl i))).val = 4+(pairMiddleLabels first i).val := rfl

theorem pair_level_peak (first : Bool) (perm : Fin 4 ≃ Fin 4) (i : Fin 6) :
    (pairLevelLabels first perm (.inr (.inr i))).val = 4+(3+i.val) := rfl

def layout_from_paired_lower_columns {pair other : Nat} {top : List Nat} {first : Bool}
    (ord : StrictOrder (13) (rowsFromLower (13) (pairedLowerColumns pair other first ++ top)))
    (fitted : ∀ c ∈ pairedLowerColumns pair other first ++ top, c < 2^(7))
    (peakCount : (maxima (CategoryOrder ord)).card = 6)
    (perm : Fin 4 ≃ Fin 4)
    (pairBits : ∀ i : Fin 13, pair.testBit i.val = true ↔ i.val=(perm 0).val ∨ i.val=(perm 1).val)
    (otherBits : ∀ i : Fin 13, other.testBit i.val = true ↔ i.val=(perm 0).val ∨ i.val=(perm 2).val) : SharedPair436 (CategoryOrder ord) := by
  let base := pairedLowerColumns pair other first
  let labels : (Fin 4 ⊕ (Fin 2 ⊕ Unit) ⊕ Fin 6) ≃ CategoryOrder ord := pairLevelLabels first perm
  have baseLen : base.length = 7 := by
    cases first <;> rfl
  have peakMax (i : Fin 6) : IsMax (labels (.inr (.inr i))) := by
    intro p le
    by_contra notLe
    have lt : labels (.inr (.inr i)) < p := lt_of_le_of_ne le (fun eq => notLe (le_of_eq eq.symm))
    let source : Fin (13) := pairLevelLabels first perm (.inr (.inr i))
    have index : 7 ≤ source.val := by
      change 7 ≤ (pairLevelLabels first perm (.inr (.inr i))).val
      rw [pair_level_peak]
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
    · let q : Fin (13) := pairLevelLabels first perm (.inl j)
      have bound : q.val < 4 := by
        change (pairLevelLabels first perm (.inl j)).val < 4
        rw [pair_level_low]
        exact (perm j).isLt
      have inBase : q.val < base.length := by rw [baseLen]; omega
      have column : (base ++ top)[q.val]?.getD 0 = 0 := by
        rw [List.getElem?_append_left inBase]
        change ((List.replicate 4 0 ++ (if first then [pair,pair,other] else [other,pair,pair]))[q.val]?.getD 0) = 0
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
  have middleNotMax (i : Fin 2 ⊕ Unit) : ¬ IsMax (labels (.inr (.inl i))) := by
    intro maximal
    have hit : labels (.inr (.inl i)) ∈ tipsSet := by
      rw [everyMax]
      exact mem_maxima.mpr maximal
    obtain ⟨j, _, eq⟩ := Finset.mem_map.mp hit
    change labels (.inr (.inr j)) = labels (.inr (.inl i)) at eq
    have clash : (Sum.inr j : (Fin 2 ⊕ Unit) ⊕ Fin 6) = Sum.inl i := Sum.inr.inj (labels.injective eq)
    exact Sum.inr_ne_inl clash
  have rawBit (i : Fin 2 ⊕ Unit) (p : CategoryOrder ord) :
      p < labels (.inr (.inl i)) ↔
        (i.elim (fun _ => pair) (fun _ => other)).testBit p.val = true := by
    let q : Fin 13 := pairLevelLabels first perm (.inr (.inl i))
    have index : q.val = 4+(pairMiddleLabels first i).val := pair_level_mid first perm i
    have inside : q.val < base.length := by rw [index, baseLen]; exact Nat.add_lt_add_left (pairMiddleLabels first i).isLt _
    have column : (base ++ top)[q.val]?.getD 0 = i.elim (fun _ => pair) (fun _ => other) := by
      rw [List.getElem?_append_left inside]
      change (pairedLowerColumns pair other first)[q.val]?.getD 0 = _
      rw [index]
      rcases i with i | terminal
      · fin_cases i <;> cases first <;> rfl
      · cases terminal
        cases first <;> rfl
    change strict (rowsFromLower 13 (base ++ top)) p.val q.val = true ↔ _
    have equation := (strict_rowsFromLower 13 (base ++ top) (show Fin 13 from p) q).trans
      (congrArg (fun c : Nat => c.testBit p.val) column)
    rw [equation]
  refine ⟨labels, lowMinimum, peakMax, middleNotMax (.inr ()), ?_, ?_⟩
  · intro i p
    rw [rawBit (.inl i) p]
    change pair.testBit p.val = true ↔ _
    rw [pairBits (show Fin 13 from p)]
    exact or_congr ⟨fun h => Fin.ext h, congrArg Fin.val⟩ ⟨fun h => Fin.ext h, congrArg Fin.val⟩
  · intro p
    rw [rawBit (.inr ()) p]
    change other.testBit p.val = true ↔ _
    rw [otherBits (show Fin 13 from p)]
    exact or_congr ⟨fun h => Fin.ext h, congrArg Fin.val⟩ ⟨fun h => Fin.ext h, congrArg Fin.val⟩

#print axioms layout_from_paired_lower_columns

end FiniteTopology.R865DeepSixThreshold.RepeatedMiddle.SharedPair436
