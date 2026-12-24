module

public import FiniteTopologyR865DeepSixThreeLevelWeakMinima
public import FiniteTopologyR865DeepSixRepeatedMiddleGenericEncodedLayout

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.ThreeLevelOrder

open Topology ObstructionStructure WeakDeletionLevelLayouts

set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

def orderedLevels (m t h : Nat) :
    (Fin m ⊕ Fin t ⊕ Fin h) ≃ Fin (m+(t+h)) :=
  (Equiv.sumCongr (Equiv.refl (Fin m)) (finSumFinEquiv : Fin t ⊕ Fin h ≃ Fin (t+h))).trans
    (finSumFinEquiv : Fin m ⊕ Fin (t+h) ≃ Fin (m+(t+h)))

theorem orderedLevels_low {m t h : Nat} (j : Fin m) :
    (orderedLevels m t h (.inl j)).val = j.val := rfl

theorem orderedLevels_mid {m t h : Nat} (j : Fin t) :
    (orderedLevels m t h (.inr (.inl j))).val = m+j.val := rfl

theorem orderedLevels_peak {m t h : Nat} (k : Fin h) :
    (orderedLevels m t h (.inr (.inr k))).val = m+(t+k.val) := rfl

def from_flat_lower_columns {m t h : Nat} {base top : List Nat}
    (ord : StrictOrder (m+(t+h)) (rowsFromLower (m+(t+h)) (base ++ top)))
    (baseLength : base.length=m+t)
    (lowZero : ∀ i : Fin m, base[i.val]?.getD 0=0)
    (mediumSmall : ∀ i : Fin t, base[m+i.val]?.getD 0 < 2^m)
    (bounded : ∀ col ∈ base++top, col < 2^(m+t)) :
    ThreeLevelOrder (CategoryOrder ord) m t h := by
  let labels : (Fin m ⊕ Fin t ⊕ Fin h) ≃ CategoryOrder ord := orderedLevels m t h
  refine ⟨labels, ?_, ?_, ?_⟩
  · intro i p le
    rcases lt_or_eq_of_le le with lt | eq
    · let q : Fin (m+(t+h)) := orderedLevels m t h (.inl i)
      have index : q.val=i.val := orderedLevels_low i
      have inBase : q.val<base.length := by rw [index,baseLength]; omega
      have column : (base++top)[q.val]?.getD 0=0 := by
        rw [List.getElem?_append_left inBase,index,lowZero i]
      have strictEdge : strict (rowsFromLower (m+(t+h)) (base++top)) p.val q.val=true := lt
      have edge := (strict_rowsFromLower (m+(t+h)) (base++top)
        (show Fin (m+(t+h)) from p) q).symm.trans strictEdge
      simp only [column,Nat.zero_testBit,Bool.false_eq_true] at edge
    · exact eq.ge
  · intro i p le
    by_contra notLe
    have lt : labels (.inr (.inr i)) < p :=
      lt_of_le_of_ne le (fun eq => notLe (le_of_eq eq.symm))
    let a : Fin (m+(t+h)) := orderedLevels m t h (.inr (.inr i))
    have index : m+t ≤ a.val := by
      rw [show a.val = (orderedLevels m t h (.inr (.inr i))).val from rfl,orderedLevels_peak]
      omega
    have strictEdge : strict (rowsFromLower (m+(t+h)) (base++top)) a.val p.val=true := lt
    have edge := (strict_rowsFromLower (m+(t+h)) (base++top)
      a (show Fin (m+(t+h)) from p)).symm.trans strictEdge
    have colSmall : (base++top)[p.val]?.getD 0 < 2^(m+t) := by
      cases v : (base++top)[p.val]? with
      | none => simp [v,Nat.two_pow_pos]
      | some col =>
          obtain ⟨valid,seen⟩ := List.getElem?_eq_some_iff.mp v
          simpa only [v,Option.getD_some] using bounded col (seen ▸ List.getElem_mem valid)
    have no := Nat.testBit_lt_two_pow (colSmall.trans_le (Nat.pow_le_pow_right (by decide) index))
    exact Bool.false_ne_true (no.symm.trans edge)
  · intro i p lt
    let q : Fin (m+(t+h)) := orderedLevels m t h (.inr (.inl i))
    have index : q.val=m+i.val := orderedLevels_mid i
    have inBase : q.val<base.length := by rw [index,baseLength]; omega
    have strictEdge : strict (rowsFromLower (m+(t+h)) (base++top)) p.val q.val=true := lt
    have edge := (strict_rowsFromLower (m+(t+h)) (base++top)
      (show Fin (m+(t+h)) from p) q).symm.trans strictEdge
    rw [List.getElem?_append_left inBase,index] at edge
    have low : p.val<m := by
      by_contra! tooHigh
      have absent := Nat.testBit_lt_two_pow
        ((mediumSmall i).trans_le (Nat.pow_le_pow_right (by decide) tooHigh))
      exact Bool.false_ne_true (absent.symm.trans edge)
    exact ⟨⟨p.val,low⟩,Fin.ext rfl⟩

theorem flat_lower_low_mid_iff {m t h : Nat} {base top : List Nat}
    (ord : StrictOrder (m+(t+h)) (rowsFromLower (m+(t+h)) (base ++ top)))
    (baseLength : base.length=m+t) (i : Fin m) (j : Fin t) :
    let p : CategoryOrder ord := orderedLevels m t h (.inl i)
    let q : CategoryOrder ord := orderedLevels m t h (.inr (.inl j))
    p < q ↔ (base[m+j.val]?.getD 0).testBit i.val=true := by
  dsimp only
  let p := orderedLevels m t h (.inl i)
  let q := orderedLevels m t h (.inr (.inl j))
  have inside : q.val<base.length := by rw [show q.val=m+j.val from orderedLevels_mid j,baseLength]; omega
  change strict (rowsFromLower (m+(t+h)) (base++top)) p.val q.val=true ↔ _
  rw [strict_rowsFromLower (m+(t+h)) (base++top) p q,List.getElem?_append_left inside]
  rfl

theorem flat_lower_below_peak_iff {m t h : Nat} {base top : List Nat}
    (ord : StrictOrder (m+(t+h)) (rowsFromLower (m+(t+h)) (base ++ top)))
    (baseLength : base.length=m+t) (p : CategoryOrder ord) (a : Fin h) :
    (p < (orderedLevels m t h (.inr (.inr a)) : CategoryOrder ord)) ↔
      (top[a.val]?.getD 0).testBit p.val=true := by
  let q := orderedLevels m t h (.inr (.inr a))
  have index : q.val=m+(t+a.val) := orderedLevels_peak a
  have start : base.length≤q.val := by rw [baseLength,index]; omega
  change strict (rowsFromLower (m+(t+h)) (base++top)) p.val q.val=true ↔ _
  rw [strict_rowsFromLower (m+(t+h)) (base++top) (show Fin (m+(t+h)) from p) q,
    List.getElem?_append_right start,index,baseLength,show m+(t+a.val)-(m+t)=a.val by omega]

#print axioms from_flat_lower_columns
#print axioms flat_lower_low_mid_iff
#print axioms flat_lower_below_peak_iff

end FiniteTopology.R865DeepSixThreshold.ThreeLevelOrder