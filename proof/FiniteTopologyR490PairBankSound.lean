module

public import FiniteTopologyR490PairBankLight
public import FiniteTopologyR490PairTwelveMasks

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts

/-- A pair already present in a partial upper list still gives the original cutoff in any extension. -/
theorem original_pairCheck_of_bank_hit {base picked remaining : List Nat} {bank : Nat}
    (baseSize : base.length = 6) (topSize : (picked ++ remaining).length = 6)
    (bounded : ∀ col ∈ base ++ (picked ++ remaining), col < 64)
    (ord : StrictOrder 12 (rowsFromLower 12 (base ++ (picked ++ remaining))))
    (bankProof : Light.pairBankValid base bank = true)
    (hit : Light.pairFound bank picked = true) :
    pairCheck 12 (rowsFromLower 12 (base ++ (picked ++ remaining))) = true := by
  obtain ⟨a, _, first⟩ := List.any_eq_true.mp hit
  obtain ⟨b, _, comparison⟩ := List.any_eq_true.mp first
  obtain ⟨earlier, available⟩ := Bool.and_eq_true_iff.mp comparison
  have aBound := a.isLt
  have bBound := b.isLt
  have headLength : picked.length ≤ 6 := by
    simp only [List.length_append] at topSize
    omega
  let left : Fin 6 := ⟨a.val, aBound.trans_le headLength⟩
  let right : Fin 6 := ⟨b.val, bBound.trans_le headLength⟩
  have values : a.val < b.val := of_decide_eq_true earlier
  have separate : left ≠ right := fun equal => by
    have same : a.val = b.val := congrArg (fun x : Fin 6 => x.val) equal
    omega
  have headBound (mask : Nat) (listed : mask ∈ picked) : mask < 64 :=
    bounded mask (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl listed))))
  have leftMask : (picked ++ remaining)[left.val]?.getD 0 = picked[a.val]?.getD 0 := by
    exact congrArg (fun item : Option Nat => item.getD 0) (List.getElem?_append_left aBound)
  have rightMask : (picked ++ remaining)[right.val]?.getD 0 = picked[b.val]?.getD 0 := by
    exact congrArg (fun item : Option Nat => item.getD 0) (List.getElem?_append_left bBound)
  have validMask (index : Nat) : (picked[index]?.getD 0) < 64 := by
    cases loc : picked[index]? with
    | none => decide
    | some mask =>
      exact headBound mask (List.mem_iff_getElem?.mpr ⟨index,loc⟩)
  have certified := Light.pairBankValid_sound bankProof (validMask a.val) (validMask b.val) available
  apply original_pairCheck_of_six_head_masks baseSize bounded left right separate ord
  rw [leftMask, rightMask, pairGreedy_eq_light]
  simpa only [Light.pairOnColumns, lightRowsFromLower_eq] using certified

#print axioms original_pairCheck_of_bank_hit

end FiniteTopology.R490FloorChecks
