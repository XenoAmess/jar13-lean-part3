module

public import FiniteTopologyDeepEightMarkedScreen

@[expose] public section

namespace FiniteTopology.DeepEightScreen

open WeakDeletionMaskedBeat

def appendMaskBit (mask : Nat) (high : Bool) (n : Nat) : Nat :=
  mask ||| (if high then 2 ^ n else 0)

private theorem appendMaskBit_bound {mask n : Nat} (small : mask < 2 ^ n) (high : Bool) :
    appendMaskBit mask high n < 2 ^ (n + 1) := by
  apply Nat.or_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  cases high
  · exact Nat.two_pow_pos _
  · exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

private theorem appendMaskBit_low (mask : Nat) (high : Bool) {n : Nat} (i : Fin n) :
    (appendMaskBit mask high n).testBit i = mask.testBit i := by
  cases high <;> simp [appendMaskBit, Nat.testBit_or, i.isLt.ne.symm]

private theorem appendMaskBit_high {mask n : Nat} (small : mask < 2 ^ n) (high : Bool) :
    (appendMaskBit mask high n).testBit n = high := by
  cases high <;> simp [appendMaskBit, Nat.testBit_or, Nat.testBit_lt_two_pow small]

/-- Appending a label changes only the top bit of each incumbent's
strict upward mask. -/
def appendedUpperMask (n : Nat) (r : Rows) (d : DownUpDescriptor) (i : Fin (n+1)) : Nat :=
  Fin.lastCases (d.above % 2 ^ n)
    (fun x => appendMaskBit (extensionAbove n r x) (d.below.testBit x) n) i

/-- Appending a label changes only the top bit of each incumbent's
strict downward mask. -/
def appendedLowerMask (n : Nat) (r : Rows) (d : DownUpDescriptor) (i : Fin (n+1)) : Nat :=
  Fin.lastCases (d.below % 2 ^ n)
    (fun x => appendMaskBit (extensionBelow n r x) (d.above.testBit x) n) i

private theorem testBit_appendedUpper {n : Nat} (r : Rows) (d : DownUpDescriptor) (i j : Fin (n+1)) :
    (appendedUpperMask n r d i).testBit j = strict (appendDownUp n r d) i j := by
  induction i using Fin.lastCases with
  | last =>
    rw [appendedUpperMask, Fin.lastCases_last]
    induction j using Fin.lastCases with
    | last =>
      rw [appendDownUp_last_last]
      exact Nat.testBit_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _))
    | cast j =>
      rw [appendDownUp_last_old]
      change (d.above % 2 ^ n).testBit j = _
      simp only [Nat.testBit_mod_two_pow, j.isLt, decide_true, Bool.true_and]
  | cast i =>
    rw [appendedUpperMask, Fin.lastCases_castSucc]
    induction j using Fin.lastCases with
    | last =>
      rw [appendDownUp_old_last]
      exact appendMaskBit_high (extensionAbove_bound n r _) _
    | cast j =>
      rw [appendDownUp_old_old]
      exact (appendMaskBit_low _ _ j).trans (testBit_extensionAbove r i j)

private theorem testBit_appendedLower {n : Nat} (r : Rows) (d : DownUpDescriptor) (i j : Fin (n+1)) :
    (appendedLowerMask n r d i).testBit j = strict (appendDownUp n r d) j i := by
  induction i using Fin.lastCases with
  | last =>
    rw [appendedLowerMask, Fin.lastCases_last]
    induction j using Fin.lastCases with
    | last =>
      rw [appendDownUp_last_last]
      exact Nat.testBit_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _))
    | cast j =>
      rw [appendDownUp_old_last]
      change (d.below % 2 ^ n).testBit j = _
      simp only [Nat.testBit_mod_two_pow, j.isLt, decide_true, Bool.true_and]
  | cast i =>
    rw [appendedLowerMask, Fin.lastCases_castSucc]
    induction j using Fin.lastCases with
    | last =>
      rw [appendDownUp_last_old]
      exact appendMaskBit_high (extensionBelow_bound n r _) _
    | cast j =>
      rw [appendDownUp_old_old]
      exact (appendMaskBit_low _ _ j).trans (testBit_extensionBelow r i j)

theorem appendedUpperMask_eq {n : Nat} (r : Rows) (d : DownUpDescriptor) (i : Fin (n+1)) :
    appendedUpperMask n r d i = extensionAbove (n+1) (appendDownUp n r d) i := by
  have size : appendedUpperMask n r d i < 2 ^ (n + 1) := by
    induction i using Fin.lastCases with
    | last =>
      rw [appendedUpperMask, Fin.lastCases_last]
      exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
    | cast i =>
      rw [appendedUpperMask, Fin.lastCases_castSucc]
      exact appendMaskBit_bound (extensionAbove_bound _ _ _) _
  apply maskFace_injective size (extensionAbove_bound _ _ _)
  ext j
  rw [mem_maskFace, mem_maskFace, testBit_appendedUpper, testBit_extensionAbove]

theorem appendedLowerMask_eq {n : Nat} (r : Rows) (d : DownUpDescriptor) (i : Fin (n+1)) :
    appendedLowerMask n r d i = extensionBelow (n+1) (appendDownUp n r d) i := by
  have size : appendedLowerMask n r d i < 2 ^ (n + 1) := by
    induction i using Fin.lastCases with
    | last =>
      rw [appendedLowerMask, Fin.lastCases_last]
      exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
    | cast i =>
      rw [appendedLowerMask, Fin.lastCases_castSucc]
      exact appendMaskBit_bound (extensionBelow_bound _ _ _) _
  apply maskFace_injective size (extensionBelow_bound _ _ _)
  ext j
  rw [mem_maskFace, mem_maskFace, testBit_appendedLower, testBit_extensionBelow]

def appendedWeakCheck (n : Nat) (r : Rows) (d : DownUpDescriptor) (mark : Fin (n+1)) : Bool :=
  maskedWeak (Vector.ofFn (appendedUpperMask n r d)) (Vector.ofFn (appendedLowerMask n r d)) mark

theorem appendedWeakCheck_eq (n : Nat) (r : Rows) (d : DownUpDescriptor) (mark : Fin (n+1)) :
    appendedWeakCheck n r d mark =
      maskedWeak (upperMasks (n+1) (appendDownUp n r d)) (lowerMasks (n+1) (appendDownUp n r d)) mark := by
  have ups : appendedUpperMask n r d = fun i : Fin (n+1) => extensionAbove (n+1) (appendDownUp n r d) i :=
    funext (appendedUpperMask_eq r d)
  have lows : appendedLowerMask n r d = fun i : Fin (n+1) => extensionBelow (n+1) (appendDownUp n r d) i :=
    funext (appendedLowerMask_eq r d)
  rw [appendedWeakCheck, upperMasks, lowerMasks, ups, lows]

#print axioms appendedUpperMask_eq
#print axioms appendedLowerMask_eq
#print axioms appendedWeakCheck_eq

end FiniteTopology.DeepEightScreen
