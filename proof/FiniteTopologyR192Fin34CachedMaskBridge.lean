module

public import FiniteTopologyR192Fin34CachedMasks
public import FiniteTopologyR192Fin34MarkedDescriptorBridge
import all FiniteTopologyR192Fin34MarkedDescriptorBridge
import all FiniteTopologyR192Fin34MarkedArithmeticBridge
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open WeakDeletionMaskedBeat

private theorem extendSide_get {n : Nat} (base : Vector Nat n) (added newRow : Nat) (point : Fin (n + 1)) :
    (Fin34Arithmetic.extendSide base added newRow).get point =
      Fin.lastCases (newRow % 2 ^ n)
        (fun old => base.get old ||| (if added.testBit old then 2 ^ n else 0)) point := by
  let rowFn : Fin (n + 1) → Nat := fun i =>
    Fin.lastCases (newRow % 2 ^ n)
      (fun old => base.get old ||| (if added.testBit old then 2 ^ n else 0)) i
  exact Vector.getElem_ofFn (f := rowFn) point.isLt

private theorem extendSide_bound {n : Nat} (base : Vector Nat n) (added newRow : Nat)
    (bounded : ∀ old : Fin n, base.get old < 2 ^ n) (point : Fin (n + 1)) :
    (Fin34Arithmetic.extendSide base added newRow).get point < 2 ^ (n + 1) := by
  have step : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
  rw [extendSide_get]
  refine Fin.lastCases ?_ (fun old => ?_) point
  · simpa only [Fin.lastCases_last] using (Nat.mod_lt newRow (Nat.two_pow_pos n)).trans step
  · simp only [Fin.lastCases_castSucc]
    apply Nat.or_lt_two_pow ((bounded old).trans step)
    by_cases h : added.testBit old = true
    · simpa only [h, ite_true] using step
    · simp [h, Nat.two_pow_pos]

private theorem eq_of_bounded_bits {n a b : Nat} (aBound : a < 2 ^ n) (bBound : b < 2 ^ n)
    (same : ∀ i : Fin n, a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro bit
  by_cases within : bit < n
  · exact same ⟨bit, within⟩
  · have align : 2 ^ n ≤ 2 ^ bit := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt within)
    rw [Nat.testBit_lt_two_pow (aBound.trans_le align), Nat.testBit_lt_two_pow (bBound.trans_le align)]

private theorem extendSide_of_bits {n : Nat} (base : Vector Nat n) (added newRow : Nat)
    (target : Vector Nat (n + 1))
    (baseBound : ∀ old : Fin n, base.get old < 2 ^ n)
    (targetBound : ∀ i : Fin (n + 1), target.get i < 2 ^ (n + 1))
    (oldOld : ∀ i j : Fin n, (target.get i.castSucc).testBit j.castSucc = (base.get i).testBit j)
    (oldLast : ∀ i : Fin n, (target.get i.castSucc).testBit (Fin.last n) = added.testBit i)
    (lastOld : ∀ j : Fin n, (target.get (Fin.last n)).testBit j.castSucc = newRow.testBit j)
    (lastLast : (target.get (Fin.last n)).testBit (Fin.last n) = false) :
    Fin34Arithmetic.extendSide base added newRow = target := by
  have pointwise (point : Fin (n + 1)) :
      (Fin34Arithmetic.extendSide base added newRow).get point = target.get point := by
    apply eq_of_bounded_bits (extendSide_bound base added newRow baseBound point) (targetBound point)
    intro bit
    refine Fin.lastCases ?_ (fun oldPoint => ?_) point
    · refine Fin.lastCases ?_ (fun oldBit => ?_) bit
      · rw [lastLast]
        simp [extendSide_get, Nat.testBit_mod_two_pow]
      · rw [lastOld oldBit]
        simp [extendSide_get, Nat.testBit_mod_two_pow, oldBit.isLt]
    · refine Fin.lastCases ?_ (fun oldBit => ?_) bit
      · rw [oldLast oldPoint]
        have clear := Nat.testBit_lt_two_pow (baseBound oldPoint)
        cases h : added.testBit oldPoint <;>
          simp [extendSide_get, Nat.testBit_or, Nat.testBit_two_pow, clear, h]
      · rw [oldOld oldPoint oldBit]
        cases h : added.testBit oldPoint <;>
          simp [extendSide_get, Nat.testBit_or, Nat.testBit_two_pow, oldBit.isLt.ne.symm, h]
  apply Vector.ext
  intro index inside
  exact pointwise ⟨index, inside⟩

private theorem extendUpperMasks {n : Nat} (seed : Rows) (d : DownUpDescriptor) :
    Fin34Arithmetic.extendSide (Fin34Arithmetic.upperMasks n seed) d.below d.above =
      upperMasks (n + 1) (appendDownUp n seed d) := by
  change Fin34Arithmetic.extendSide (upperMasks n seed) d.below d.above = _
  apply extendSide_of_bits
  · intro i
    rw [upperMaskAt]
    exact extensionAbove_bound n seed i
  · intro i
    rw [upperMaskAt]
    exact extensionAbove_bound (n + 1) (appendDownUp n seed d) i
  · intro i j
    simp only [upperMaskAt, testBit_extensionAbove, appendDownUp_old_old]
  · intro i
    simp only [upperMaskAt, testBit_extensionAbove, appendDownUp_old_last]
  · intro j
    simp only [upperMaskAt, testBit_extensionAbove, appendDownUp_last_old]
  · simp only [upperMaskAt, testBit_extensionAbove, appendDownUp_last_last]

private theorem extendLowerMasks {n : Nat} (seed : Rows) (d : DownUpDescriptor) :
    Fin34Arithmetic.extendSide (Fin34Arithmetic.lowerMasks n seed) d.above d.below =
      lowerMasks (n + 1) (appendDownUp n seed d) := by
  rw [arithmeticLowerMasks_eq]
  apply extendSide_of_bits
  · intro i
    rw [lowerMaskAt]
    exact extensionBelow_bound n seed i
  · intro i
    rw [lowerMaskAt]
    exact extensionBelow_bound (n + 1) (appendDownUp n seed d) i
  · intro i j
    simp only [lowerMaskAt, testBit_extensionBelow, appendDownUp_old_old]
  · intro i
    simp only [lowerMaskAt, testBit_extensionBelow, appendDownUp_last_old]
  · intro j
    simp only [lowerMaskAt, testBit_extensionBelow, appendDownUp_old_last]
  · simp only [lowerMaskAt, testBit_extensionBelow, appendDownUp_last_last]

theorem elementaryFromMasks_eq (seed : Rows) (mark : Fin 12) (below above : Nat) :
    Fin34Arithmetic.elementaryFromMasks
      (Fin34Arithmetic.upperMasks 12 seed) (Fin34Arithmetic.lowerMasks 12 seed) mark below above =
      Fin34Arithmetic.elementaryAccept 12 seed mark below above := by
  let desc : DownUpDescriptor := ⟨below, above⟩
  have upper := extendUpperMasks (n := 12) seed desc
  have lower := extendLowerMasks (n := 12) seed desc
  have exactMark := arithmeticElementaryAccept_eq seed mark desc
  simp only [desc] at upper lower exactMark
  rw [exactMark]
  simp only [Fin34Arithmetic.elementaryFromMasks, upper, lower,
    arithmeticWeak_eq, arithmeticBeat_eq, arithmeticMask_eq, fullMask]

theorem cachedResidualPairs_eq (seed : Rows) (mark : Fin 12) :
    Fin34Arithmetic.cachedResidualPairs seed mark = Fin34Arithmetic.residualPairs seed mark := by
  simp only [Fin34Arithmetic.cachedResidualPairs, Fin34Arithmetic.residualPairs, elementaryFromMasks_eq]

#print axioms elementaryFromMasks_eq
#print axioms cachedResidualPairs_eq

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
