module

public import ThirteenOneBeatAnchoredScanner

@[expose] public section

namespace ThirteenNoBeatLayout.OneBeatCore

open FiniteTopology WeakDeletionMaskedBeat

set_option maxHeartbeats 0

private theorem get_generated {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    (Vector.ofFn f).get i = f i :=
  Vector.getElem_ofFn (f := f) i.isLt

def appendNeighbourMasks {n : Nat} (old : Vector Nat n) (touching last : Nat) : Vector Nat (n+1) :=
  Vector.ofFn (Fin.lastCases (last % (2^n)) fun i =>
    old.get i ||| if touching.testBit i.val then 2^n else 0)

private theorem new_mask_bound {n : Nat} (side : Vector Nat n) (touching last : Nat)
    (bound : ∀ i : Fin n, side.get i < 2^n) (i : Fin (n+1)) :
    (appendNeighbourMasks side touching last).get i < 2^(n+1) := by
  rw [appendNeighbourMasks,get_generated]
  induction i using Fin.lastCases with
  | last =>
      rw [Fin.lastCases_last]
      exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  | cast i =>
      rw [Fin.lastCases_castSucc]
      apply Nat.or_lt_two_pow
      · exact (bound i).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      · split
        · exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
        · exact Nat.two_pow_pos _

private theorem masks_eq_of_finite_bits {n : Nat} (a b : Vector Nat n)
    (boundA : ∀ i : Fin n, a.get i < 2^n) (boundB : ∀ i : Fin n, b.get i < 2^n)
    (agrees : ∀ i j : Fin n, (a.get i).testBit j.val = (b.get i).testBit j.val) : a = b := by
  apply Vector.ext
  intro i hi
  let x : Fin n := ⟨i, hi⟩
  change a.get x = b.get x
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases small : j < n
  · exact agrees x ⟨j,small⟩
  · have enough := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt small)
    exact (Nat.testBit_lt_two_pow ((boundA x).trans_le enough)).trans
      (Nat.testBit_lt_two_pow ((boundB x).trans_le enough)).symm

private theorem old_new_bit {n : Nat} (v : Vector Nat n) (bound : ∀ i : Fin n, v.get i < 2^n)
    (touching last : Nat) (i : Fin n) (j : Fin (n+1)) :
    ((appendNeighbourMasks v touching last).get i.castSucc).testBit j.val =
      Fin.lastCases (touching.testBit i.val) (fun k => (v.get i).testBit k.val) j := by
  rw [appendNeighbourMasks,get_generated,Fin.lastCases_castSucc,Nat.testBit_or]
  induction j using Fin.lastCases with
  | last =>
      rw [Fin.lastCases_last]
      change ((v.get i).testBit n || (if touching.testBit i.val then 2^n else 0).testBit n) = _
      rw [Nat.testBit_lt_two_pow (bound i)]
      cases h : touching.testBit i.val <;> simp [h,Nat.testBit_two_pow]
  | cast j =>
      rw [Fin.lastCases_castSucc]
      change ((v.get i).testBit j.val || (if touching.testBit i.val then 2^n else 0).testBit j.val) = _
      cases h : touching.testBit i.val <;> simp [h,Nat.testBit_two_pow,j.isLt.ne.symm]

private theorem last_new_bit {n : Nat} (v : Vector Nat n) (touching last : Nat) (j : Fin (n+1)) :
    ((appendNeighbourMasks v touching last).get (Fin.last n)).testBit j.val =
      Fin.lastCases false (fun k => last.testBit k.val) j := by
  rw [appendNeighbourMasks,get_generated,Fin.lastCases_last,Nat.testBit_mod_two_pow]
  induction j using Fin.lastCases with
  | last => simp
  | cast k => simp [k.isLt]

theorem append_upper_masks {n : Nat} (r : Rows) (d : DownUpDescriptor) :
    appendNeighbourMasks (upperMasks n r) d.below d.above = upperMasks (n+1) (appendDownUp n r d) := by
  have maskedBound (i : Fin n) : (upperMasks n r).get i < 2^n := by
    rw [upperMasks,get_generated]
    exact extensionAbove_bound n r i.val
  apply masks_eq_of_finite_bits _ _ (new_mask_bound _ _ _ maskedBound)
  · intro i
    rw [upperMasks,get_generated]
    exact extensionAbove_bound _ _ i.val
  · intro i j
    have getEq := get_generated (fun k : Fin (n+1) => extensionAbove (n+1) (appendDownUp n r d) k) i
    change (upperMasks (n+1) (appendDownUp n r d)).get i = _ at getEq
    rw [getEq,testBit_extensionAbove]
    induction i using Fin.lastCases with
    | last =>
        rw [last_new_bit]
        induction j using Fin.lastCases with
        | last => simpa only [Fin.lastCases_last] using (appendDownUp_last_last n r d).symm
        | cast k => simpa only [Fin.lastCases_castSucc] using (appendDownUp_last_old r d k).symm
    | cast i =>
        rw [old_new_bit _ maskedBound]
        induction j using Fin.lastCases with
        | last => simpa only [Fin.lastCases_last] using (appendDownUp_old_last r d i).symm
        | cast j =>
            rw [Fin.lastCases_castSucc,upperMasks,get_generated,testBit_extensionAbove,appendDownUp_old_old]

theorem append_lower_masks {n : Nat} (r : Rows) (d : DownUpDescriptor) :
    appendNeighbourMasks (lowerMasks n r) d.above d.below = lowerMasks (n+1) (appendDownUp n r d) := by
  have maskedBound (i : Fin n) : (lowerMasks n r).get i < 2^n := by
    rw [lowerMasks,get_generated]
    exact extensionBelow_bound n r i.val
  apply masks_eq_of_finite_bits _ _ (new_mask_bound _ _ _ maskedBound)
  · intro i
    rw [lowerMasks,get_generated]
    exact extensionBelow_bound _ _ i.val
  · intro i j
    have getEq := get_generated (fun k : Fin (n+1) => extensionBelow (n+1) (appendDownUp n r d) k) i
    change (lowerMasks (n+1) (appendDownUp n r d)).get i = _ at getEq
    rw [getEq,testBit_extensionBelow]
    induction i using Fin.lastCases with
    | last =>
        rw [last_new_bit]
        induction j using Fin.lastCases with
        | last => simpa only [Fin.lastCases_last] using (appendDownUp_last_last n r d).symm
        | cast k => simpa only [Fin.lastCases_castSucc] using (appendDownUp_old_last r d k).symm
    | cast i =>
        rw [old_new_bit _ maskedBound]
        induction j using Fin.lastCases with
        | last => simpa only [Fin.lastCases_last] using (appendDownUp_last_old r d i).symm
        | cast j =>
            rw [Fin.lastCases_castSucc,lowerMasks,get_generated,testBit_extensionBelow,appendDownUp_old_old]

def anchoredCloses {n : Nat} (side : Vector Nat n) (part : Nat) : Bool :=
  (List.finRange n).all fun i => !part.testBit i || faceSubset (side.get i) part

def descriptorsAtCached {n : Nat} (upper lower : Vector Nat n) (mark : Fin n) : List DownUpDescriptor :=
  (((extensionSubmasks (upper.get mark) n).filter (anchoredCloses upper)).map
    (fun hi => ⟨lower.get mark ||| 2^mark.val, hi⟩)) ++
  (((extensionSubmasks (lower.get mark) n).filter (anchoredCloses lower)).map
    (fun lo => ⟨lo,upper.get mark ||| 2^mark.val⟩))

theorem descriptorsAtCached_eq {n : Nat} (r : Rows) (mark : Fin n) :
    descriptorsAtCached (upperMasks n r) (lowerMasks n r) mark = descriptorsAt r mark := by
  have upper : anchoredCloses (upperMasks n r) = upperMaskCheck n r := by
    funext mask
    simp only [anchoredCloses,upperMasks,get_generated,upperMaskCheck]
  have lower : anchoredCloses (lowerMasks n r) = lowerMaskCheck n r := by
    funext mask
    simp only [anchoredCloses,lowerMasks,get_generated,lowerMaskCheck]
  unfold descriptorsAtCached descriptorsAt
  rw [upper,lower]
  simp only [upperMasks,lowerMasks,get_generated,
    extensionPrincipalLower,extensionPrincipalUpper]
def cachedScannedMarkedRows (old : Rows) (mark : Fin 12) : List Rows :=
  let upper := upperMasks 12 old
  let lower := lowerMasks 12 old
  ((descriptorsAtCached upper lower mark).filter fun d =>
    let u := appendNeighbourMasks upper d.below d.above
    let l := appendNeighbourMasks lower d.above d.below
    maskedWeak u l mark.castSucc && !maskedBeat u l (fullMask 13) mark.castSucc &&
      decide (separatedBeatsAbsent (appendDownUp 12 old d) mark.castSucc)).map (appendDownUp 12 old)

theorem cachedScan_eq (old : Rows) (mark : Fin 12) :
    cachedScannedMarkedRows old mark = scannedMarkedRows old mark := by
  simp only [cachedScannedMarkedRows,scannedMarkedRows,List.filter_map, Function.comp_def,
    passesWeakAnchorFilter,append_upper_masks,append_lower_masks,descriptorsAtCached_eq]

#print axioms cachedScan_eq

end ThirteenNoBeatLayout.OneBeatCore
