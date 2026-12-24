module

public import FiniteTopologySharpRise435GeometryPartition

@[expose] public section

namespace FiniteTopology

/-- Apply a label permutation to the bits of one successor mask. -/
def pullRelabelledMask (mask : Nat) : List Nat → Nat
  | [] => 0
  | first :: rest =>
    ((pullRelabelledMask mask rest) <<< 1) ||| if mask.testBit first then 1 else 0

theorem testBit_pullRelabelledMask (mask : Nat) (labels : List Nat) (j : Nat) :
    (pullRelabelledMask mask labels).testBit j =
      ((labels[j]?).map (mask.testBit ·)).getD false := by
  induction labels generalizing j with
  | nil => simp [pullRelabelledMask]
  | cons first rest ih =>
    cases j with
    | zero =>
      cases bit : mask.testBit first <;>
        simp [pullRelabelledMask, bit]
    | succ j =>
      have upperOne : (1 : Nat).testBit (j + 1) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow' j)
      cases bit : mask.testBit first <;>
        simp [pullRelabelledMask, bit, ih, Nat.testBit_or, Nat.testBit_shiftLeft, upperOne]

def maskRelabelComparisons (n : Nat) (source target : Rows) (labels : Array Nat) : Bool :=
  let src := source.toArray
  let dst := target.toArray
  let p := labels.toList
  let bound := 2 ^ n
  replayArrayAll (replayRange n) fun i =>
    let s := src[i]?.getD 0
    let t := dst[labels[i]?.getD n]?.getD 0
    (s % bound) == (if t == 0 then 0 else pullRelabelledMask t p)

theorem maskRelabelComparisons_iff {n : Nat} {s t : Rows} {labels : Array Nat}
    (valid : labels.size = n) :
    maskRelabelComparisons n s t labels = true ↔
      ∀ i j : Fin n, strict s i j = strict t (permutationLabel n labels i) (permutationLabel n labels j) := by
  have zeroPull (xs : List Nat) : pullRelabelledMask 0 xs = 0 := by
    induction xs with
    | nil => rfl
    | cons head rest ih => simp [pullRelabelledMask, ih]
  have pull (value : Nat) : (if value == 0 then 0 else pullRelabelledMask value labels.toList) =
      pullRelabelledMask value labels.toList := by
    by_cases zero : value = 0
    · subst value
      simp [zeroPull]
    · simp [zero]
  have labelLookup (j : Nat) (hj : j < n) :
      labels.toList[j]? = some (labels[j]'(by omega)) := by
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)]
  have test (value j : Nat) (hj : j < n) :
      (pullRelabelledMask value labels.toList).testBit j = value.testBit (labels[j]'(by omega)) := by
    rw [testBit_pullRelabelledMask, labelLookup j hj]
    rfl
  simp only [maskRelabelComparisons, replayArrayAll_eq, replayRange_eq]
  constructor
  · intro good i j
    have row := Array.all_eq_true'.mp good i.val (Array.mem_range.mpr i.isLt)
    have same := congrArg (Nat.testBit · j.val) (beq_iff_eq.mp row)
    rw [Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and, pull, test _ _ j.isLt] at same
    simpa only [strict, permutationLabel, List.getElem?_toArray,
      Array.getElem?_eq_getElem (show j.val < labels.size by omega), Option.getD_some] using same
  · intro agrees
    apply Array.all_eq_true'.mpr
    intro i mi
    have hi := Array.mem_range.mp mi
    apply beq_iff_eq.mpr
    rw [pull]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < n
    · rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, test _ _ hj]
      simpa only [strict, permutationLabel, List.getElem?_toArray,
        Array.getElem?_eq_getElem (show j < labels.size by omega), Option.getD_some] using
        agrees ⟨i, hi⟩ ⟨j, hj⟩
    · have beyond : labels.toList[j]? = none := List.getElem?_eq_none (by simp; omega)
      simp only [Nat.testBit_mod_two_pow, decide_eq_false_iff_not.mpr hj, Bool.false_and, testBit_pullRelabelledMask, beyond,
        Option.map_none, Option.getD_none]

/-- Compare the same equality of strict relations, one successor mask at a
time, after checking the bounds and injectivity of the labels. -/
def rowRelabelingCheckByMasks435 (n : Nat) (source target : Rows) (labels : Array Nat) : Bool :=
  (labels.size == n) && (decide labels.toList.Nodup &&
    (replayArrayAll labels (fun label => decide (label < n)) &&
      maskRelabelComparisons n source target labels))

theorem rowRelabelingCheckByMasks435_eq (n : Nat) (source target : Rows) (labels : Array Nat) :
    rowRelabelingCheckByMasks435 n source target labels =
      rowRelabelingCheck n source target labels := by
  apply Bool.eq_iff_iff.mpr
  simp only [rowRelabelingCheckByMasks435, rowRelabelingCheck, replayArrayAll_eq, Bool.and_eq_true,
    List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_const]
  constructor
  · rintro ⟨size, unique, bounded, compared⟩
    exact ⟨size, unique, bounded, (maskRelabelComparisons_iff size).mp compared⟩
  · rintro ⟨size, unique, bounded, compared⟩
    exact ⟨size, unique, bounded, (maskRelabelComparisons_iff size).mpr compared⟩

#print axioms rowRelabelingCheckByMasks435_eq

end FiniteTopology


namespace FiniteTopology.SortedLayerCatalogue

def matchPreparedByMasks (n : Nat) (bank : RelabelBank) (lower : RelabelLower)
    (upper above : Rows) : Bool :=
  match relabelTransition n bank lower upper with
  | none => false
  | some candidate =>
    match bank.target? candidate.representative with
    | none => false
    | some row => rowRelabelingCheckByMasks435 n above row candidate.permutation

theorem matchPreparedByMasks_eq (n : Nat) (bank : RelabelBank) (lower : RelabelLower)
    (upper above : Rows) :
    matchPreparedByMasks n bank lower upper above = matchPrepared n bank lower upper above := by

  cases selected : relabelTransition n bank lower upper with
  | none => simp [matchPreparedByMasks, matchPrepared, selected]
  | some candidate =>
    cases found : bank.target? candidate.representative <;>
      simp [matchPreparedByMasks, matchPrepared, selected, found, rowRelabelingCheckByMasks435_eq,
        rowRelabelingCheckFast_eq]

def doubleSupportLeafByMasks (width n : Nat) (bank : RelabelBank) (prepared : RelabelLower)
    (initial upper : Rows) : Bool :=
  let covered := twiceCovered width (upper.foldl addCoverage (0, 0))
  !covered ||
    let above := transposeRows (initial ++ upper)
    !(noPrincipalUpper n above) || matchPreparedByMasks n bank prepared upper above

theorem doubleSupportLeafByMasks_eq (width n : Nat) (bank : RelabelBank) (prepared : RelabelLower)
    (initial upper : Rows) :
    doubleSupportLeafByMasks width n bank prepared initial upper =
      doubleSupportLeaf width n bank prepared initial upper := by
  simp only [doubleSupportLeafByMasks, doubleSupportLeaf, matchPreparedByMasks_eq]

def filteredBlockTailCheckByMasks (k m b tail : Nat) (bank : RelabelBank)
    (initial : Rows) (cache : Array Bool) (state : FilteredScanState) : Bool :=
  scanFiltered cache tail state.available state.reversePrefix
    (doubleSupportLeafByMasks (k + m) (k + m + b) bank (prepare k m initial) initial)

theorem filteredBlockTailCheck_from_masks {k m b tail : Nat} {bank : RelabelBank}
    {initial : Rows} {cache : Array Bool} {state : FilteredScanState}
    (exactCache : commonCache initial = cache)
    (checked : filteredBlockTailCheckByMasks k m b tail bank initial cache state = true) :
    filteredBlockTailCheck k m b tail bank initial state = true := by

  have leafEquality :
      doubleSupportLeafByMasks (k + m) (k + m + b) bank (prepare k m initial) initial =
        doubleSupportLeaf (k + m) (k + m + b) bank (prepare k m initial) initial :=
    funext (doubleSupportLeafByMasks_eq (k + m) (k + m + b) bank (prepare k m initial) initial)
  simpa only [filteredBlockTailCheck, filteredBlockTailCheckByMasks, exactCache,
    leafEquality] using checked

#print axioms filteredBlockTailCheck_from_masks

end FiniteTopology.SortedLayerCatalogue
