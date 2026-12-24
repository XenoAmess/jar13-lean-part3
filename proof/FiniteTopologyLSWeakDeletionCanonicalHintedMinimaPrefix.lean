module

public import FiniteTopologyLSWeakDeletionCanonicalMinimaFirstReplay
public import Batteries.Tactic.OpenPrivate
import all FiniteTopologyEnumerate

@[expose] public section

/-! Reuse the original minimum-prefix soundness proof for the canonical hinted replay. -/
namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure
open private row_append_prefix from FiniteTopologyEnumerate

def allNonzeroSuffix : Nat → Rows → (Rows → Bool) → Bool
  | 0, base, check => check base
  | steps + 1, base, check =>
      (List.range (2 ^ base.length)).all fun s =>
        !(s != 0 && lowerClosed base s && nonprincipalLower base s) ||
          allNonzeroSuffix steps (base ++ [s]) check

private theorem lowerEncoding_append_left {base suffix : Rows}
    (legal : LowerEncoding (base ++ suffix)) : LowerEncoding base := by
  intro i hi
  have full := legal i (by simp only [List.length_append]; omega)
  refine ⟨by simpa only [row_append_prefix hi] using full.1, ?_⟩
  intro j hj bit
  have jPrefix := Nat.lt_trans hj hi
  have rel : (row (base ++ suffix) i).testBit j = true := by
    simpa only [row_append_prefix hi] using bit
  simpa only [row_append_prefix hi, row_append_prefix jPrefix] using full.2 j hj rel

private theorem noPrincipalLower_append_left {base suffix : Rows}
    (legal : NoPrincipalLower (base ++ suffix)) : NoPrincipalLower base := by
  intro i hi j hj
  have full := legal i (by simp only [List.length_append]; omega) j hj
  simpa only [row_append_prefix hi, row_append_prefix (Nat.lt_trans hj hi)] using full

private theorem allNonzeroSuffix_sound {suffix : Rows} {base : Rows} {check : Rows → Bool}
    (legal : LowerEncoding (base ++ suffix)) (noBeat : NoPrincipalLower (base ++ suffix))
    (positive : ∀ s ∈ suffix, s ≠ 0)
    (validated : allNonzeroSuffix suffix.length base check = true) :
    check (base ++ suffix) = true := by
  induction suffix generalizing base with
  | nil => simpa [allNonzeroSuffix] using validated
  | cons s tail ih =>
      have legalAll : LowerEncoding ((base ++ [s]) ++ tail) := by
        simpa only [List.append_assoc, List.singleton_append] using legal
      have noBeatAll : NoPrincipalLower ((base ++ [s]) ++ tail) := by
        simpa only [List.append_assoc, List.singleton_append] using noBeat
      have legalStep := lowerEncoding_snoc_iff.mp (lowerEncoding_append_left legalAll)
      have beatStep := (noPrincipalLower_snoc_iff.mp (noPrincipalLower_append_left noBeatAll)).2
      have nonzero : s ≠ 0 := positive s (by simp)
      have inRange : s ∈ List.range (2 ^ base.length) := List.mem_range.mpr legalStep.2.1
      have step : allNonzeroSuffix tail.length (base ++ [s]) check = true := by
        have scan : (List.range (2 ^ base.length)).all (fun t =>
            !(t != 0 && lowerClosed base t && nonprincipalLower base t) ||
            allNonzeroSuffix tail.length (base ++ [t]) check) = true := by
          simpa only [List.length_cons, allNonzeroSuffix] using validated
        have picked := List.all_eq_true.mp scan s inRange
        simpa [nonzero, legalStep.2.2, beatStep] using picked
      have next := ih legalAll noBeatAll (fun t ht => positive t (by simp [ht])) step
      simpa only [List.append_assoc, List.singleton_append] using next

private theorem filtered_base_is_prefix {k m : Nat} {initial : Rows}
    (size : initial.length = k + m) (minimum : initialMinima k initial = true) :
    initial.take k = List.replicate k 0 ∧ ∀ s ∈ initial.drop k, s ≠ 0 := by
  have within : k ≤ initial.length := by omega
  have decoded (i : Nat) (inside : i < initial.length) : row initial i = 0 ↔ i < k := by
    unfold initialMinima at minimum
    exact of_decide_eq_true (List.all_eq_true.mp minimum i (List.mem_range.mpr inside))
  constructor
  · apply List.ext_getElem
    · simp [List.length_take, Nat.min_eq_left within]
    · intro i _ hi
      have early : i < k := by simpa using hi
      have inside := Nat.lt_of_lt_of_le early within
      have atZero := (decoded i inside).mpr early
      simpa [row, inside] using atZero
  · intro s present zero
    obtain ⟨i, hi, name⟩ := List.mem_iff_getElem.mp present
    have inside : k + i < initial.length := by
      simp only [List.length_drop] at hi
      omega
    have atZero : row initial (k+i) = 0 := by
      first
      | simpa [row, inside, zero] using name
      | simpa [row, inside, zero] using name.symm
    have impossible := (decoded (k+i) inside).mp atZero
    omega

private theorem allWithoutDownBeat_of_minimaPrefix {k m : Nat} {check : Rows → Bool}
    (validated : allNonzeroSuffix m (List.replicate k 0) check = true) :
    allWithoutDownBeat (k + m) (fun initial => !initialMinima k initial || check initial) = true := by
  rw [allWithoutDownBeat_eq]
  apply List.all_eq_true.mpr
  intro initial listed
  obtain ⟨size, legal, noBeat⟩ := mem_withoutDownBeat_iff.mp listed
  by_cases minOK : initialMinima k initial = true
  · obtain ⟨base, positive⟩ := filtered_base_is_prefix size minOK
    have joined : List.replicate k 0 ++ initial.drop k = initial := by
      rw [← base, List.take_append_drop]
    have length : (initial.drop k).length = m := by simp [size]
    have checked := allNonzeroSuffix_sound
      (check := check) (base := List.replicate k 0) (suffix := initial.drop k)
      (by simpa only [joined] using legal) (by simpa only [joined] using noBeat) positive
      (by simpa only [length] using validated)
    simpa only [minOK, Bool.not_true, Bool.false_or, joined] using checked
  · simp [Bool.eq_false_iff.mpr minOK]

/-- The accepted upper check for one lower order and one original mixed slice. -/
def canonicalHintedMinimaPrefixLeaf (k m b : Nat) (direct : Rows → Bool)
    (bank : RelabelBank) {chunks : Nat} [NeZero chunks] (within : Fin chunks)
    (initial : Rows) : Bool :=
  if mixedSliceFor initial = within ∧ canonicalLowerCheck k m initial = true then
    let cache := commonCache initial
    let prepared := prepare k m initial
    scanFilteredLast cache b (upperChoices initial) []
      (prunedMixedLeaf (k+m) (k+m+b) direct bank prepared initial)
  else true

/-- Check only lower orders with the required consecutive minimal vertices. -/
def canonicalHintedMixedMinimaPrefix (k m b : Nat) (direct : Rows → Bool)
    (representatives : Array Rows) (hints : Array RelabelHint)
    {chunks : Nat} [NeZero chunks] (within : Fin chunks) : Bool :=
  allNonzeroSuffix m (List.replicate k 0)
    (canonicalHintedMinimaPrefixLeaf k m b direct (bankFromHints representatives hints) within)

/-- Partition the same check by the first nonminimal vertex's predecessor mask. -/
def canonicalHintedMixedMinimaPrefixPart (k m b : Nat) (direct : Rows → Bool)
    (representatives : Array Rows) (hints : Array RelabelHint)
    {chunks : Nat} [NeZero chunks] (within : Fin chunks) (mask : Nat) : Bool :=
  let base := List.replicate k 0
  !(mask != 0 && lowerClosed base mask && nonprincipalLower base mask) ||
    allNonzeroSuffix m (base ++ [mask])
      (canonicalHintedMinimaPrefixLeaf k (m+1) b direct (bankFromHints representatives hints) within)

theorem canonicalHintedMixedMinimaPrefix_of_parts (k m b : Nat) (direct : Rows → Bool)
    (representatives : Array Rows) (hints : Array RelabelHint)
    {chunks : Nat} [NeZero chunks] (within : Fin chunks)
    (checked : ∀ mask ∈ List.range (2^k),
      canonicalHintedMixedMinimaPrefixPart k m b direct representatives hints within mask = true) :
    canonicalHintedMixedMinimaPrefix k (m+1) b direct representatives hints within = true := by
  unfold canonicalHintedMixedMinimaPrefix
  simp only [allNonzeroSuffix, List.length_replicate]
  exact List.all_eq_true.mpr checked

/-- Transport the prefix check to the original slice obligation. -/
theorem canonicalHintedSlice_of_minimaPrefix (k m b : Nat) (direct : Rows → Bool)
    (representatives : Array Rows) (hints : Array RelabelHint)
    {chunks : Nat} [NeZero chunks] (within : Fin chunks)
    (legal : representatives.all (orderCheckFast (k + m + b)) = true)
    (validated : canonicalHintedMixedMinimaPrefix k m b direct representatives hints within = true) :
    canonicalHintedPrunedMixedSupportReplaySlice k m b direct representatives hints within = true := by
  rw [← canonicalHintedPrunedMixedSupportReplaySliceMinimaFirst_eq]
  unfold canonicalHintedPrunedMixedSupportReplaySliceMinimaFirst
  refine Bool.and_eq_true_iff.mpr ⟨legal, ?_⟩
  unfold canonicalHintedMixedMinimaPrefix canonicalHintedMinimaPrefixLeaf at validated
  have previous := allWithoutDownBeat_of_minimaPrefix validated
  rw [allWithoutDownBeat_eq] at previous ⊢
  apply List.all_eq_true.mpr
  intro initial listed
  have accepted := List.all_eq_true.mp previous initial listed
  by_cases mins : initialMinima k initial = true
  · simpa only [mins, true_and, Bool.not_true, Bool.false_or] using accepted
  · simp [mins]

#print axioms canonicalHintedMixedMinimaPrefix_of_parts
#print axioms canonicalHintedSlice_of_minimaPrefix

end FiniteTopology.SortedLayerCatalogue
