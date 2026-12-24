module

public import FiniteTopologyLSWeakDeletionSortedLayerHintedLast
public import FiniteTopologyObstructionCoverage
public import FiniteTopologyLSWeakDeletionSortedLayerPrunedTight

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

def missingUpperSupport (width present : Nat) : Nat :=
  let full := 2^width - 1
  full ^^^ (full &&& present)

private theorem testBit_missingUpperSupport {width present i : Nat} :
    (missingUpperSupport width present).testBit i = true ↔
      i < width ∧ present.testBit i = false := by
  simp only [missingUpperSupport, Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one]
  by_cases h : i < width <;> cases bit : present.testBit i <;> simp [h, bit]

private theorem seen_of_twice_add {acc : Nat × Nat}
    (consistent : ∀ i, acc.2.testBit i = true → acc.1.testBit i = true) (mask : Nat) :
    ∀ i, (addCoverage acc mask).2.testBit i = true →
      (addCoverage acc mask).1.testBit i = true := by
  intro i good
  simp only [addCoverage, Nat.testBit_or, Nat.testBit_and] at good ⊢
  rcases Bool.or_eq_true_iff.mp good with old | pair
  · exact Bool.or_eq_true_iff.mpr (Or.inl (consistent i old))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mp pair).2)

private theorem seen_of_twice_fold {acc : Nat × Nat}
    (consistent : ∀ i, acc.2.testBit i = true → acc.1.testBit i = true) (masks : Rows) :
    ∀ i, (masks.foldl addCoverage acc).2.testBit i = true →
      (masks.foldl addCoverage acc).1.testBit i = true := by
  induction masks generalizing acc with
  | nil => exact consistent
  | cons mask masks ih => exact ih (seen_of_twice_add consistent mask)

private theorem supportedUpperLastTwo_necessary {width c d : Nat} {before : Nat × Nat}
    (consistent : ∀ i, before.2.testBit i = true → before.1.testBit i = true)
    (accepted : twiceCovered width (addCoverage (addCoverage before c) d) = true) :
    faceSubset (missingUpperSupport width before.1) c = true ∧
      faceSubset (missingUpperSupport width before.1) d = true ∧
      faceSubset (missingUpperSupport width (addCoverage before c).2) d = true := by
  have finalBit (i : Nat) (within : i < width) :
      (addCoverage (addCoverage before c) d).2.testBit i = true := by
    apply (faceSubset_iff.mp accepted) i
    simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using within
  have both (i : Nat) (missing : (missingUpperSupport width before.1).testBit i = true) :
      c.testBit i = true ∧ d.testBit i = true := by
    obtain ⟨within, unseen⟩ := testBit_missingUpperSupport.mp missing
    have onceAtMost : before.2.testBit i = false := by
      cases old : before.2.testBit i with
      | false => rfl
      | true =>
        have impossible := consistent i old
        rw [unseen] at impossible
        contradiction
    have final := finalBit i within
    simp only [addCoverage, Nat.testBit_or, Nat.testBit_and, unseen, onceAtMost,
      Bool.false_or, Bool.false_and] at final
    exact Bool.and_eq_true_iff.mp final
  refine ⟨faceSubset_iff.mpr (fun i h => (both i h).1),
    faceSubset_iff.mpr (fun i h => (both i h).2), faceSubset_iff.mpr ?_⟩
  intro i missing
  obtain ⟨within, short⟩ := testBit_missingUpperSupport.mp missing
  have complete := finalBit i within
  change ((addCoverage before c).2 ||| ((addCoverage before c).1 &&& d)).testBit i = true at complete
  rw [Nat.testBit_or, Nat.testBit_and, short, Bool.false_or] at complete
  exact (Bool.and_eq_true_iff.mp complete).2

/-- Before the final two masks, every unused lower point must occur in both
remaining supports. After choosing the penultimate mask, the last mask must
contain every point that still lacks its second occurrence. -/
def scanSupportedUpperLastTwo (width : Nat) (cache : Array Bool) (options : List Nat)
    (earlier : Rows) (test : Rows → Bool) : Bool :=
  let state := earlier.foldl addCoverage (0,0)
  let absent := missingUpperSupport width state.1
  let viable := options.filter fun mask => faceSubset absent mask
  viable.all fun penultimate =>
    let short := missingUpperSupport width (addCoverage state penultimate).2
    (viable.filter fun last =>
      decide (penultimate ≤ last) && compatible cache penultimate last && faceSubset short last).all
      fun last => test (earlier ++ [penultimate,last])

theorem scanFilteredLast_two_of_supported {width : Nat} {cache : Array Bool}
    {options : List Nat} {earlier : Rows} {test : Rows → Bool}
    (checked : scanSupportedUpperLastTwo width cache options earlier test = true)
    (skip : ∀ c d, twiceCovered width ((earlier ++ [c,d]).foldl addCoverage (0,0)) = false →
      test (earlier ++ [c,d]) = true) :
    scanFilteredLast cache 2 options earlier.reverse test = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro c cIn
  rw [scanFilteredLast.eq_2]
  apply List.all_eq_true.mpr
  intro d dIn
  have sorted := (List.mem_filter.mp dIn).2
  have present := (List.mem_filter.mp dIn).1
  simp only [List.reverse_cons, List.reverse_reverse, List.append_assoc, List.cons_append, List.nil_append]
  cases covered : twiceCovered width ((earlier ++ [c,d]).foldl addCoverage (0,0)) with
  | false => exact skip c d covered
  | true =>
    have consistent := seen_of_twice_fold (acc := (0,0)) (fun _ h => h) earlier
    have support := supportedUpperLastTwo_necessary (width := width) (c := c) (d := d) consistent
      (by simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using covered)
    let state := earlier.foldl addCoverage (0,0)
    let viable := options.filter fun mask => faceSubset (missingUpperSupport width state.1) mask
    let passes (c d : Nat) : Bool :=
      decide (c ≤ d) && compatible cache c d &&
        faceSubset (missingUpperSupport width (addCoverage state c).2) d
    change viable.all (fun c => (viable.filter (passes c)).all
      (fun d => test (earlier ++ [c,d]))) = true at checked
    have thirdIn : c ∈ viable := List.mem_filter.mpr ⟨cIn,support.1⟩
    have fourthViable : d ∈ viable := List.mem_filter.mpr ⟨present,support.2.1⟩
    have fourthIn : d ∈ viable.filter (passes c) :=
      List.mem_filter.mpr ⟨fourthViable, Bool.and_eq_true_iff.mpr ⟨sorted,support.2.2⟩⟩
    exact List.all_eq_true.mp (List.all_eq_true.mp checked c thirdIn) d fourthIn

#print axioms scanFilteredLast_two_of_supported

end FiniteTopology.SortedLayerCatalogue
