module

public import FiniteTopologyLSWeakDeletionDoubleSupportMixedSlices

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

private theorem scanMasks_of_allowed {options : List Nat} {count lower : Nat}
    {test : Rows → Bool}
    (checked : ∀ masks : Rows, (∀ m ∈ masks, m ∈ options) → test masks = true) :
    scanMasks options count lower test = true := by
  induction count generalizing lower test with
  | zero =>
      exact checked [] (by simp)
  | succ count ih =>
      rw [scanMasks.eq_2]
      apply List.all_eq_true.mpr
      intro first present
      apply ih
      intro later allowed
      apply checked (first :: later)
      intro m listed
      rcases List.mem_cons.mp listed with rfl | rest
      · exact (List.mem_filter.mp present).1
      · exact allowed m rest

private theorem absent_second_support {masks : Rows} {state : Nat × Nat} {label : Nat}
    (absent : ∀ m ∈ masks, m.testBit label = false)
    (before : state.2.testBit label = false) :
    ((masks.foldl addCoverage state).2).testBit label = false := by
  induction masks generalizing state with
  | nil => exact before
  | cons first later ih =>
      refine ih (fun m present => absent m (List.mem_cons_of_mem _ present)) ?_
      have firstAbsent := absent first List.mem_cons_self
      simp [addCoverage, Nat.testBit_or, Nat.testBit_and, before, firstAbsent]

/-- An omitted lower label can have no second upper support anywhere in the
original geometry scan. Each skipped family is certified at its options table. -/
theorem scanMasks_doubleSupportMixedLeaf_of_absent_label
    {initial : Rows} {count size label : Nat} {direct : Rows → Bool}
    {bank : RelabelBank} {prep : RelabelLower}
    (inRange : label < initial.length)
    (absent : (upperChoices initial).all (fun m => !m.testBit label) = true) :
    scanMasks (upperChoices initial) count 0
      (doubleSupportMixedLeaf initial.length size direct bank prep initial) = true := by
  apply scanMasks_of_allowed
  intro masks allowed
  have absentMask : ∀ m ∈ masks, m.testBit label = false := by
    intro m present
    have disallowed := List.all_eq_true.mp absent m (allowed m present)
    cases h : m.testBit label <;> simp [h] at disallowed ⊢
  have missing := absent_second_support absentMask (state := (0, 0)) (by simp)
  have needed : (2 ^ initial.length - 1).testBit label = true := by
    simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using inRange
  have noSupport : twiceCovered initial.length (masks.foldl addCoverage (0,0)) = false := by
    cases accepted : twiceCovered initial.length (masks.foldl addCoverage (0,0)) with
    | false => rfl
    | true =>
        have yes := (faceSubset_iff.mp accepted) label needed
        rw [missing] at yes
        contradiction
  simp only [doubleSupportMixedLeaf, noSupport, Bool.not_false, Bool.true_or]

#print axioms scanMasks_doubleSupportMixedLeaf_of_absent_label

end FiniteTopology.SortedLayerCatalogue
