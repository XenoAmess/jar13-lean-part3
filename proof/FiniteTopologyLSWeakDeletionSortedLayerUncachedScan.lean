module

public import FiniteTopologyLSWeakDeletionSortedLayerSupportedUpperFibre

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

private theorem emptyCache_following (options : List Nat) {lower first : Nat} (bound : lower ≤ first) :
    (options.filter fun x => decide (lower ≤ x)).filter
       (fun x => decide (first ≤ x) && compatible #[] first x) =
    options.filter (fun x => decide (first ≤ x)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  have noPair : compatible #[] first x = true := by simp [compatible]
  rw [noPair, Bool.and_true]
  by_cases selected : first ≤ x
  · simp [selected, le_trans bound selected]
  · simp [selected]

private theorem scanMasks_eq_scanFiltered_empty_aux (options : List Nat)
    (count lower : Nat) (prior : Rows) (test : Rows → Bool) :
    scanMasks options count lower (fun later => test (prior.reverse ++ later)) =
      scanFiltered #[] count (options.filter (fun x => decide (lower ≤ x))) prior test := by
  induction count generalizing lower prior with
  | zero => simp [scanMasks, scanFiltered]
  | succ count ih =>
      rw [scanMasks.eq_2, scanFiltered.eq_2]
      have branch (first : Nat) (present : first ∈ options.filter (fun x => decide (lower ≤ x))) :
          scanMasks options count first (fun later => test (prior.reverse ++ (first :: later))) =
            scanFiltered #[] count
              ((options.filter (fun x => decide (lower ≤ x))).filter
                (fun x => decide (first ≤ x) && compatible #[] first x)) (first :: prior) test := by
        have bound : lower ≤ first := of_decide_eq_true (List.mem_filter.mp present).2
        rw [emptyCache_following options bound]
        simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] using
          (ih first (first :: prior))
      apply Bool.eq_iff_iff.mpr
      constructor <;> intro checked <;> apply List.all_eq_true.mpr <;> intro first present
      · rw [← branch first present]
        exact List.all_eq_true.mp checked first present
      · rw [branch first present]
        exact List.all_eq_true.mp checked first present

/-- The old ordered mask scan uses the same choices as the support-pruned
implementation with an empty compatibility cache. -/
theorem scanMasks_eq_scanFilteredLast_empty (options : List Nat) (count : Nat) (test : Rows → Bool) :
    scanMasks options count 0 test = scanFilteredLast #[] count options [] test := by
  rw [scanFilteredLast_eq]
  simpa only [List.reverse_nil, List.nil_append, Nat.zero_le, decide_true, List.filter_true] using
    (scanMasks_eq_scanFiltered_empty_aux options count 0 [] test)

#print axioms scanMasks_eq_scanFilteredLast_empty

end FiniteTopology.SortedLayerCatalogue
