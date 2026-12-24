module

public import FiniteTopologyR490ArchivedSortedCoverGate

@[expose] public section

namespace FiniteTopology.R490FloorChecks.CoverGate

/-- Collect separately checked alternatives at the original first-choice
addresses of the sorted covering gate. -/
theorem allCoverTopsSorted_from_first_choices (head k : Nat) (choices : List (Nat × Nat))
    (state : CoverState) (test : List Nat → Bool)
    (checked : ∀ address column, choices[address]? = some column →
      allCoverTopsSorted head (choices.drop address) (k+1) (state.add column.2)
        (fun rest => test (column.1 :: rest)) = true) :
    allCoverTopsSorted head choices (k+2) state test = true := by
  induction choices with
  | nil => rw [allCoverTopsSorted]
  | cons first more ih =>
      conv_lhs => rw [allCoverTopsSorted]
      apply Bool.and_eq_true_iff.mpr
      constructor
      · simpa only [List.drop_zero] using checked 0 first rfl
      · apply ih
        intro address column identified
        have earlier : (first :: more)[address + 1]? = some column := identified
        simpa only [List.drop_succ_cons] using checked (address + 1) column earlier

#print axioms allCoverTopsSorted_from_first_choices

end FiniteTopology.R490FloorChecks.CoverGate
