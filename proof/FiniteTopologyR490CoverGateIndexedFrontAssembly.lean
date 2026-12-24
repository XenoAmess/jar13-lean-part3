module

public import FiniteTopologyR490CoverGatePrefixShards

@[expose] public section

namespace FiniteTopology.R490FloorChecks.CoverGate

theorem firstChoiceChecks_of_indexed (head k count : Nat) (choices : List (Nat × Nat))
    (state : CoverState) (test : List Nat → Bool)
    (checked : ∀ address < count, ∀ column, choices[address]? = some column →
      allCoverTopsSorted head (choices.drop address) (k+1) (state.add column.2)
        (fun rest => test (column.1 :: rest)) = true) :
    firstChoiceChecks head k state test count choices = true := by
  induction count generalizing choices with
  | zero => rfl
  | succ count ih =>
      cases choices with
      | nil => rfl
      | cons first more =>
          simp only [firstChoiceChecks]
          apply Bool.and_eq_true_iff.mpr
          constructor
          · simpa only [List.drop_zero] using checked 0 (Nat.zero_lt_succ count) first rfl
          · apply ih
            intro address smaller column identified
            have previous : (first :: more)[address+1]? = some column := identified
            simpa only [List.drop_succ_cons] using checked (address+1) (by omega) column previous

#print axioms firstChoiceChecks_of_indexed

end FiniteTopology.R490FloorChecks.CoverGate
