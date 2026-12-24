module

public import FiniteTopologyR490ArchivedSortedCoverGate

@[expose] public section

namespace FiniteTopology.R490FloorChecks.CoverGate

/-- Check an initial segment of the available first top columns using the
archive gate on exactly the suffix allowed by each first column. -/
def firstChoiceChecks (head k : Nat) (state : CoverState) (test : List Nat → Bool) :
    Nat → List (Nat × Nat) → Bool
  | 0, _ => true
  | _+1, [] => true
  | count+1, first :: more =>
      allCoverTopsSorted head (first :: more) (k+1) (state.add first.2)
        (fun rest => test (first.1 :: rest)) &&
      firstChoiceChecks head k state test count more

theorem allCoverTopsSorted_split_first (head k count : Nat) (choices : List (Nat × Nat))
    (state : CoverState) (test : List Nat → Bool) :
    allCoverTopsSorted head choices (k+2) state test =
      (firstChoiceChecks head k state test count choices &&
       allCoverTopsSorted head (choices.drop count) (k+2) state test) := by
  induction count generalizing choices with
  | zero => simp only [firstChoiceChecks, List.drop_zero, Bool.true_and]
  | succ count ih =>
      cases choices with
      | nil => simp only [firstChoiceChecks, List.drop_nil, Bool.true_and]
      | cons first more =>
          conv_lhs => rw [allCoverTopsSorted]
          simp only [firstChoiceChecks, List.drop_succ_cons]
          rw [ih more, Bool.and_assoc]

#print axioms allCoverTopsSorted_split_first

end FiniteTopology.R490FloorChecks.CoverGate
