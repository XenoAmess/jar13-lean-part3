module

public import FiniteTopologyR490ArchivedSortedCoverGate
import all FiniteTopologyR490ArchivedCoverGate
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R490FloorChecks.CoverGate

open private allCovered_iff from FiniteTopologyR490ArchivedCoverGate

private theorem allCovered_false_of_absent_bit {head mask : Nat} (bit : Fin head)
    (absent : mask.testBit bit.val = false) : allCovered head mask = false := by
  apply Bool.eq_false_iff.mpr
  intro full
  exact Bool.false_ne_true (absent.symm.trans ((allCovered_iff head mask).mp full bit.val bit.isLt))

theorem allCoverTopsLast_true_of_missing_bit {head : Nat} (bit : Fin head)
    (remaining : Nat) {choices : List (Nat × Nat)} {state : CoverState} {test : List Nat → Bool}
    (uncovered : state.twice.testBit bit.val = false)
    (unavailable : ∀ column ∈ choices, column.2.testBit bit.val = false) :
    allCoverTopsLast head choices remaining state test = true := by
  induction remaining generalizing choices state test with
  | zero =>
      simp only [allCoverTopsLast, allCovered_false_of_absent_bit bit uncovered,
        Bool.not_false, Bool.true_or]
  | succ remaining ih =>
      cases remaining with
      | zero =>
          rw [allCoverTopsLast]
          split
          · rfl
          · apply List.all_eq_true.mpr
            intro column found
            have stillUncovered : (state.add column.2).twice.testBit bit.val = false := by
              simp only [CoverState.add, Nat.testBit_or, Nat.testBit_and, uncovered,
                unavailable column found, Bool.and_false, Bool.false_or]
            simp only [allCovered_false_of_absent_bit bit stillUncovered, Bool.not_false, Bool.true_or]
      | succ rest =>
          rw [allCoverTopsLast]
          apply List.all_eq_true.mpr
          intro column found
          have stillUncovered : (state.add column.2).twice.testBit bit.val = false := by
            simp only [CoverState.add, Nat.testBit_or, Nat.testBit_and, uncovered,
              unavailable column found, Bool.and_false, Bool.false_or]
          apply ih stillUncovered
          intro other selected
          exact unavailable other (List.mem_filter.mp selected).1

#print axioms allCoverTopsLast_true_of_missing_bit

end FiniteTopology.R490FloorChecks.CoverGate
