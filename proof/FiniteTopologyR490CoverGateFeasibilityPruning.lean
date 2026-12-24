module

public import FiniteTopologyR490CoverGateDegreePruning
public import FiniteTopologyR490CoverGateMissingBit

@[expose] public section

namespace FiniteTopology.R490FloorChecks.CoverGate

def unreachableCoverBit (head : Nat) (choices : List (Nat × Nat)) (state : CoverState) : Bool :=
  (List.finRange head).any fun bit =>
    !state.twice.testBit bit.val && !(choices.any fun col => col.2.testBit bit.val)

private theorem allCoverTopsLast_of_unreachable
    {head : Nat} {choices : List (Nat × Nat)} {state : CoverState} {test : List Nat → Bool}
    (remaining : Nat) (unreachable : unreachableCoverBit head choices state = true) :
    allCoverTopsLast head choices remaining state test = true := by
  obtain ⟨bit, _, rejected⟩ := List.any_eq_true.mp unreachable
  obtain ⟨notYet, unavailable⟩ := Bool.and_eq_true_iff.mp rejected
  apply allCoverTopsLast_true_of_missing_bit bit remaining
  · simpa only [Bool.not_eq_true'] using notYet
  · intro row found
    apply Bool.eq_false_iff.mpr
    intro yes
    have occurs : (choices.any fun col => col.2.testBit bit.val) = true :=
      List.any_eq_true.mpr ⟨row, found, yes⟩
    simp only [occurs, Bool.not_true, Bool.false_eq_true] at unavailable

/-- Skip a branch as soon as an original cover coordinate cannot be reached
by any of its remaining columns. Keep the degree cutoff on all other branches. -/
def noBeatFeasibilityPruned (head n m k a : Nat) (sources targets : List Light.Rows) :
    Nat → List Nat → List (Nat × Nat) → CoverState → Bool
  | 0, selected, choices, state =>
      noBeatPruned head n m k a sources targets 0 selected choices state
  | 1, selected, choices, state =>
      if unreachableCoverBit head choices state then true
      else noBeatPruned head n m k a sources targets 1 selected choices state
  | rest+2, selected, choices, state =>
      if unreachableCoverBit head choices state ||
          minimaDegreeImpossible m (rest+2) selected (choices.map Prod.fst) then true
      else choices.all fun first =>
        noBeatFeasibilityPruned head n m k a sources targets (rest+1) (selected ++ [first.1])
          (choices.filter (fun col => decide (first.1 ≤ col.1))) (state.add first.2)

theorem allCoverTopsLast_of_feasibilityPruned {head n m k a : Nat}
    {sources targets : List Light.Rows} (remaining : Nat)
    {selected : List Nat} {choices : List (Nat × Nat)} {state : CoverState}
    (minima : m ≤ n+1) (width : selected.length + remaining = n+1)
    (checked : noBeatFeasibilityPruned head n m k a sources targets remaining selected choices state = true) :
    allCoverTopsLast head choices remaining state
      (fun rest => Light.noBeatCheckFast n m k a sources targets
        (Light.rowsFromLowerFast (n+1) (selected ++ rest))) = true := by
  induction remaining generalizing selected choices state with
  | zero => exact allCoverTopsLast_of_noBeatPruned 0 minima width checked
  | succ remaining ih =>
      by_cases unavailable : unreachableCoverBit head choices state = true
      · exact allCoverTopsLast_of_unreachable (remaining+1) unavailable
      · cases remaining with
        | zero =>
            have ready : noBeatPruned head n m k a sources targets 1 selected choices state = true := by
              simpa only [noBeatFeasibilityPruned, unavailable, Bool.false_eq_true, ite_false] using checked
            exact allCoverTopsLast_of_noBeatPruned 1 minima width ready
        | succ rest =>
            by_cases impossible : minimaDegreeImpossible m (rest+2) selected (choices.map Prod.fst) = true
            · have ready : noBeatPruned head n m k a sources targets (rest+2) selected choices state = true := by
                simp only [noBeatPruned, impossible, ite_true]
              exact allCoverTopsLast_of_noBeatPruned (rest+2) minima width ready
            · have children :
                  (choices.all fun first =>
                    noBeatFeasibilityPruned head n m k a sources targets (rest+1) (selected ++ [first.1])
                      (choices.filter (fun col => decide (first.1 ≤ col.1))) (state.add first.2)) = true := by
                simpa only [noBeatFeasibilityPruned, unavailable, impossible, Bool.false_or,
                  Bool.false_eq_true, ite_false] using checked
              rw [allCoverTopsLast]
              apply List.all_eq_true.mpr
              intro first found
              have childWidth : (selected ++ [first.1]).length + (rest+1) = n+1 := by
                simp only [List.length_append, List.length_cons, List.length_nil] at *
                omega
              have child := ih childWidth (List.all_eq_true.mp children first found)
              simpa only [List.append_assoc, List.singleton_append] using child

theorem originalAllCoverTopsSorted_of_feasibilityPruned {head n m k a : Nat}
    {sources targets : List Light.Rows} (remaining : Nat)
    {selected : List Nat} {choices : List (Nat × Nat)} {state : CoverState}
    (minima : m ≤ n+1) (width : selected.length + remaining = n+1)
    (sorted : choices.Pairwise fun x y => x.1 < y.1)
    (checked : noBeatFeasibilityPruned head n m k a sources targets remaining selected choices state = true) :
    allCoverTopsSorted head choices remaining state
      (fun rest => noBeatCheckFast n m k a sources targets
        (rowsFromLowerFast (n+1) (selected ++ rest))) = true := by
  have evaluate :
      (fun rest => noBeatCheckFast n m k a sources targets
        (rowsFromLowerFast (n+1) (selected ++ rest))) =
        (fun rest => Light.noBeatCheckFast n m k a sources targets
          (Light.rowsFromLowerFast (n+1) (selected ++ rest))) := by
    funext rest
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, allCoverTopsSorted_eq _ _ _ _ _ sorted]
  exact allCoverTopsLast_of_feasibilityPruned remaining minima width checked

#print axioms allCoverTopsLast_of_feasibilityPruned
#print axioms originalAllCoverTopsSorted_of_feasibilityPruned

end FiniteTopology.R490FloorChecks.CoverGate
