module

public import FiniteTopologyR490ArchivedCoverGate

@[expose] public section

namespace FiniteTopology.R490FloorChecks.CoverGate

open WeakDeletionLevelLayouts WeakDeletionMaskedBeat ObstructionStructure

set_option maxRecDepth 25000
set_option maxHeartbeats 0

/-- The last sorted column cannot affect the set of future choices. -/
def allCoverTopsLast (head : Nat) (choices : List (Nat × Nat)) :
    Nat → CoverState → (List Nat → Bool) → Bool
  | 0, state, test => !allCovered head state.twice || test []
  | 1, state, test =>
    if !allCovered head (state.once ||| state.twice) then true
    else choices.all fun last =>
      !allCovered head (state.add last.2).twice || test [last.1]
  | k + 2, state, test =>
    choices.all fun first =>
      allCoverTopsLast head (choices.filter fun y => decide (first.1 ≤ y.1))
        (k+1) (state.add first.2) (fun rest => test (first.1 :: rest))

theorem allCoverTopsLast_eq (head : Nat) (choices : List (Nat × Nat))
    (k : Nat) (state : CoverState) (test : List Nat → Bool) :
    allCoverTopsLast head choices k state test = allCoverTops head choices k state test := by
  induction k generalizing choices state test with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simp [allCoverTopsLast, allCoverTops]
    | succ k => simp [allCoverTopsLast, allCoverTops, ih]

def prefixCheckCoveredLast (n m k a : Nat) (sources targets : List Rows) (base : List Nat) : Bool :=
  let candidates := (nextMasks base).map fun col => (col, immediatePredecessors base col)
  let state := (coverColumns base base).foldl CoverState.add initialCoverState
  allCoverTopsLast base.length candidates k state fun tops =>
    noBeatCheckFast n m k a sources targets (rowsFromLowerFast (n+1) (base ++ tops))

theorem prefixCheckCoveredLast_eq (n m k a : Nat) (sources targets : List Rows) (base : List Nat) :
    prefixCheckCoveredLast n m k a sources targets base = prefixCheckCovered n m k a sources targets base := by
  simp only [prefixCheckCoveredLast, prefixCheckCovered, allCoverTopsLast_eq]

#print axioms allCoverTopsLast_eq
#print axioms prefixCheckCoveredLast_eq

end FiniteTopology.R490FloorChecks.CoverGate
