module

public import FiniteTopologyTwelveSixFourCoveredPrefix

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix

open WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix


theorem joinTopBranches {head k : Nat} {first : Nat × Nat}
    {more : List (Nat × Nat)} {state : CoverState} {test : List Nat → Bool}
    (take : allCoverTopsSorted head (first :: more) (k+1) (state.add first.2)
      (fun tail => test (first.1 :: tail)) = true)
    (skip : allCoverTopsSorted head more (k+2) state test = true) :
    allCoverTopsSorted head (first :: more) (k+2) state test = true := by
  rw [allCoverTopsSorted, take, skip] <;> rfl

#print axioms joinTopBranches

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix
