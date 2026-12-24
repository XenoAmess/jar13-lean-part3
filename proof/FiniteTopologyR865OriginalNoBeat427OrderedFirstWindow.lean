module

public import FiniteTopologyR865OriginalNoBeat13OrderedMiddleFloor
import all FiniteTopologyR490ArchivedCoverGate

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat

open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts

def original427PrefixChoices (i : Nat) : List (Nat × Nat) :=
  let base := (prefixes 4 2)[i]?.getD []
  (nextMasks base).map fun col => (col, immediatePredecessors base col)

def original427PrefixFirstCheck (i : Nat) (first : Nat × Nat) : Bool :=
  let base := (prefixes 4 2)[i]?.getD []
  let choices := original427PrefixChoices i
  let state := (coverColumns base base).foldl CoverState.add initialCoverState
  allCoverTops base.length (choices.filter fun y => decide (first.1 ≤ y.1))
    6 (state.add first.2) fun rest =>
      noBeatCheckFast 12 4 7 7 [] originalNoBeat13LargeTargetRows
        (rowsFromLowerFast 13 (base ++ (first.1 :: rest)))

theorem original427_ordered_prefix_eq_first_checks (i : Nat) :
    original427OrderedPrefixCheck i =
      (original427PrefixChoices i).all (original427PrefixFirstCheck i) := rfl

def original427OrderedFirstWindow (i start count : Nat) : Bool :=
  (((original427PrefixChoices i).drop start).take count).all (original427PrefixFirstCheck i)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem original427Prefix53Choices : (original427PrefixChoices 53).length = 12 := by
  decide +kernel

theorem original427Prefix53LastFirstChoice_checked :
    original427OrderedFirstWindow 53 11 1 = true := by
  decide +kernel

#print axioms original427_ordered_prefix_eq_first_checks
#print axioms original427Prefix53Choices
#print axioms original427Prefix53LastFirstChoice_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
