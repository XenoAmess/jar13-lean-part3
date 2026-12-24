module

public import FiniteTopologyR865OriginalNoBeat13OrderedMiddleFloor
import all FiniteTopologyR490ArchivedCoverGate

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat

open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts

def originalLargeOrderedChoices (m t i : Nat) : List (Nat × Nat) :=
  let base := (prefixes m t)[i]?.getD []
  (nextMasks base).map fun col => (col, immediatePredecessors base col)

def originalLargeOrderedFirstCheck (m t i : Nat) (first : Nat × Nat) : Bool :=
  let base := (prefixes m t)[i]?.getD []
  let choices := originalLargeOrderedChoices m t i
  let state := (coverColumns base base).foldl CoverState.add initialCoverState
  allCoverTops base.length (choices.filter fun y => decide (first.1 ≤ y.1))
    6 (state.add first.2) fun rest =>
      noBeatCheckFast 12 m 7 7 [] originalNoBeat13LargeTargetRows
        (rowsFromLowerFast 13 (base ++ (first.1 :: rest)))

theorem original_large_ordered_prefix_eq_first_checks (m t i : Nat) :
    prefixCheckCovered 12 m 7 7 [] originalNoBeat13LargeTargetRows ((prefixes m t)[i]?.getD []) =
      (originalLargeOrderedChoices m t i).all (originalLargeOrderedFirstCheck m t i) := rfl

def originalLargeOrderedSecondChoices (m t i : Nat) (first : Nat × Nat) : List (Nat × Nat) :=
  (originalLargeOrderedChoices m t i).filter fun y => decide (first.1 ≤ y.1)

def originalLargeOrderedSecondCheck (m t i : Nat) (first second : Nat × Nat) : Bool :=
  let base := (prefixes m t)[i]?.getD []
  let choices := originalLargeOrderedSecondChoices m t i first
  let state := (coverColumns base base).foldl CoverState.add initialCoverState
  allCoverTops base.length (choices.filter fun y => decide (second.1 ≤ y.1))
    5 ((state.add first.2).add second.2) fun rest =>
      noBeatCheckFast 12 m 7 7 [] originalNoBeat13LargeTargetRows
        (rowsFromLowerFast 13 (base ++ (first.1 :: second.1 :: rest)))

theorem original_large_ordered_first_eq_second_checks (m t i : Nat) (first : Nat × Nat) :
    originalLargeOrderedFirstCheck m t i first =
      (originalLargeOrderedSecondChoices m t i first).all
        (originalLargeOrderedSecondCheck m t i first) := rfl

def originalLargeOrderedFirstWindow (m t i start count : Nat) : Bool :=
  (((originalLargeOrderedChoices m t i).drop start).take count).all (originalLargeOrderedFirstCheck m t i)

def originalLargeOrderedSecondWindow (m t i first start count : Nat) : Bool :=
  let column := (originalLargeOrderedChoices m t i).getD first (0,0)
  (((originalLargeOrderedSecondChoices m t i column).drop start).take count).all
    (originalLargeOrderedSecondCheck m t i column)

#print axioms original_large_ordered_prefix_eq_first_checks
#print axioms original_large_ordered_first_eq_second_checks

end FiniteTopology.WeakDeletionAddSixNoBeat
