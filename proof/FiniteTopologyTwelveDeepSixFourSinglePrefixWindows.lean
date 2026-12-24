module

public import FiniteTopologyTwelveSixFourCoveredPrefix

@[expose] public section

set_option maxHeartbeats 2400000
set_option maxRecDepth 25000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour

open WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open Prefix (coveredPrefixAll)

structure SourcePrefixWindow where
  chosen : List Nat
  state : CoverState
  choices : List (Nat × Nat)

/-- Retain each possible next sorted column with its own available suffix. -/
def sourcePrefixChildren (chosen : List Nat) (state : CoverState) :
    List (Nat × Nat) → List SourcePrefixWindow
  | [] => []
  | c :: more =>
    ⟨chosen ++ [c.1], state.add c.2, c :: more⟩ :: sourcePrefixChildren chosen state more

def SourcePrefixWindow.children (window : SourcePrefixWindow) : List SourcePrefixWindow :=
  sourcePrefixChildren window.chosen window.state window.choices

def SourcePrefixWindow.check (n : Nat) (base : Rows) (test : Rows → Bool)
    (remaining : Nat) (window : SourcePrefixWindow) : Bool :=
  allCoverTopsSorted base.length window.choices remaining window.state fun rest =>
    test (rowsFromLowerFast n (base ++ (window.chosen ++ rest)))

theorem SourcePrefixWindow.check_children (n : Nat) (base : Rows) (test : Rows → Bool)
    (remaining : Nat) (window : SourcePrefixWindow) :
    window.check n base test (remaining + 2) =
      window.children.all (SourcePrefixWindow.check n base test (remaining + 1)) := by
  obtain ⟨chosen, state, choices⟩ := window
  unfold children
  induction choices with
  | nil =>
    simp only [check, allCoverTopsSorted, sourcePrefixChildren, List.all_nil]
  | cons c more ih =>
    change
      allCoverTopsSorted base.length (c :: more) (remaining + 2) state
        (fun rest => test (rowsFromLowerFast n (base ++ (chosen ++ rest)))) =
      ((SourcePrefixWindow.mk (chosen ++ [c.1]) (state.add c.2) (c :: more) ::
        sourcePrefixChildren chosen state more).all (check n base test (remaining + 1)))
    simp only [allCoverTopsSorted, List.all_cons, check] at *
    simp only [List.append_assoc, List.singleton_append, ih]

def openingSourcePrefixWindow (base : Rows) : SourcePrefixWindow :=
  ⟨[], (coverColumns base base).foldl CoverState.add initialCoverState,
    (nextMasks base).map (fun col => (col, immediatePredecessors base col))⟩

/-- Split the six remaining columns at the first three entries. This
retains the original order and pruning state in every smaller window. -/
def sourcePrefixWindows6 (base : Rows) : List SourcePrefixWindow :=
  (((openingSourcePrefixWindow base).children).flatMap SourcePrefixWindow.children).flatMap
    SourcePrefixWindow.children

theorem coveredPrefixAll_eq_windows6 (n : Nat) (test : Rows → Bool) (base : Rows) :
    coveredPrefixAll n 6 test base =
      (sourcePrefixWindows6 base).all (SourcePrefixWindow.check n base test 3) := by
  change (openingSourcePrefixWindow base).check n base test 6 = _
  have depthFive :
      SourcePrefixWindow.check n base test 5 = (fun w =>
        w.children.all (SourcePrefixWindow.check n base test 4)) := by
    funext window
    exact SourcePrefixWindow.check_children n base test 3 window
  have depthFour :
      SourcePrefixWindow.check n base test 4 = (fun w =>
        w.children.all (SourcePrefixWindow.check n base test 3)) := by
    funext window
    exact SourcePrefixWindow.check_children n base test 2 window
  rw [SourcePrefixWindow.check_children n base test 4]
  change (openingSourcePrefixWindow base).children.all (SourcePrefixWindow.check n base test 5) = _
  simp only [sourcePrefixWindows6, List.all_flatMap, depthFive, depthFour]

#print axioms SourcePrefixWindow.check_children
#print axioms coveredPrefixAll_eq_windows6

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour
