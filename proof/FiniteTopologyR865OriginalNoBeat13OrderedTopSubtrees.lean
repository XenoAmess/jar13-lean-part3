module

public import FiniteTopologyR865OriginalNoBeat13OrderedTopWindows
import all FiniteTopologyR490ArchivedCoverGate

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat

open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts

structure OriginalOrderedTopState where
  labels : List Nat
  available : List (Nat × Nat)
  covered : CoverState

def OriginalOrderedTopState.add (ctx : OriginalOrderedTopState) (col : Nat × Nat) :
    OriginalOrderedTopState :=
  ⟨ctx.labels ++ [col.1], ctx.available.filter fun y => decide (col.1 ≤ y.1),
    ctx.covered.add col.2⟩

def originalLargeTopInitial (m t i : Nat) : OriginalOrderedTopState :=
  let base := (prefixes m t)[i]?.getD []
  ⟨[], originalLargeOrderedChoices m t i, (coverColumns base base).foldl CoverState.add initialCoverState⟩

def originalLargeTopStateAfter (m t i : Nat) (path : List (Nat × Nat)) :
    OriginalOrderedTopState :=
  path.foldl OriginalOrderedTopState.add (originalLargeTopInitial m t i)

def originalLargeTopStateCheck (m t i : Nat) (ctx : OriginalOrderedTopState) (k : Nat) : Bool :=
  let base := (prefixes m t)[i]?.getD []
  allCoverTops base.length ctx.available k ctx.covered fun rest =>
    noBeatCheckFast 12 m 7 7 [] originalNoBeat13LargeTargetRows
      (rowsFromLowerFast 13 (base ++ (ctx.labels ++ rest)))

def originalLargeTopSubtreeCheck (m t i : Nat) (path : List (Nat × Nat)) (k : Nat) : Bool :=
  originalLargeTopStateCheck m t i (originalLargeTopStateAfter m t i path) k

theorem original_large_top_root_eq_subtree (m t i : Nat) :
    prefixCheckCovered 12 m 7 7 [] originalNoBeat13LargeTargetRows ((prefixes m t)[i]?.getD []) =
      originalLargeTopSubtreeCheck m t i [] 7 := rfl

theorem original_large_top_subtree_step {m t i k : Nat} {path : List (Nat × Nat)}
    (positive : 0 < k) :
    originalLargeTopSubtreeCheck m t i path (k+1) =
      (originalLargeTopStateAfter m t i path).available.all
        (fun col => originalLargeTopSubtreeCheck m t i (path ++ [col]) k) := by
  have kNotZero : (k == 0) = false := by simp [Nat.ne_of_gt positive]
  simp only [originalLargeTopSubtreeCheck, originalLargeTopStateCheck, allCoverTops, kNotZero,
    Bool.false_and, Bool.false_eq_true, ite_false, originalLargeTopStateAfter, List.foldl_append, List.foldl_cons,
    List.foldl_nil, OriginalOrderedTopState.add, List.append_assoc, List.singleton_append]

#print axioms original_large_top_root_eq_subtree
#print axioms original_large_top_subtree_step

end FiniteTopology.WeakDeletionAddSixNoBeat
