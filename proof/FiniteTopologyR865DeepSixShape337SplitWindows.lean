module

public import FiniteTopologyR865DeepSixShape337ActualSource
public import FiniteTopologyR865OriginalNoBeat13OrderedTopSubtrees

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold.Shape337

open WeakDeletionAddSixNoBeat WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate

set_option maxHeartbeats 0
set_option maxRecDepth 30000

def stateCheck (i : Nat) (state : OriginalOrderedTopState) (remaining : Nat) : Bool :=
  let base := (prefixes 3 3)[i]?.getD []
  allCoverTops base.length state.available remaining state.covered fun rest =>
    noBeatFloorCheckFast 12 3 7 6 4 (sourceAliases.map OriginalRelabel.raw)
      (targetAliases.map OriginalRelabel.raw) (rowsFromLowerFast 13 (base ++ (state.labels ++ rest)))

def subtreeCheck (i : Nat) (path : List (Nat × Nat)) (remaining : Nat) : Bool :=
  stateCheck i (originalLargeTopStateAfter 3 3 i path) remaining

/-- The original first-column split preserves the floor-four predicate,
including the ordinary-six mark-support condition. -/
theorem checkOrderedPrefix_eq_subtree (i : Nat) : checkOrderedPrefix i = subtreeCheck i [] 7 := by
  let base := (prefixes 3 3)[i]?.getD []
  let caps := (nextMasks base).map fun col => (col, immediatePredecessors base col)
  have ascending : caps.Pairwise (fun x y => x.1 < y.1) :=
    (List.pairwise_lt_range.filter _).map _ (fun _ _ h => h)
  unfold checkOrderedPrefix prefixCheckFloorWithCoverGate
  rw [allCoverTopsSorted_eq _ _ _ _ _ ascending, allCoverTopsLast_eq]
  simp only [subtreeCheck, stateCheck, originalLargeTopStateAfter, List.foldl_nil,
    originalLargeTopInitial, originalLargeOrderedChoices, List.nil_append, caps, base, Nat.reduceAdd]

theorem subtreeCheck_step {i k : Nat} {path : List (Nat × Nat)} (positive : 0 < k) :
    subtreeCheck i path (k+1) =
      (originalLargeTopStateAfter 3 3 i path).available.all
        (fun col => subtreeCheck i (path ++ [col]) k) := by
  have kNotZero : (k == 0) = false := by simp [Nat.ne_of_gt positive]
  simp only [subtreeCheck, stateCheck, allCoverTops, kNotZero,
    Bool.false_and, Bool.false_eq_true, ite_false, originalLargeTopStateAfter, List.foldl_append, List.foldl_cons,
    List.foldl_nil, OriginalOrderedTopState.add, List.append_assoc, List.singleton_append]

#print axioms checkOrderedPrefix_eq_subtree
#print axioms subtreeCheck_step

end FiniteTopology.R865DeepSixThreshold.Shape337
