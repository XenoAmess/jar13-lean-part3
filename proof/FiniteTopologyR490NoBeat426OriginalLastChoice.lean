module

public import FiniteTopologyR490ArchivedSortedCoverGate
public import FiniteTopologyR490NoBeat12LargeTargetKeys

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

def first426Base : List Nat := [0, 0, 0, 0, 3, 3]

def first426Candidates : List (Nat × Nat) :=
  (nextMasks first426Base).map fun col => (col, immediatePredecessors first426Base col)

theorem original426FirstPrefixAddress :
    (((prefixes 4 2).toArray.extract 0 14)[0]?) = some first426Base := by
  decide +kernel

theorem original426FirstPrefixLastChoice :
    first426Candidates.drop (first426Candidates.length - 1) = [(63, 60)] := by
  decide +kernel

theorem original426FirstPrefixLastChoiceCheck :
    allCoverTopsSorted first426Base.length
      (first426Candidates.drop (first426Candidates.length - 1)) 6
      ((coverColumns first426Base first426Base).foldl CoverState.add initialCoverState)
      (fun tops => noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
        (rowsFromLowerFast 12 (first426Base ++ tops))) = true := by
  rw [original426FirstPrefixLastChoice, allCoverTopsSorted_eq]
  · decide +kernel
  · exact List.Pairwise.cons (by simp) List.Pairwise.nil

#print axioms original426FirstPrefixAddress
#print axioms original426FirstPrefixLastChoice
#print axioms original426FirstPrefixLastChoiceCheck

end FiniteTopology.R490FloorChecks
