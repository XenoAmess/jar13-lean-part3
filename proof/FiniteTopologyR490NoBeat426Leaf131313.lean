module

public import FiniteTopologyR490NoBeat426FirstThirteen

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem original426Leaf131313 :
    allCoverTopsSorted first426Base.length first426FromThirteen 3
      (((first426StartingState.add 13).add 13).add 13)
      (fun rest => first426Test (13 :: 13 :: 13 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (13 :: 13 :: 13 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ 13 :: 13 :: 13 :: rest))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromThirteen_eq, first426UpperTail_exact, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms original426Leaf131313

end FiniteTopology.R490FloorChecks
