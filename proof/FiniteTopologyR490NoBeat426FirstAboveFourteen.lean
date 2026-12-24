module

public import FiniteTopologyR490NoBeat426FirstThirteen

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

private theorem first426Test_light (tops : List Nat) :
    first426Test tops =
      Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
        (Light.rowsFromLowerFast 12 (first426Base ++ tops)) := by
  unfold first426Test
  rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]

theorem first426WithOneFourteen :
    allCoverTopsSorted first426Base.length (first426UpperTail.drop 1) 3
      (((first426StartingState.add 13).add 13).add 14)
      (fun rest => first426Test (13 :: 13 :: 14 :: rest)) = true := by
  have evaluate := funext (fun rest : List Nat => first426Test_light (13 :: 13 :: 14 :: rest))
  rw [evaluate, first426UpperTail_exact, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

theorem first426WithNoFourteen :
    allCoverTopsSorted first426Base.length (first426UpperTail.drop 1) 4
      ((first426StartingState.add 13).add 13)
      (fun rest => first426Test (13 :: 13 :: rest)) = true := by
  have evaluate := funext (fun rest : List Nat => first426Test_light (13 :: 13 :: rest))
  rw [evaluate, first426UpperTail_exact, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426WithOneFourteen
#print axioms first426WithNoFourteen

end FiniteTopology.R490FloorChecks
