module

public import FiniteTopologyR490NoBeat426TwelveChoices

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem first426TwelveThen13Then23 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 4) 3
      (((first426StartingState.add 12).add 13).add 20) (fun rest => first426Test (12 :: 13 :: 23 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 13 :: 23 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 13 :: 23 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen13Then23

end FiniteTopology.R490FloorChecks
