module

public import FiniteTopologyR490NoBeat426TwelveChoices

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem first426TwelveThen15Then27 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 5) 3
      (((first426StartingState.add 12).add 15).add 24) (fun rest => first426Test (12 :: 15 :: 27 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 15 :: 27 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 15 :: 27 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen15Then27


theorem first426TwelveThen15Then31 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 6) 3
      (((first426StartingState.add 12).add 15).add 28) (fun rest => first426Test (12 :: 15 :: 31 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 15 :: 31 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 15 :: 31 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen15Then31

end FiniteTopology.R490FloorChecks
