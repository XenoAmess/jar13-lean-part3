module

public import FiniteTopologyR490NoBeat426TwelveChoices

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem first426TwelveThen31Then31 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 6) 3
      (((first426StartingState.add 12).add 28).add 28) (fun rest => first426Test (12 :: 31 :: 31 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 31 :: 31 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 31 :: 31 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen31Then31


theorem first426TwelveThen31Then39 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 7) 3
      (((first426StartingState.add 12).add 28).add 36) (fun rest => first426Test (12 :: 31 :: 39 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 31 :: 39 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 31 :: 39 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen31Then39


theorem first426TwelveThen31Then43 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 8) 3
      (((first426StartingState.add 12).add 28).add 40) (fun rest => first426Test (12 :: 31 :: 43 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 31 :: 43 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 31 :: 43 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen31Then43


theorem first426TwelveThen31Then47 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 9) 3
      (((first426StartingState.add 12).add 28).add 44) (fun rest => first426Test (12 :: 31 :: 47 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 31 :: 47 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 31 :: 47 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen31Then47

end FiniteTopology.R490FloorChecks
