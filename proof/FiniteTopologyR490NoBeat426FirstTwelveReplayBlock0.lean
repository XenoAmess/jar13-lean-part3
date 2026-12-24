module

public import FiniteTopologyR490NoBeat426TwelveChoices

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem first426TwelveThen12Then12Then12 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 0) 2
      ((((first426StartingState.add 12).add 12).add 12).add 12) (fun rest => first426Test (12 :: 12 :: 12 :: 12 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 12 :: 12 :: 12 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 12 :: 12 :: 12 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen12Then12Then12


theorem first426TwelveThen12Then12Then13 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 1) 2
      ((((first426StartingState.add 12).add 12).add 12).add 13) (fun rest => first426Test (12 :: 12 :: 12 :: 13 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 12 :: 12 :: 13 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 12 :: 12 :: 13 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen12Then12Then13


theorem first426TwelveThen12Then12Then14 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 2) 2
      ((((first426StartingState.add 12).add 12).add 12).add 14) (fun rest => first426Test (12 :: 12 :: 12 :: 14 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 12 :: 12 :: 14 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 12 :: 12 :: 14 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen12Then12Then14

end FiniteTopology.R490FloorChecks
