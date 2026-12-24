module

public import FiniteTopologyR490NoBeat426TwelveChoices

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem first426TwelveThen13Then13Then27 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 5) 2
      ((((first426StartingState.add 12).add 13).add 13).add 24) (fun rest => first426Test (12 :: 13 :: 13 :: 27 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 13 :: 13 :: 27 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 13 :: 13 :: 27 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen13Then13Then27


theorem first426TwelveThen13Then13Then31 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 6) 2
      ((((first426StartingState.add 12).add 13).add 13).add 28) (fun rest => first426Test (12 :: 13 :: 13 :: 31 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 13 :: 13 :: 31 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 13 :: 13 :: 31 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen13Then13Then31


theorem first426TwelveThen13Then13Then39 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 7) 2
      ((((first426StartingState.add 12).add 13).add 13).add 36) (fun rest => first426Test (12 :: 13 :: 13 :: 39 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 13 :: 13 :: 39 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 13 :: 13 :: 39 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen13Then13Then39


theorem first426TwelveThen13Then13Then43 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 8) 2
      ((((first426StartingState.add 12).add 13).add 13).add 40) (fun rest => first426Test (12 :: 13 :: 13 :: 43 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 13 :: 13 :: 43 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 13 :: 13 :: 43 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen13Then13Then43


theorem first426TwelveThen13Then13Then47 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 9) 2
      ((((first426StartingState.add 12).add 13).add 13).add 44) (fun rest => first426Test (12 :: 13 :: 13 :: 47 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 13 :: 13 :: 47 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 13 :: 13 :: 47 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen13Then13Then47


theorem first426TwelveThen13Then13Then51 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 10) 2
      ((((first426StartingState.add 12).add 13).add 13).add 48) (fun rest => first426Test (12 :: 13 :: 13 :: 51 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 13 :: 13 :: 51 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 13 :: 13 :: 51 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen13Then13Then51


theorem first426TwelveThen13Then13Then55 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 11) 2
      ((((first426StartingState.add 12).add 13).add 13).add 52) (fun rest => first426Test (12 :: 13 :: 13 :: 55 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 13 :: 13 :: 55 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 13 :: 13 :: 55 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen13Then13Then55


theorem first426TwelveThen13Then13Then59 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 12) 2
      ((((first426StartingState.add 12).add 13).add 13).add 56) (fun rest => first426Test (12 :: 13 :: 13 :: 59 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 13 :: 13 :: 59 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 13 :: 13 :: 59 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen13Then13Then59


theorem first426TwelveThen13Then13Then63 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 13) 2
      ((((first426StartingState.add 12).add 13).add 13).add 60) (fun rest => first426Test (12 :: 13 :: 13 :: 63 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 13 :: 13 :: 63 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 13 :: 13 :: 63 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen13Then13Then63


theorem first426TwelveThen13Then14Then14 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 2) 2
      ((((first426StartingState.add 12).add 13).add 14).add 14) (fun rest => first426Test (12 :: 13 :: 14 :: 14 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 13 :: 14 :: 14 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 13 :: 14 :: 14 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen13Then14Then14

end FiniteTopology.R490FloorChecks
