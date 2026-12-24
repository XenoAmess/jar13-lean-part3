module

public import FiniteTopologyR490NoBeat426TwelveChoices

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem first426TwelveThen15Then39 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 7) 3
      (((first426StartingState.add 12).add 15).add 36) (fun rest => first426Test (12 :: 15 :: 39 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 15 :: 39 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 15 :: 39 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen15Then39


theorem first426TwelveThen15Then43 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 8) 3
      (((first426StartingState.add 12).add 15).add 40) (fun rest => first426Test (12 :: 15 :: 43 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 15 :: 43 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 15 :: 43 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen15Then43


theorem first426TwelveThen15Then47 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 9) 3
      (((first426StartingState.add 12).add 15).add 44) (fun rest => first426Test (12 :: 15 :: 47 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 15 :: 47 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 15 :: 47 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen15Then47


theorem first426TwelveThen15Then51 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 10) 3
      (((first426StartingState.add 12).add 15).add 48) (fun rest => first426Test (12 :: 15 :: 51 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 15 :: 51 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 15 :: 51 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen15Then51


theorem first426TwelveThen15Then55 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 11) 3
      (((first426StartingState.add 12).add 15).add 52) (fun rest => first426Test (12 :: 15 :: 55 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 15 :: 55 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 15 :: 55 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen15Then55


theorem first426TwelveThen15Then59 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 12) 3
      (((first426StartingState.add 12).add 15).add 56) (fun rest => first426Test (12 :: 15 :: 59 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 15 :: 59 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 15 :: 59 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen15Then59


theorem first426TwelveThen15Then63 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 13) 3
      (((first426StartingState.add 12).add 15).add 60) (fun rest => first426Test (12 :: 15 :: 63 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 15 :: 63 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 15 :: 63 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen15Then63

end FiniteTopology.R490FloorChecks
