module

public import FiniteTopologyR490NoBeat426TwelveChoices

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem first426TwelveThen31Then51 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 10) 3
      (((first426StartingState.add 12).add 28).add 48) (fun rest => first426Test (12 :: 31 :: 51 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 31 :: 51 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 31 :: 51 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen31Then51


theorem first426TwelveThen31Then55 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 11) 3
      (((first426StartingState.add 12).add 28).add 52) (fun rest => first426Test (12 :: 31 :: 55 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 31 :: 55 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 31 :: 55 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen31Then55


theorem first426TwelveThen31Then59 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 12) 3
      (((first426StartingState.add 12).add 28).add 56) (fun rest => first426Test (12 :: 31 :: 59 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 31 :: 59 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 31 :: 59 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen31Then59


theorem first426TwelveThen31Then63 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 13) 3
      (((first426StartingState.add 12).add 28).add 60) (fun rest => first426Test (12 :: 31 :: 63 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 31 :: 63 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 31 :: 63 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen31Then63


theorem first426TwelveThen39 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 7) 4
      ((first426StartingState.add 12).add 36) (fun rest => first426Test (12 :: 39 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 39 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 39 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen39

end FiniteTopology.R490FloorChecks
