module

public import FiniteTopologyR490NoBeat426TwelveChoices

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open WeakDeletionLevelLayouts CoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem first426TwelveThen43 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 8) 4
      ((first426StartingState.add 12).add 40) (fun rest => first426Test (12 :: 43 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 43 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 43 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen43


theorem first426TwelveThen47 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 9) 4
      ((first426StartingState.add 12).add 44) (fun rest => first426Test (12 :: 47 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 47 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 47 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen47


theorem first426TwelveThen51 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 10) 4
      ((first426StartingState.add 12).add 48) (fun rest => first426Test (12 :: 51 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 51 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 51 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen51


theorem first426TwelveThen55 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 11) 4
      ((first426StartingState.add 12).add 52) (fun rest => first426Test (12 :: 55 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 55 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 55 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen55


theorem first426TwelveThen59 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 12) 4
      ((first426StartingState.add 12).add 56) (fun rest => first426Test (12 :: 59 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 59 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 59 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen59


theorem first426TwelveThen63 :
    allCoverTopsSorted first426Base.length (first426FromTwelve.drop 13) 4
      ((first426StartingState.add 12).add 60) (fun rest => first426Test (12 :: 63 :: rest)) = true := by
  have evaluate :
      (fun rest => first426Test (12 :: 63 :: rest)) =
        (fun rest => Light.noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
          (Light.rowsFromLowerFast 12 (first426Base ++ (12 :: 63 :: rest)))) := by
    funext rest
    unfold first426Test
    rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
  rw [evaluate, first426FromTwelve_keys, allCoverTopsSorted_eq]
  · decide +kernel
  · decide +kernel

#print axioms first426TwelveThen63

end FiniteTopology.R490FloorChecks
