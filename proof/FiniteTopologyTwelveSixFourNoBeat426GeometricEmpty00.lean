module

public import FiniteTopologyTwelveSixFourCoveredPrefix

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.FourTwoSix

open WeakDeletionLevelLayouts
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix

theorem geometricEmptyPrefix013 :
    ((prefixes 4 2).toArray.extract 13 14).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 4 2).toArray.extract 13 14 = #[[0, 0, 0, 0, 3, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 0, 3, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 0, 3, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix027 :
    ((prefixes 4 2).toArray.extract 27 28).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 4 2).toArray.extract 27 28 = #[[0, 0, 0, 0, 5, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 0, 5, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 0, 5, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix041 :
    ((prefixes 4 2).toArray.extract 41 42).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 4 2).toArray.extract 41 42 = #[[0, 0, 0, 0, 6, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 0, 6, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 0, 6, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix053 :
    ((prefixes 4 2).toArray.extract 53 54).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 4 2).toArray.extract 53 54 = #[[0, 0, 0, 0, 7, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 0, 7, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 0, 7, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix067 :
    ((prefixes 4 2).toArray.extract 67 68).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 4 2).toArray.extract 67 68 = #[[0, 0, 0, 0, 9, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 0, 9, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 0, 9, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix081 :
    ((prefixes 4 2).toArray.extract 81 82).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 4 2).toArray.extract 81 82 = #[[0, 0, 0, 0, 10, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 0, 10, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 30, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 0, 10, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

#print axioms geometricEmptyPrefix013
#print axioms geometricEmptyPrefix027
#print axioms geometricEmptyPrefix041
#print axioms geometricEmptyPrefix053
#print axioms geometricEmptyPrefix067
#print axioms geometricEmptyPrefix081

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.FourTwoSix
