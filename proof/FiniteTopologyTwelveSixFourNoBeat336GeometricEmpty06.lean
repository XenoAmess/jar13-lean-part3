module

public import FiniteTopologyTwelveSixFourCoveredPrefix

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix

open WeakDeletionLevelLayouts
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix

theorem geometricEmptyPrefix054 :
    ((prefixes 3 3).toArray.extract 54 55).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 54 55 = #[[0, 0, 0, 5, 6, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 5, 6, 31] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 5, 6, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix060 :
    ((prefixes 3 3).toArray.extract 60 61).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 60 61 = #[[0, 0, 0, 5, 7, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 5, 7, 31] = [3, 5, 6, 7, 15, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 5, 7, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix072 :
    ((prefixes 3 3).toArray.extract 72 73).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 72 73 = #[[0, 0, 0, 6, 3, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 6, 3, 31] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 6, 3, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix079 :
    ((prefixes 3 3).toArray.extract 79 80).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 79 80 = #[[0, 0, 0, 6, 5, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 6, 5, 31] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 6, 5, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix087 :
    ((prefixes 3 3).toArray.extract 87 88).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 87 88 = #[[0, 0, 0, 6, 6, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 6, 6, 31] = [3, 5, 6, 7, 15, 23, 30, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 6, 6, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix093 :
    ((prefixes 3 3).toArray.extract 93 94).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 93 94 = #[[0, 0, 0, 6, 7, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 6, 7, 31] = [3, 5, 6, 7, 15, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 6, 7, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

#print axioms geometricEmptyPrefix054
#print axioms geometricEmptyPrefix060
#print axioms geometricEmptyPrefix072
#print axioms geometricEmptyPrefix079
#print axioms geometricEmptyPrefix087
#print axioms geometricEmptyPrefix093

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix
