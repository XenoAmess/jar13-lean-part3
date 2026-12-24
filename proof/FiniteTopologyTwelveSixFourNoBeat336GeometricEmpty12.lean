module

public import FiniteTopologyTwelveSixFourCoveredPrefix

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix

open WeakDeletionLevelLayouts
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix

theorem geometricEmptyPrefix104 :
    ((prefixes 3 3).toArray.extract 104 105).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 104 105 = #[[0, 0, 0, 7, 3, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 7, 3, 31] = [3, 5, 6, 7, 23, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 7, 3, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix110 :
    ((prefixes 3 3).toArray.extract 110 111).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 110 111 = #[[0, 0, 0, 7, 5, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 7, 5, 31] = [3, 5, 6, 7, 23, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 7, 5, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix116 :
    ((prefixes 3 3).toArray.extract 116 117).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 116 117 = #[[0, 0, 0, 7, 6, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 7, 6, 31] = [3, 5, 6, 7, 23, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 7, 6, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix121 :
    ((prefixes 3 3).toArray.extract 121 122).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 121 122 = #[[0, 0, 0, 7, 7, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 7, 7, 31] = [3, 5, 6, 7, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 7, 7, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

#print axioms geometricEmptyPrefix104
#print axioms geometricEmptyPrefix110
#print axioms geometricEmptyPrefix116
#print axioms geometricEmptyPrefix121

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix
