module

public import FiniteTopologyTwelveSixFourCoveredPrefix

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.FourTwoSix

open WeakDeletionLevelLayouts
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix

theorem geometricEmptyPrefix093 :
    ((prefixes 4 2).toArray.extract 93 94).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 4 2).toArray.extract 93 94 = #[[0, 0, 0, 0, 11, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 0, 11, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 0, 11, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix107 :
    ((prefixes 4 2).toArray.extract 107 108).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 4 2).toArray.extract 107 108 = #[[0, 0, 0, 0, 12, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 0, 12, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 0, 12, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix119 :
    ((prefixes 4 2).toArray.extract 119 120).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 4 2).toArray.extract 119 120 = #[[0, 0, 0, 0, 13, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 0, 13, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 0, 13, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix131 :
    ((prefixes 4 2).toArray.extract 131 132).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 4 2).toArray.extract 131 132 = #[[0, 0, 0, 0, 14, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 0, 14, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 0, 14, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

#print axioms geometricEmptyPrefix093
#print axioms geometricEmptyPrefix107
#print axioms geometricEmptyPrefix119
#print axioms geometricEmptyPrefix131

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.FourTwoSix
