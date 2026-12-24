module

public import FiniteTopologyTwelveSixFourCoveredPrefix

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix

open WeakDeletionLevelLayouts
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix

theorem geometricEmptyPrefix007 :
    ((prefixes 3 3).toArray.extract 7 8).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 7 8 = #[[0, 0, 0, 3, 3, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 3, 3, 31] = [3, 5, 6, 7, 15, 23, 27, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 3, 3, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix014 :
    ((prefixes 3 3).toArray.extract 14 15).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 14 15 = #[[0, 0, 0, 3, 5, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 3, 5, 31] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 3, 5, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix021 :
    ((prefixes 3 3).toArray.extract 21 22).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 21 22 = #[[0, 0, 0, 3, 6, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 3, 6, 31] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 3, 6, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix027 :
    ((prefixes 3 3).toArray.extract 27 28).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 27 28 = #[[0, 0, 0, 3, 7, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 3, 7, 31] = [3, 5, 6, 7, 15, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 3, 7, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix039 :
    ((prefixes 3 3).toArray.extract 39 40).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 39 40 = #[[0, 0, 0, 5, 3, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 5, 3, 31] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 5, 3, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

theorem geometricEmptyPrefix047 :
    ((prefixes 3 3).toArray.extract 47 48).all
      (coveredPrefixAll 12 6 (fun _ => false)) = true := by
  have addressed : (prefixes 3 3).toArray.extract 47 48 = #[[0, 0, 0, 5, 5, 31]] := by
    decide +kernel
  have choices : nextMasks [0, 0, 0, 5, 5, 31] = [3, 5, 6, 7, 15, 23, 29, 31] := by decide +kernel
  rw [addressed, ← Array.all_toList]
  change [[0, 0, 0, 5, 5, 31]].all (coveredPrefixAll 12 6 (fun _ => false)) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, coveredPrefixAll, choices]
  decide +kernel

#print axioms geometricEmptyPrefix007
#print axioms geometricEmptyPrefix014
#print axioms geometricEmptyPrefix021
#print axioms geometricEmptyPrefix027
#print axioms geometricEmptyPrefix039
#print axioms geometricEmptyPrefix047

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix
