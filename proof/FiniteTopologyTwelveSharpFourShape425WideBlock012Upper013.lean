module

public import FiniteTopologyTwelveSharpFourShape425WideBlock012Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape425WideBlock012

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem part_13_13_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 13 :: 13 :: tail)) = true := by decide +kernel

theorem part_13_13_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 13 :: 14 :: tail)) = true := by decide +kernel

theorem part_13_13_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 13 :: 15 :: tail)) = true := by decide +kernel

theorem part_13_13_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 13 :: 29 :: tail)) = true := by decide +kernel

theorem part_13_13_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 13 :: 30 :: tail)) = true := by decide +kernel

theorem part_13_13_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 13 :: 31 :: tail)) = true := by decide +kernel

theorem part_13_13_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 13 :: 47 :: tail)) = true := by decide +kernel

theorem part_13_13_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 13 :: 62 :: tail)) = true := by decide +kernel

theorem part_13_13_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 13 :: 63 :: tail)) = true := by decide +kernel

theorem part_13_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 13 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 13 ≤ t)) = [13, 14, 15, 29, 30, 31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 13 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 13 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_13_13_13, part_13_13_14, part_13_13_15, part_13_13_29, part_13_13_30, part_13_13_31, part_13_13_47, part_13_13_62, part_13_13_63]

theorem part_13_14_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 14 :: 14 :: tail)) = true := by decide +kernel

theorem part_13_14_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 14 :: 15 :: tail)) = true := by decide +kernel

theorem part_13_14_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 14 :: 29 :: tail)) = true := by decide +kernel

theorem part_13_14_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 14 :: 30 :: tail)) = true := by decide +kernel

theorem part_13_14_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 14 :: 31 :: tail)) = true := by decide +kernel

theorem part_13_14_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 14 :: 47 :: tail)) = true := by decide +kernel

theorem part_13_14_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 14 :: 62 :: tail)) = true := by decide +kernel

theorem part_13_14_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 14 :: 63 :: tail)) = true := by decide +kernel

theorem part_13_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 14 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 14 ≤ t)) = [14, 15, 29, 30, 31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 14 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 14 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_13_14_14, part_13_14_15, part_13_14_29, part_13_14_30, part_13_14_31, part_13_14_47, part_13_14_62, part_13_14_63]

theorem part_13_15_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 15 :: 15 :: tail)) = true := by decide +kernel

theorem part_13_15_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 15 :: 29 :: tail)) = true := by decide +kernel

theorem part_13_15_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 15 :: 30 :: tail)) = true := by decide +kernel

theorem part_13_15_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 15 :: 31 :: tail)) = true := by decide +kernel

theorem part_13_15_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 15 :: 47 :: tail)) = true := by decide +kernel

theorem part_13_15_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 15 :: 62 :: tail)) = true := by decide +kernel

theorem part_13_15_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 15 :: 63 :: tail)) = true := by decide +kernel

theorem part_13_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 15 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 15 ≤ t)) = [15, 29, 30, 31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 15 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 15 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_13_15_15, part_13_15_29, part_13_15_30, part_13_15_31, part_13_15_47, part_13_15_62, part_13_15_63]

theorem part_13_29_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 29 :: 29 :: tail)) = true := by decide +kernel

theorem part_13_29_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 29 :: 30 :: tail)) = true := by decide +kernel

theorem part_13_29_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 29 :: 31 :: tail)) = true := by decide +kernel

theorem part_13_29_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 29 :: 47 :: tail)) = true := by decide +kernel

theorem part_13_29_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 29 :: 62 :: tail)) = true := by decide +kernel

theorem part_13_29_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 29 :: 63 :: tail)) = true := by decide +kernel

theorem part_13_29 : scanMasks (upperChoices initial) 3 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 29 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 29 ≤ t)) = [29, 30, 31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 29 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 29 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_13_29_29, part_13_29_30, part_13_29_31, part_13_29_47, part_13_29_62, part_13_29_63]

theorem part_13_30_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 30 :: 30 :: tail)) = true := by decide +kernel

theorem part_13_30_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 30 :: 31 :: tail)) = true := by decide +kernel

theorem part_13_30_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 30 :: 47 :: tail)) = true := by decide +kernel

theorem part_13_30_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 30 :: 62 :: tail)) = true := by decide +kernel

theorem part_13_30_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 30 :: 63 :: tail)) = true := by decide +kernel

theorem part_13_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 30 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 30 ≤ t)) = [30, 31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 30 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 30 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_13_30_30, part_13_30_31, part_13_30_47, part_13_30_62, part_13_30_63]

theorem part_13_31_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 31 :: 31 :: tail)) = true := by decide +kernel

theorem part_13_31_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 31 :: 47 :: tail)) = true := by decide +kernel

theorem part_13_31_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 31 :: 62 :: tail)) = true := by decide +kernel

theorem part_13_31_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 31 :: 63 :: tail)) = true := by decide +kernel

theorem part_13_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 31 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 31 ≤ t)) = [31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 31 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 31 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_13_31_31, part_13_31_47, part_13_31_62, part_13_31_63]

theorem part_13_47_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 47 :: 47 :: tail)) = true := by decide +kernel

theorem part_13_47_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 47 :: 62 :: tail)) = true := by decide +kernel

theorem part_13_47_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 47 :: 63 :: tail)) = true := by decide +kernel

theorem part_13_47 : scanMasks (upperChoices initial) 3 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 47 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 47 ≤ t)) = [47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 47 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 47 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_13_47_47, part_13_47_62, part_13_47_63]

theorem part_13_62_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 62 :: 62 :: tail)) = true := by decide +kernel

theorem part_13_62_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 62 :: 63 :: tail)) = true := by decide +kernel

theorem part_13_62 : scanMasks (upperChoices initial) 3 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 62 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 62 ≤ t)) = [62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 62 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 62 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_13_62_62, part_13_62_63]

theorem part_13_63_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 63 :: 63 :: tail)) = true := by decide +kernel

theorem part_13_63 : scanMasks (upperChoices initial) 3 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 63 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 63 ≤ t)) = [63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 63 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 63 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_13_63_63]

theorem part_13 : scanMasks (upperChoices initial) 4 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 13 ≤ t)) = [13, 14, 15, 29, 30, 31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 13 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_13_13, part_13_14, part_13_15, part_13_29, part_13_30, part_13_31, part_13_47, part_13_62, part_13_63]

#print axioms part_13

end FiniteTopology.SortedLayerCatalogue.Shape425WideBlock012
