module

public import FiniteTopologyTwelveSharpFourShape425WideBlock012Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape425WideBlock012

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem part_10_10_10 : scanMasks (upperChoices initial) 2 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 10 :: tail)) = true := by decide +kernel

theorem part_10_10_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 11 :: tail)) = true := by decide +kernel

theorem part_10_10_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 12 :: tail)) = true := by decide +kernel

theorem part_10_10_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 13 :: tail)) = true := by decide +kernel

theorem part_10_10_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 14 :: tail)) = true := by decide +kernel

theorem part_10_10_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 15 :: tail)) = true := by decide +kernel

theorem part_10_10_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 29 :: tail)) = true := by decide +kernel

theorem part_10_10_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_10_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_10_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_10_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_10_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_10 : scanMasks (upperChoices initial) 3 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 10 ≤ t)) = [10, 11, 12, 13, 14, 15, 29, 30, 31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 10 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_10_10, part_10_10_11, part_10_10_12, part_10_10_13, part_10_10_14, part_10_10_15, part_10_10_29, part_10_10_30, part_10_10_31, part_10_10_47, part_10_10_62, part_10_10_63]

theorem part_10_11_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 11 :: tail)) = true := by decide +kernel

theorem part_10_11_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 12 :: tail)) = true := by decide +kernel

theorem part_10_11_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 13 :: tail)) = true := by decide +kernel

theorem part_10_11_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 14 :: tail)) = true := by decide +kernel

theorem part_10_11_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 15 :: tail)) = true := by decide +kernel

theorem part_10_11_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 29 :: tail)) = true := by decide +kernel

theorem part_10_11_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_11_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_11_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_11_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_11_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_11 : scanMasks (upperChoices initial) 3 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 11 ≤ t)) = [11, 12, 13, 14, 15, 29, 30, 31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 11 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_11_11, part_10_11_12, part_10_11_13, part_10_11_14, part_10_11_15, part_10_11_29, part_10_11_30, part_10_11_31, part_10_11_47, part_10_11_62, part_10_11_63]

theorem part_10_12_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 12 :: tail)) = true := by decide +kernel

theorem part_10_12_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 13 :: tail)) = true := by decide +kernel

theorem part_10_12_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 14 :: tail)) = true := by decide +kernel

theorem part_10_12_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 15 :: tail)) = true := by decide +kernel

theorem part_10_12_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 29 :: tail)) = true := by decide +kernel

theorem part_10_12_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_12_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_12_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_12_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_12_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_12 : scanMasks (upperChoices initial) 3 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 12 ≤ t)) = [12, 13, 14, 15, 29, 30, 31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 12 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_12_12, part_10_12_13, part_10_12_14, part_10_12_15, part_10_12_29, part_10_12_30, part_10_12_31, part_10_12_47, part_10_12_62, part_10_12_63]

theorem part_10_13_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 13 :: tail)) = true := by decide +kernel

theorem part_10_13_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 14 :: tail)) = true := by decide +kernel

theorem part_10_13_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 15 :: tail)) = true := by decide +kernel

theorem part_10_13_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 29 :: tail)) = true := by decide +kernel

theorem part_10_13_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_13_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_13_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_13_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_13_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 13 ≤ t)) = [13, 14, 15, 29, 30, 31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 13 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_13_13, part_10_13_14, part_10_13_15, part_10_13_29, part_10_13_30, part_10_13_31, part_10_13_47, part_10_13_62, part_10_13_63]

theorem part_10_14_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 14 :: tail)) = true := by decide +kernel

theorem part_10_14_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 15 :: tail)) = true := by decide +kernel

theorem part_10_14_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 29 :: tail)) = true := by decide +kernel

theorem part_10_14_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_14_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_14_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_14_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_14_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 14 ≤ t)) = [14, 15, 29, 30, 31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 14 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_14_14, part_10_14_15, part_10_14_29, part_10_14_30, part_10_14_31, part_10_14_47, part_10_14_62, part_10_14_63]

theorem part_10_15_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 15 :: tail)) = true := by decide +kernel

theorem part_10_15_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 29 :: tail)) = true := by decide +kernel

theorem part_10_15_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_15_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_15_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_15_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_15_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 15 ≤ t)) = [15, 29, 30, 31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 15 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_15_15, part_10_15_29, part_10_15_30, part_10_15_31, part_10_15_47, part_10_15_62, part_10_15_63]

theorem part_10_29_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 29 :: 29 :: tail)) = true := by decide +kernel

theorem part_10_29_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 29 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_29_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 29 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_29_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 29 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_29_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 29 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_29_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 29 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_29 : scanMasks (upperChoices initial) 3 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 29 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 29 ≤ t)) = [29, 30, 31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 29 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 29 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_29_29, part_10_29_30, part_10_29_31, part_10_29_47, part_10_29_62, part_10_29_63]

theorem part_10_30_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_30_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_30_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_30_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_30_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 30 ≤ t)) = [30, 31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 30 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_30_30, part_10_30_31, part_10_30_47, part_10_30_62, part_10_30_63]

theorem part_10_31_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 31 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_31_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 31 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_31_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 31 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_31_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 31 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 31 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 31 ≤ t)) = [31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 31 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 31 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_31_31, part_10_31_47, part_10_31_62, part_10_31_63]

theorem part_10_47_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 47 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_47_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 47 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_47_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 47 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_47 : scanMasks (upperChoices initial) 3 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 47 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 47 ≤ t)) = [47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 47 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 47 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_47_47, part_10_47_62, part_10_47_63]

theorem part_10_62_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 62 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_62_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 62 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_62 : scanMasks (upperChoices initial) 3 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 62 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 62 ≤ t)) = [62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 62 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 62 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_62_62, part_10_62_63]

theorem part_10_63_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 63 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_63 : scanMasks (upperChoices initial) 3 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 63 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 63 ≤ t)) = [63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 63 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 63 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_63_63]

theorem part_10 : scanMasks (upperChoices initial) 4 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 10 ≤ t)) = [10, 11, 12, 13, 14, 15, 29, 30, 31, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 10 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_10, part_10_11, part_10_12, part_10_13, part_10_14, part_10_15, part_10_29, part_10_30, part_10_31, part_10_47, part_10_62, part_10_63]

#print axioms part_10

end FiniteTopology.SortedLayerCatalogue.Shape425WideBlock012
