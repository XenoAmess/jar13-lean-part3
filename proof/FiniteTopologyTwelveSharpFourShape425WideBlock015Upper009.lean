module

public import FiniteTopologyTwelveSharpFourShape425WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape425WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem part_9_9_9 : scanMasks (upperChoices initial) 2 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: 9 :: tail)) = true := by decide +kernel

theorem part_9_9_10 : scanMasks (upperChoices initial) 2 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: 10 :: tail)) = true := by decide +kernel

theorem part_9_9_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: 11 :: tail)) = true := by decide +kernel

theorem part_9_9_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: 12 :: tail)) = true := by decide +kernel

theorem part_9_9_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: 13 :: tail)) = true := by decide +kernel

theorem part_9_9_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: 14 :: tail)) = true := by decide +kernel

theorem part_9_9_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: 15 :: tail)) = true := by decide +kernel

theorem part_9_9_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: 27 :: tail)) = true := by decide +kernel

theorem part_9_9_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: 30 :: tail)) = true := by decide +kernel

theorem part_9_9_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: 31 :: tail)) = true := by decide +kernel

theorem part_9_9_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: 45 :: tail)) = true := by decide +kernel

theorem part_9_9_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: 46 :: tail)) = true := by decide +kernel

theorem part_9_9_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: 47 :: tail)) = true := by decide +kernel

theorem part_9_9_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: 62 :: tail)) = true := by decide +kernel

theorem part_9_9_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: 63 :: tail)) = true := by decide +kernel

theorem part_9_9 : scanMasks (upperChoices initial) 3 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 9 ≤ t)) = [9, 10, 11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 9 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_9_9, part_9_9_10, part_9_9_11, part_9_9_12, part_9_9_13, part_9_9_14, part_9_9_15, part_9_9_27, part_9_9_30, part_9_9_31, part_9_9_45, part_9_9_46, part_9_9_47, part_9_9_62, part_9_9_63]

theorem part_9_10_10 : scanMasks (upperChoices initial) 2 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: 10 :: tail)) = true := by decide +kernel

theorem part_9_10_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: 11 :: tail)) = true := by decide +kernel

theorem part_9_10_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: 12 :: tail)) = true := by decide +kernel

theorem part_9_10_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: 13 :: tail)) = true := by decide +kernel

theorem part_9_10_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: 14 :: tail)) = true := by decide +kernel

theorem part_9_10_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: 15 :: tail)) = true := by decide +kernel

theorem part_9_10_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: 27 :: tail)) = true := by decide +kernel

theorem part_9_10_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: 30 :: tail)) = true := by decide +kernel

theorem part_9_10_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: 31 :: tail)) = true := by decide +kernel

theorem part_9_10_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: 45 :: tail)) = true := by decide +kernel

theorem part_9_10_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: 46 :: tail)) = true := by decide +kernel

theorem part_9_10_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: 47 :: tail)) = true := by decide +kernel

theorem part_9_10_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: 62 :: tail)) = true := by decide +kernel

theorem part_9_10_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: 63 :: tail)) = true := by decide +kernel

theorem part_9_10 : scanMasks (upperChoices initial) 3 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 10 ≤ t)) = [10, 11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 10 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_10_10, part_9_10_11, part_9_10_12, part_9_10_13, part_9_10_14, part_9_10_15, part_9_10_27, part_9_10_30, part_9_10_31, part_9_10_45, part_9_10_46, part_9_10_47, part_9_10_62, part_9_10_63]

theorem part_9_11_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: 11 :: tail)) = true := by decide +kernel

theorem part_9_11_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: 12 :: tail)) = true := by decide +kernel

theorem part_9_11_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: 13 :: tail)) = true := by decide +kernel

theorem part_9_11_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: 14 :: tail)) = true := by decide +kernel

theorem part_9_11_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: 15 :: tail)) = true := by decide +kernel

theorem part_9_11_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: 27 :: tail)) = true := by decide +kernel

theorem part_9_11_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: 30 :: tail)) = true := by decide +kernel

theorem part_9_11_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: 31 :: tail)) = true := by decide +kernel

theorem part_9_11_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: 45 :: tail)) = true := by decide +kernel

theorem part_9_11_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: 46 :: tail)) = true := by decide +kernel

theorem part_9_11_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: 47 :: tail)) = true := by decide +kernel

theorem part_9_11_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: 62 :: tail)) = true := by decide +kernel

theorem part_9_11_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: 63 :: tail)) = true := by decide +kernel

theorem part_9_11 : scanMasks (upperChoices initial) 3 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 11 ≤ t)) = [11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 11 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_11_11, part_9_11_12, part_9_11_13, part_9_11_14, part_9_11_15, part_9_11_27, part_9_11_30, part_9_11_31, part_9_11_45, part_9_11_46, part_9_11_47, part_9_11_62, part_9_11_63]

theorem part_9_12_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 12 :: 12 :: tail)) = true := by decide +kernel

theorem part_9_12_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 12 :: 13 :: tail)) = true := by decide +kernel

theorem part_9_12_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 12 :: 14 :: tail)) = true := by decide +kernel

theorem part_9_12_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 12 :: 15 :: tail)) = true := by decide +kernel

theorem part_9_12_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 12 :: 27 :: tail)) = true := by decide +kernel

theorem part_9_12_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 12 :: 30 :: tail)) = true := by decide +kernel

theorem part_9_12_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 12 :: 31 :: tail)) = true := by decide +kernel

theorem part_9_12_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 12 :: 45 :: tail)) = true := by decide +kernel

theorem part_9_12_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 12 :: 46 :: tail)) = true := by decide +kernel

theorem part_9_12_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 12 :: 47 :: tail)) = true := by decide +kernel

theorem part_9_12_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 12 :: 62 :: tail)) = true := by decide +kernel

theorem part_9_12_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 12 :: 63 :: tail)) = true := by decide +kernel

theorem part_9_12 : scanMasks (upperChoices initial) 3 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 12 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 12 ≤ t)) = [12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 12 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 12 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_12_12, part_9_12_13, part_9_12_14, part_9_12_15, part_9_12_27, part_9_12_30, part_9_12_31, part_9_12_45, part_9_12_46, part_9_12_47, part_9_12_62, part_9_12_63]

theorem part_9_13_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 13 :: 13 :: tail)) = true := by decide +kernel

theorem part_9_13_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 13 :: 14 :: tail)) = true := by decide +kernel

theorem part_9_13_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 13 :: 15 :: tail)) = true := by decide +kernel

theorem part_9_13_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 13 :: 27 :: tail)) = true := by decide +kernel

theorem part_9_13_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 13 :: 30 :: tail)) = true := by decide +kernel

theorem part_9_13_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 13 :: 31 :: tail)) = true := by decide +kernel

theorem part_9_13_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 13 :: 45 :: tail)) = true := by decide +kernel

theorem part_9_13_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 13 :: 46 :: tail)) = true := by decide +kernel

theorem part_9_13_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 13 :: 47 :: tail)) = true := by decide +kernel

theorem part_9_13_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 13 :: 62 :: tail)) = true := by decide +kernel

theorem part_9_13_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 13 :: 63 :: tail)) = true := by decide +kernel

theorem part_9_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 13 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 13 ≤ t)) = [13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 13 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 13 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_13_13, part_9_13_14, part_9_13_15, part_9_13_27, part_9_13_30, part_9_13_31, part_9_13_45, part_9_13_46, part_9_13_47, part_9_13_62, part_9_13_63]

theorem part_9_14_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 14 :: 14 :: tail)) = true := by decide +kernel

theorem part_9_14_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 14 :: 15 :: tail)) = true := by decide +kernel

theorem part_9_14_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 14 :: 27 :: tail)) = true := by decide +kernel

theorem part_9_14_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 14 :: 30 :: tail)) = true := by decide +kernel

theorem part_9_14_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 14 :: 31 :: tail)) = true := by decide +kernel

theorem part_9_14_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 14 :: 45 :: tail)) = true := by decide +kernel

theorem part_9_14_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 14 :: 46 :: tail)) = true := by decide +kernel

theorem part_9_14_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 14 :: 47 :: tail)) = true := by decide +kernel

theorem part_9_14_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 14 :: 62 :: tail)) = true := by decide +kernel

theorem part_9_14_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 14 :: 63 :: tail)) = true := by decide +kernel

theorem part_9_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 14 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 14 ≤ t)) = [14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 14 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 14 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_14_14, part_9_14_15, part_9_14_27, part_9_14_30, part_9_14_31, part_9_14_45, part_9_14_46, part_9_14_47, part_9_14_62, part_9_14_63]

theorem part_9_15_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 15 :: 15 :: tail)) = true := by decide +kernel

theorem part_9_15_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 15 :: 27 :: tail)) = true := by decide +kernel

theorem part_9_15_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 15 :: 30 :: tail)) = true := by decide +kernel

theorem part_9_15_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 15 :: 31 :: tail)) = true := by decide +kernel

theorem part_9_15_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 15 :: 45 :: tail)) = true := by decide +kernel

theorem part_9_15_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 15 :: 46 :: tail)) = true := by decide +kernel

theorem part_9_15_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 15 :: 47 :: tail)) = true := by decide +kernel

theorem part_9_15_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 15 :: 62 :: tail)) = true := by decide +kernel

theorem part_9_15_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 15 :: 63 :: tail)) = true := by decide +kernel

theorem part_9_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 15 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 15 ≤ t)) = [15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 15 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 15 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_15_15, part_9_15_27, part_9_15_30, part_9_15_31, part_9_15_45, part_9_15_46, part_9_15_47, part_9_15_62, part_9_15_63]

theorem part_9_27_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 27 :: 27 :: tail)) = true := by decide +kernel

theorem part_9_27_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 27 :: 30 :: tail)) = true := by decide +kernel

theorem part_9_27_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 27 :: 31 :: tail)) = true := by decide +kernel

theorem part_9_27_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 27 :: 45 :: tail)) = true := by decide +kernel

theorem part_9_27_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 27 :: 46 :: tail)) = true := by decide +kernel

theorem part_9_27_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 27 :: 47 :: tail)) = true := by decide +kernel

theorem part_9_27_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 27 :: 62 :: tail)) = true := by decide +kernel

theorem part_9_27_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 27 :: 63 :: tail)) = true := by decide +kernel

theorem part_9_27 : scanMasks (upperChoices initial) 3 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 27 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 27 ≤ t)) = [27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 27 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 27 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_27_27, part_9_27_30, part_9_27_31, part_9_27_45, part_9_27_46, part_9_27_47, part_9_27_62, part_9_27_63]

theorem part_9_30_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 30 :: 30 :: tail)) = true := by decide +kernel

theorem part_9_30_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 30 :: 31 :: tail)) = true := by decide +kernel

theorem part_9_30_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 30 :: 45 :: tail)) = true := by decide +kernel

theorem part_9_30_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 30 :: 46 :: tail)) = true := by decide +kernel

theorem part_9_30_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 30 :: 47 :: tail)) = true := by decide +kernel

theorem part_9_30_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 30 :: 62 :: tail)) = true := by decide +kernel

theorem part_9_30_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 30 :: 63 :: tail)) = true := by decide +kernel

theorem part_9_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 30 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 30 ≤ t)) = [30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 30 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 30 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_30_30, part_9_30_31, part_9_30_45, part_9_30_46, part_9_30_47, part_9_30_62, part_9_30_63]

theorem part_9_31_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 31 :: 31 :: tail)) = true := by decide +kernel

theorem part_9_31_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 31 :: 45 :: tail)) = true := by decide +kernel

theorem part_9_31_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 31 :: 46 :: tail)) = true := by decide +kernel

theorem part_9_31_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 31 :: 47 :: tail)) = true := by decide +kernel

theorem part_9_31_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 31 :: 62 :: tail)) = true := by decide +kernel

theorem part_9_31_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 31 :: 63 :: tail)) = true := by decide +kernel

theorem part_9_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 31 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 31 ≤ t)) = [31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 31 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 31 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_31_31, part_9_31_45, part_9_31_46, part_9_31_47, part_9_31_62, part_9_31_63]

theorem part_9_45_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 45 :: 45 :: tail)) = true := by decide +kernel

theorem part_9_45_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 45 :: 46 :: tail)) = true := by decide +kernel

theorem part_9_45_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 45 :: 47 :: tail)) = true := by decide +kernel

theorem part_9_45_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 45 :: 62 :: tail)) = true := by decide +kernel

theorem part_9_45_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 45 :: 63 :: tail)) = true := by decide +kernel

theorem part_9_45 : scanMasks (upperChoices initial) 3 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 45 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 45 ≤ t)) = [45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 45 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 45 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_45_45, part_9_45_46, part_9_45_47, part_9_45_62, part_9_45_63]

theorem part_9_46_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 46 :: 46 :: tail)) = true := by decide +kernel

theorem part_9_46_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 46 :: 47 :: tail)) = true := by decide +kernel

theorem part_9_46_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 46 :: 62 :: tail)) = true := by decide +kernel

theorem part_9_46_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 46 :: 63 :: tail)) = true := by decide +kernel

theorem part_9_46 : scanMasks (upperChoices initial) 3 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 46 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 46 ≤ t)) = [46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 46 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 46 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_46_46, part_9_46_47, part_9_46_62, part_9_46_63]

theorem part_9_47_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 47 :: 47 :: tail)) = true := by decide +kernel

theorem part_9_47_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 47 :: 62 :: tail)) = true := by decide +kernel

theorem part_9_47_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 47 :: 63 :: tail)) = true := by decide +kernel

theorem part_9_47 : scanMasks (upperChoices initial) 3 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 47 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 47 ≤ t)) = [47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 47 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 47 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_47_47, part_9_47_62, part_9_47_63]

theorem part_9_62_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 62 :: 62 :: tail)) = true := by decide +kernel

theorem part_9_62_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 62 :: 63 :: tail)) = true := by decide +kernel

theorem part_9_62 : scanMasks (upperChoices initial) 3 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 62 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 62 ≤ t)) = [62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 62 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 62 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_62_62, part_9_62_63]

theorem part_9_63_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 63 :: 63 :: tail)) = true := by decide +kernel

theorem part_9_63 : scanMasks (upperChoices initial) 3 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 63 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 63 ≤ t)) = [63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 63 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 63 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_63_63]

theorem part_9 : scanMasks (upperChoices initial) 4 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 9 ≤ t)) = [9, 10, 11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 9 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_9, part_9_10, part_9_11, part_9_12, part_9_13, part_9_14, part_9_15, part_9_27, part_9_30, part_9_31, part_9_45, part_9_46, part_9_47, part_9_62, part_9_63]

#print axioms part_9

end FiniteTopology.SortedLayerCatalogue.Shape425WideBlock015
