module

public import FiniteTopologyTwelveSharpFourShape425WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape425WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem part_5_5_5 : scanMasks (upperChoices initial) 2 5 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 5 :: tail)) = true := by decide +kernel

theorem part_5_5_6 : scanMasks (upperChoices initial) 2 6 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 6 :: tail)) = true := by decide +kernel

theorem part_5_5_7 : scanMasks (upperChoices initial) 2 7 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 7 :: tail)) = true := by decide +kernel

theorem part_5_5_9 : scanMasks (upperChoices initial) 2 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 9 :: tail)) = true := by decide +kernel

theorem part_5_5_10 : scanMasks (upperChoices initial) 2 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 10 :: tail)) = true := by decide +kernel

theorem part_5_5_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 11 :: tail)) = true := by decide +kernel

theorem part_5_5_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 12 :: tail)) = true := by decide +kernel

theorem part_5_5_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 13 :: tail)) = true := by decide +kernel

theorem part_5_5_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 14 :: tail)) = true := by decide +kernel

theorem part_5_5_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 15 :: tail)) = true := by decide +kernel

theorem part_5_5_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 27 :: tail)) = true := by decide +kernel

theorem part_5_5_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 30 :: tail)) = true := by decide +kernel

theorem part_5_5_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 31 :: tail)) = true := by decide +kernel

theorem part_5_5_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 45 :: tail)) = true := by decide +kernel

theorem part_5_5_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 46 :: tail)) = true := by decide +kernel

theorem part_5_5_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_5_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_5_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_5 : scanMasks (upperChoices initial) 3 5 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 5 ≤ t)) = [5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 5 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_5_5, part_5_5_6, part_5_5_7, part_5_5_9, part_5_5_10, part_5_5_11, part_5_5_12, part_5_5_13, part_5_5_14, part_5_5_15, part_5_5_27, part_5_5_30, part_5_5_31, part_5_5_45, part_5_5_46, part_5_5_47, part_5_5_62, part_5_5_63]

theorem part_5_6_6 : scanMasks (upperChoices initial) 2 6 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 6 :: tail)) = true := by decide +kernel

theorem part_5_6_7 : scanMasks (upperChoices initial) 2 7 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 7 :: tail)) = true := by decide +kernel

theorem part_5_6_9 : scanMasks (upperChoices initial) 2 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 9 :: tail)) = true := by decide +kernel

theorem part_5_6_10 : scanMasks (upperChoices initial) 2 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 10 :: tail)) = true := by decide +kernel

theorem part_5_6_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 11 :: tail)) = true := by decide +kernel

theorem part_5_6_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 12 :: tail)) = true := by decide +kernel

theorem part_5_6_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 13 :: tail)) = true := by decide +kernel

theorem part_5_6_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 14 :: tail)) = true := by decide +kernel

theorem part_5_6_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 15 :: tail)) = true := by decide +kernel

theorem part_5_6_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 27 :: tail)) = true := by decide +kernel

theorem part_5_6_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 30 :: tail)) = true := by decide +kernel

theorem part_5_6_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 31 :: tail)) = true := by decide +kernel

theorem part_5_6_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 45 :: tail)) = true := by decide +kernel

theorem part_5_6_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 46 :: tail)) = true := by decide +kernel

theorem part_5_6_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_6_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_6_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_6 : scanMasks (upperChoices initial) 3 6 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 6 ≤ t)) = [6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 6 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_6_6, part_5_6_7, part_5_6_9, part_5_6_10, part_5_6_11, part_5_6_12, part_5_6_13, part_5_6_14, part_5_6_15, part_5_6_27, part_5_6_30, part_5_6_31, part_5_6_45, part_5_6_46, part_5_6_47, part_5_6_62, part_5_6_63]

theorem part_5_7_7 : scanMasks (upperChoices initial) 2 7 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 7 :: tail)) = true := by decide +kernel

theorem part_5_7_9 : scanMasks (upperChoices initial) 2 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 9 :: tail)) = true := by decide +kernel

theorem part_5_7_10 : scanMasks (upperChoices initial) 2 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 10 :: tail)) = true := by decide +kernel

theorem part_5_7_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 11 :: tail)) = true := by decide +kernel

theorem part_5_7_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 12 :: tail)) = true := by decide +kernel

theorem part_5_7_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 13 :: tail)) = true := by decide +kernel

theorem part_5_7_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 14 :: tail)) = true := by decide +kernel

theorem part_5_7_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 15 :: tail)) = true := by decide +kernel

theorem part_5_7_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 27 :: tail)) = true := by decide +kernel

theorem part_5_7_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 30 :: tail)) = true := by decide +kernel

theorem part_5_7_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 31 :: tail)) = true := by decide +kernel

theorem part_5_7_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 45 :: tail)) = true := by decide +kernel

theorem part_5_7_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 46 :: tail)) = true := by decide +kernel

theorem part_5_7_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_7_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_7_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_7 : scanMasks (upperChoices initial) 3 7 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 7 ≤ t)) = [7, 9, 10, 11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 7 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_7_7, part_5_7_9, part_5_7_10, part_5_7_11, part_5_7_12, part_5_7_13, part_5_7_14, part_5_7_15, part_5_7_27, part_5_7_30, part_5_7_31, part_5_7_45, part_5_7_46, part_5_7_47, part_5_7_62, part_5_7_63]

theorem part_5_9_9 : scanMasks (upperChoices initial) 2 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: 9 :: tail)) = true := by decide +kernel

theorem part_5_9_10 : scanMasks (upperChoices initial) 2 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: 10 :: tail)) = true := by decide +kernel

theorem part_5_9_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: 11 :: tail)) = true := by decide +kernel

theorem part_5_9_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: 12 :: tail)) = true := by decide +kernel

theorem part_5_9_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: 13 :: tail)) = true := by decide +kernel

theorem part_5_9_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: 14 :: tail)) = true := by decide +kernel

theorem part_5_9_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: 15 :: tail)) = true := by decide +kernel

theorem part_5_9_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: 27 :: tail)) = true := by decide +kernel

theorem part_5_9_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: 30 :: tail)) = true := by decide +kernel

theorem part_5_9_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: 31 :: tail)) = true := by decide +kernel

theorem part_5_9_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: 45 :: tail)) = true := by decide +kernel

theorem part_5_9_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: 46 :: tail)) = true := by decide +kernel

theorem part_5_9_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_9_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_9_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_9 : scanMasks (upperChoices initial) 3 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 9 ≤ t)) = [9, 10, 11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 9 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_9_9, part_5_9_10, part_5_9_11, part_5_9_12, part_5_9_13, part_5_9_14, part_5_9_15, part_5_9_27, part_5_9_30, part_5_9_31, part_5_9_45, part_5_9_46, part_5_9_47, part_5_9_62, part_5_9_63]

theorem part_5_10_10 : scanMasks (upperChoices initial) 2 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: 10 :: tail)) = true := by decide +kernel

theorem part_5_10_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: 11 :: tail)) = true := by decide +kernel

theorem part_5_10_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: 12 :: tail)) = true := by decide +kernel

theorem part_5_10_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: 13 :: tail)) = true := by decide +kernel

theorem part_5_10_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: 14 :: tail)) = true := by decide +kernel

theorem part_5_10_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: 15 :: tail)) = true := by decide +kernel

theorem part_5_10_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: 27 :: tail)) = true := by decide +kernel

theorem part_5_10_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: 30 :: tail)) = true := by decide +kernel

theorem part_5_10_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: 31 :: tail)) = true := by decide +kernel

theorem part_5_10_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: 45 :: tail)) = true := by decide +kernel

theorem part_5_10_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: 46 :: tail)) = true := by decide +kernel

theorem part_5_10_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_10_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_10_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_10 : scanMasks (upperChoices initial) 3 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 10 ≤ t)) = [10, 11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 10 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_10_10, part_5_10_11, part_5_10_12, part_5_10_13, part_5_10_14, part_5_10_15, part_5_10_27, part_5_10_30, part_5_10_31, part_5_10_45, part_5_10_46, part_5_10_47, part_5_10_62, part_5_10_63]

theorem part_5_11_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: 11 :: tail)) = true := by decide +kernel

theorem part_5_11_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: 12 :: tail)) = true := by decide +kernel

theorem part_5_11_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: 13 :: tail)) = true := by decide +kernel

theorem part_5_11_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: 14 :: tail)) = true := by decide +kernel

theorem part_5_11_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: 15 :: tail)) = true := by decide +kernel

theorem part_5_11_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: 27 :: tail)) = true := by decide +kernel

theorem part_5_11_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: 30 :: tail)) = true := by decide +kernel

theorem part_5_11_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: 31 :: tail)) = true := by decide +kernel

theorem part_5_11_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: 45 :: tail)) = true := by decide +kernel

theorem part_5_11_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: 46 :: tail)) = true := by decide +kernel

theorem part_5_11_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_11_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_11_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_11 : scanMasks (upperChoices initial) 3 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 11 ≤ t)) = [11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 11 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_11_11, part_5_11_12, part_5_11_13, part_5_11_14, part_5_11_15, part_5_11_27, part_5_11_30, part_5_11_31, part_5_11_45, part_5_11_46, part_5_11_47, part_5_11_62, part_5_11_63]

theorem part_5_12_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 12 :: 12 :: tail)) = true := by decide +kernel

theorem part_5_12_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 12 :: 13 :: tail)) = true := by decide +kernel

theorem part_5_12_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 12 :: 14 :: tail)) = true := by decide +kernel

theorem part_5_12_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 12 :: 15 :: tail)) = true := by decide +kernel

theorem part_5_12_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 12 :: 27 :: tail)) = true := by decide +kernel

theorem part_5_12_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 12 :: 30 :: tail)) = true := by decide +kernel

theorem part_5_12_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 12 :: 31 :: tail)) = true := by decide +kernel

theorem part_5_12_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 12 :: 45 :: tail)) = true := by decide +kernel

theorem part_5_12_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 12 :: 46 :: tail)) = true := by decide +kernel

theorem part_5_12_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 12 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_12_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 12 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_12_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 12 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_12 : scanMasks (upperChoices initial) 3 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 12 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 12 ≤ t)) = [12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 12 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 12 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_12_12, part_5_12_13, part_5_12_14, part_5_12_15, part_5_12_27, part_5_12_30, part_5_12_31, part_5_12_45, part_5_12_46, part_5_12_47, part_5_12_62, part_5_12_63]

theorem part_5_13_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 13 :: 13 :: tail)) = true := by decide +kernel

theorem part_5_13_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 13 :: 14 :: tail)) = true := by decide +kernel

theorem part_5_13_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 13 :: 15 :: tail)) = true := by decide +kernel

theorem part_5_13_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 13 :: 27 :: tail)) = true := by decide +kernel

theorem part_5_13_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 13 :: 30 :: tail)) = true := by decide +kernel

theorem part_5_13_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 13 :: 31 :: tail)) = true := by decide +kernel

theorem part_5_13_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 13 :: 45 :: tail)) = true := by decide +kernel

theorem part_5_13_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 13 :: 46 :: tail)) = true := by decide +kernel

theorem part_5_13_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 13 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_13_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 13 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_13_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 13 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 13 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 13 ≤ t)) = [13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 13 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 13 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_13_13, part_5_13_14, part_5_13_15, part_5_13_27, part_5_13_30, part_5_13_31, part_5_13_45, part_5_13_46, part_5_13_47, part_5_13_62, part_5_13_63]

theorem part_5_14_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 14 :: 14 :: tail)) = true := by decide +kernel

theorem part_5_14_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 14 :: 15 :: tail)) = true := by decide +kernel

theorem part_5_14_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 14 :: 27 :: tail)) = true := by decide +kernel

theorem part_5_14_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 14 :: 30 :: tail)) = true := by decide +kernel

theorem part_5_14_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 14 :: 31 :: tail)) = true := by decide +kernel

theorem part_5_14_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 14 :: 45 :: tail)) = true := by decide +kernel

theorem part_5_14_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 14 :: 46 :: tail)) = true := by decide +kernel

theorem part_5_14_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 14 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_14_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 14 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_14_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 14 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 14 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 14 ≤ t)) = [14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 14 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 14 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_14_14, part_5_14_15, part_5_14_27, part_5_14_30, part_5_14_31, part_5_14_45, part_5_14_46, part_5_14_47, part_5_14_62, part_5_14_63]

theorem part_5_15_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 15 :: 15 :: tail)) = true := by decide +kernel

theorem part_5_15_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 15 :: 27 :: tail)) = true := by decide +kernel

theorem part_5_15_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 15 :: 30 :: tail)) = true := by decide +kernel

theorem part_5_15_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 15 :: 31 :: tail)) = true := by decide +kernel

theorem part_5_15_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 15 :: 45 :: tail)) = true := by decide +kernel

theorem part_5_15_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 15 :: 46 :: tail)) = true := by decide +kernel

theorem part_5_15_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 15 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_15_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 15 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_15_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 15 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 15 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 15 ≤ t)) = [15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 15 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 15 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_15_15, part_5_15_27, part_5_15_30, part_5_15_31, part_5_15_45, part_5_15_46, part_5_15_47, part_5_15_62, part_5_15_63]

theorem part_5_27_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 27 :: 27 :: tail)) = true := by decide +kernel

theorem part_5_27_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 27 :: 30 :: tail)) = true := by decide +kernel

theorem part_5_27_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 27 :: 31 :: tail)) = true := by decide +kernel

theorem part_5_27_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 27 :: 45 :: tail)) = true := by decide +kernel

theorem part_5_27_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 27 :: 46 :: tail)) = true := by decide +kernel

theorem part_5_27_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 27 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_27_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 27 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_27_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 27 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_27 : scanMasks (upperChoices initial) 3 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 27 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 27 ≤ t)) = [27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 27 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 27 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_27_27, part_5_27_30, part_5_27_31, part_5_27_45, part_5_27_46, part_5_27_47, part_5_27_62, part_5_27_63]

theorem part_5_30_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 30 :: 30 :: tail)) = true := by decide +kernel

theorem part_5_30_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 30 :: 31 :: tail)) = true := by decide +kernel

theorem part_5_30_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 30 :: 45 :: tail)) = true := by decide +kernel

theorem part_5_30_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 30 :: 46 :: tail)) = true := by decide +kernel

theorem part_5_30_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 30 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_30_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 30 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_30_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 30 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 30 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 30 ≤ t)) = [30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 30 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 30 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_30_30, part_5_30_31, part_5_30_45, part_5_30_46, part_5_30_47, part_5_30_62, part_5_30_63]

theorem part_5_31_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 31 :: 31 :: tail)) = true := by decide +kernel

theorem part_5_31_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 31 :: 45 :: tail)) = true := by decide +kernel

theorem part_5_31_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 31 :: 46 :: tail)) = true := by decide +kernel

theorem part_5_31_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 31 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_31_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 31 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_31_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 31 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 31 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 31 ≤ t)) = [31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 31 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 31 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_31_31, part_5_31_45, part_5_31_46, part_5_31_47, part_5_31_62, part_5_31_63]

theorem part_5_45_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 45 :: 45 :: tail)) = true := by decide +kernel

theorem part_5_45_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 45 :: 46 :: tail)) = true := by decide +kernel

theorem part_5_45_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 45 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_45_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 45 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_45_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 45 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_45 : scanMasks (upperChoices initial) 3 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 45 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 45 ≤ t)) = [45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 45 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 45 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_45_45, part_5_45_46, part_5_45_47, part_5_45_62, part_5_45_63]

theorem part_5_46_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 46 :: 46 :: tail)) = true := by decide +kernel

theorem part_5_46_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 46 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_46_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 46 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_46_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 46 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_46 : scanMasks (upperChoices initial) 3 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 46 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 46 ≤ t)) = [46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 46 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 46 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_46_46, part_5_46_47, part_5_46_62, part_5_46_63]

theorem part_5_47_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 47 :: 47 :: tail)) = true := by decide +kernel

theorem part_5_47_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 47 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_47_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 47 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_47 : scanMasks (upperChoices initial) 3 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 47 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 47 ≤ t)) = [47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 47 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 47 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_47_47, part_5_47_62, part_5_47_63]

theorem part_5_62_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 62 :: 62 :: tail)) = true := by decide +kernel

theorem part_5_62_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 62 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_62 : scanMasks (upperChoices initial) 3 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 62 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 62 ≤ t)) = [62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 62 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 62 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_62_62, part_5_62_63]

theorem part_5_63_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 63 :: 63 :: tail)) = true := by decide +kernel

theorem part_5_63 : scanMasks (upperChoices initial) 3 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 63 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 63 ≤ t)) = [63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 63 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 63 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_63_63]

theorem part_5 : scanMasks (upperChoices initial) 4 5 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 5 ≤ t)) = [5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 5 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_5, part_5_6, part_5_7, part_5_9, part_5_10, part_5_11, part_5_12, part_5_13, part_5_14, part_5_15, part_5_27, part_5_30, part_5_31, part_5_45, part_5_46, part_5_47, part_5_62, part_5_63]

#print axioms part_5

end FiniteTopology.SortedLayerCatalogue.Shape425WideBlock015
