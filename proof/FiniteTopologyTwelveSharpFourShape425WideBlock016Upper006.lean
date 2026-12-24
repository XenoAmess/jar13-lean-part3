module

public import FiniteTopologyTwelveSharpFourShape425WideBlock016Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape425WideBlock016

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem part_6_6_6 : scanMasks (upperChoices initial) 2 6 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 6 :: tail)) = true := by decide +kernel

theorem part_6_6_7 : scanMasks (upperChoices initial) 2 7 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 7 :: tail)) = true := by decide +kernel

theorem part_6_6_9 : scanMasks (upperChoices initial) 2 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 9 :: tail)) = true := by decide +kernel

theorem part_6_6_10 : scanMasks (upperChoices initial) 2 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 10 :: tail)) = true := by decide +kernel

theorem part_6_6_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 11 :: tail)) = true := by decide +kernel

theorem part_6_6_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 12 :: tail)) = true := by decide +kernel

theorem part_6_6_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 13 :: tail)) = true := by decide +kernel

theorem part_6_6_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 14 :: tail)) = true := by decide +kernel

theorem part_6_6_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 15 :: tail)) = true := by decide +kernel

theorem part_6_6_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 29 :: tail)) = true := by decide +kernel

theorem part_6_6_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 30 :: tail)) = true := by decide +kernel

theorem part_6_6_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 31 :: tail)) = true := by decide +kernel

theorem part_6_6_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 45 :: tail)) = true := by decide +kernel

theorem part_6_6_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 46 :: tail)) = true := by decide +kernel

theorem part_6_6_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 47 :: tail)) = true := by decide +kernel

theorem part_6_6_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_6_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_6_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_6_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_6 : scanMasks (upperChoices initial) 3 6 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 6 ≤ t)) = [6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 6 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_6_6, part_6_6_7, part_6_6_9, part_6_6_10, part_6_6_11, part_6_6_12, part_6_6_13, part_6_6_14, part_6_6_15, part_6_6_29, part_6_6_30, part_6_6_31, part_6_6_45, part_6_6_46, part_6_6_47, part_6_6_60, part_6_6_61, part_6_6_62, part_6_6_63]

theorem part_6_7_7 : scanMasks (upperChoices initial) 2 7 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 7 :: tail)) = true := by decide +kernel

theorem part_6_7_9 : scanMasks (upperChoices initial) 2 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 9 :: tail)) = true := by decide +kernel

theorem part_6_7_10 : scanMasks (upperChoices initial) 2 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 10 :: tail)) = true := by decide +kernel

theorem part_6_7_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 11 :: tail)) = true := by decide +kernel

theorem part_6_7_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 12 :: tail)) = true := by decide +kernel

theorem part_6_7_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 13 :: tail)) = true := by decide +kernel

theorem part_6_7_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 14 :: tail)) = true := by decide +kernel

theorem part_6_7_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 15 :: tail)) = true := by decide +kernel

theorem part_6_7_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 29 :: tail)) = true := by decide +kernel

theorem part_6_7_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 30 :: tail)) = true := by decide +kernel

theorem part_6_7_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 31 :: tail)) = true := by decide +kernel

theorem part_6_7_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 45 :: tail)) = true := by decide +kernel

theorem part_6_7_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 46 :: tail)) = true := by decide +kernel

theorem part_6_7_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 47 :: tail)) = true := by decide +kernel

theorem part_6_7_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_7_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_7_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_7_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_7 : scanMasks (upperChoices initial) 3 7 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 7 ≤ t)) = [7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 7 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_7_7, part_6_7_9, part_6_7_10, part_6_7_11, part_6_7_12, part_6_7_13, part_6_7_14, part_6_7_15, part_6_7_29, part_6_7_30, part_6_7_31, part_6_7_45, part_6_7_46, part_6_7_47, part_6_7_60, part_6_7_61, part_6_7_62, part_6_7_63]

theorem part_6_9_9 : scanMasks (upperChoices initial) 2 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 9 :: tail)) = true := by decide +kernel

theorem part_6_9_10 : scanMasks (upperChoices initial) 2 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 10 :: tail)) = true := by decide +kernel

theorem part_6_9_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 11 :: tail)) = true := by decide +kernel

theorem part_6_9_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 12 :: tail)) = true := by decide +kernel

theorem part_6_9_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 13 :: tail)) = true := by decide +kernel

theorem part_6_9_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 14 :: tail)) = true := by decide +kernel

theorem part_6_9_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 15 :: tail)) = true := by decide +kernel

theorem part_6_9_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 29 :: tail)) = true := by decide +kernel

theorem part_6_9_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 30 :: tail)) = true := by decide +kernel

theorem part_6_9_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 31 :: tail)) = true := by decide +kernel

theorem part_6_9_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 45 :: tail)) = true := by decide +kernel

theorem part_6_9_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 46 :: tail)) = true := by decide +kernel

theorem part_6_9_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 47 :: tail)) = true := by decide +kernel

theorem part_6_9_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_9_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_9_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_9_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_9 : scanMasks (upperChoices initial) 3 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 9 ≤ t)) = [9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 9 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_9_9, part_6_9_10, part_6_9_11, part_6_9_12, part_6_9_13, part_6_9_14, part_6_9_15, part_6_9_29, part_6_9_30, part_6_9_31, part_6_9_45, part_6_9_46, part_6_9_47, part_6_9_60, part_6_9_61, part_6_9_62, part_6_9_63]

theorem part_6_10_10 : scanMasks (upperChoices initial) 2 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 10 :: tail)) = true := by decide +kernel

theorem part_6_10_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 11 :: tail)) = true := by decide +kernel

theorem part_6_10_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 12 :: tail)) = true := by decide +kernel

theorem part_6_10_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 13 :: tail)) = true := by decide +kernel

theorem part_6_10_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 14 :: tail)) = true := by decide +kernel

theorem part_6_10_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 15 :: tail)) = true := by decide +kernel

theorem part_6_10_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 29 :: tail)) = true := by decide +kernel

theorem part_6_10_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 30 :: tail)) = true := by decide +kernel

theorem part_6_10_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 31 :: tail)) = true := by decide +kernel

theorem part_6_10_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 45 :: tail)) = true := by decide +kernel

theorem part_6_10_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 46 :: tail)) = true := by decide +kernel

theorem part_6_10_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 47 :: tail)) = true := by decide +kernel

theorem part_6_10_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_10_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_10_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_10_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_10 : scanMasks (upperChoices initial) 3 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 10 ≤ t)) = [10, 11, 12, 13, 14, 15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 10 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_10_10, part_6_10_11, part_6_10_12, part_6_10_13, part_6_10_14, part_6_10_15, part_6_10_29, part_6_10_30, part_6_10_31, part_6_10_45, part_6_10_46, part_6_10_47, part_6_10_60, part_6_10_61, part_6_10_62, part_6_10_63]

theorem part_6_11_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: 11 :: tail)) = true := by decide +kernel

theorem part_6_11_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: 12 :: tail)) = true := by decide +kernel

theorem part_6_11_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: 13 :: tail)) = true := by decide +kernel

theorem part_6_11_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: 14 :: tail)) = true := by decide +kernel

theorem part_6_11_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: 15 :: tail)) = true := by decide +kernel

theorem part_6_11_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: 29 :: tail)) = true := by decide +kernel

theorem part_6_11_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: 30 :: tail)) = true := by decide +kernel

theorem part_6_11_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: 31 :: tail)) = true := by decide +kernel

theorem part_6_11_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: 45 :: tail)) = true := by decide +kernel

theorem part_6_11_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: 46 :: tail)) = true := by decide +kernel

theorem part_6_11_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: 47 :: tail)) = true := by decide +kernel

theorem part_6_11_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_11_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_11_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_11_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_11 : scanMasks (upperChoices initial) 3 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 11 ≤ t)) = [11, 12, 13, 14, 15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 11 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_11_11, part_6_11_12, part_6_11_13, part_6_11_14, part_6_11_15, part_6_11_29, part_6_11_30, part_6_11_31, part_6_11_45, part_6_11_46, part_6_11_47, part_6_11_60, part_6_11_61, part_6_11_62, part_6_11_63]

theorem part_6_12_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: 12 :: tail)) = true := by decide +kernel

theorem part_6_12_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: 13 :: tail)) = true := by decide +kernel

theorem part_6_12_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: 14 :: tail)) = true := by decide +kernel

theorem part_6_12_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: 15 :: tail)) = true := by decide +kernel

theorem part_6_12_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: 29 :: tail)) = true := by decide +kernel

theorem part_6_12_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: 30 :: tail)) = true := by decide +kernel

theorem part_6_12_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: 31 :: tail)) = true := by decide +kernel

theorem part_6_12_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: 45 :: tail)) = true := by decide +kernel

theorem part_6_12_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: 46 :: tail)) = true := by decide +kernel

theorem part_6_12_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: 47 :: tail)) = true := by decide +kernel

theorem part_6_12_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_12_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_12_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_12_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_12 : scanMasks (upperChoices initial) 3 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 12 ≤ t)) = [12, 13, 14, 15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 12 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_12_12, part_6_12_13, part_6_12_14, part_6_12_15, part_6_12_29, part_6_12_30, part_6_12_31, part_6_12_45, part_6_12_46, part_6_12_47, part_6_12_60, part_6_12_61, part_6_12_62, part_6_12_63]

theorem part_6_13_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: 13 :: tail)) = true := by decide +kernel

theorem part_6_13_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: 14 :: tail)) = true := by decide +kernel

theorem part_6_13_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: 15 :: tail)) = true := by decide +kernel

theorem part_6_13_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: 29 :: tail)) = true := by decide +kernel

theorem part_6_13_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: 30 :: tail)) = true := by decide +kernel

theorem part_6_13_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: 31 :: tail)) = true := by decide +kernel

theorem part_6_13_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: 45 :: tail)) = true := by decide +kernel

theorem part_6_13_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: 46 :: tail)) = true := by decide +kernel

theorem part_6_13_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: 47 :: tail)) = true := by decide +kernel

theorem part_6_13_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_13_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_13_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_13_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 13 ≤ t)) = [13, 14, 15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 13 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_13_13, part_6_13_14, part_6_13_15, part_6_13_29, part_6_13_30, part_6_13_31, part_6_13_45, part_6_13_46, part_6_13_47, part_6_13_60, part_6_13_61, part_6_13_62, part_6_13_63]

theorem part_6_14_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 14 :: 14 :: tail)) = true := by decide +kernel

theorem part_6_14_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 14 :: 15 :: tail)) = true := by decide +kernel

theorem part_6_14_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 14 :: 29 :: tail)) = true := by decide +kernel

theorem part_6_14_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 14 :: 30 :: tail)) = true := by decide +kernel

theorem part_6_14_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 14 :: 31 :: tail)) = true := by decide +kernel

theorem part_6_14_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 14 :: 45 :: tail)) = true := by decide +kernel

theorem part_6_14_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 14 :: 46 :: tail)) = true := by decide +kernel

theorem part_6_14_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 14 :: 47 :: tail)) = true := by decide +kernel

theorem part_6_14_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 14 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_14_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 14 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_14_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 14 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_14_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 14 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 14 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 14 ≤ t)) = [14, 15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 14 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 14 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_14_14, part_6_14_15, part_6_14_29, part_6_14_30, part_6_14_31, part_6_14_45, part_6_14_46, part_6_14_47, part_6_14_60, part_6_14_61, part_6_14_62, part_6_14_63]

theorem part_6_15_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 15 :: 15 :: tail)) = true := by decide +kernel

theorem part_6_15_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 15 :: 29 :: tail)) = true := by decide +kernel

theorem part_6_15_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 15 :: 30 :: tail)) = true := by decide +kernel

theorem part_6_15_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 15 :: 31 :: tail)) = true := by decide +kernel

theorem part_6_15_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 15 :: 45 :: tail)) = true := by decide +kernel

theorem part_6_15_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 15 :: 46 :: tail)) = true := by decide +kernel

theorem part_6_15_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 15 :: 47 :: tail)) = true := by decide +kernel

theorem part_6_15_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 15 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_15_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 15 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_15_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 15 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_15_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 15 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 15 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 15 ≤ t)) = [15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 15 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 15 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_15_15, part_6_15_29, part_6_15_30, part_6_15_31, part_6_15_45, part_6_15_46, part_6_15_47, part_6_15_60, part_6_15_61, part_6_15_62, part_6_15_63]

theorem part_6_29_29 : scanMasks (upperChoices initial) 2 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 29 :: 29 :: tail)) = true := by decide +kernel

theorem part_6_29_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 29 :: 30 :: tail)) = true := by decide +kernel

theorem part_6_29_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 29 :: 31 :: tail)) = true := by decide +kernel

theorem part_6_29_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 29 :: 45 :: tail)) = true := by decide +kernel

theorem part_6_29_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 29 :: 46 :: tail)) = true := by decide +kernel

theorem part_6_29_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 29 :: 47 :: tail)) = true := by decide +kernel

theorem part_6_29_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 29 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_29_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 29 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_29_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 29 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_29_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 29 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_29 : scanMasks (upperChoices initial) 3 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 29 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 29 ≤ t)) = [29, 30, 31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 29 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 29 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_29_29, part_6_29_30, part_6_29_31, part_6_29_45, part_6_29_46, part_6_29_47, part_6_29_60, part_6_29_61, part_6_29_62, part_6_29_63]

theorem part_6_30_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 30 :: 30 :: tail)) = true := by decide +kernel

theorem part_6_30_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 30 :: 31 :: tail)) = true := by decide +kernel

theorem part_6_30_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 30 :: 45 :: tail)) = true := by decide +kernel

theorem part_6_30_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 30 :: 46 :: tail)) = true := by decide +kernel

theorem part_6_30_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 30 :: 47 :: tail)) = true := by decide +kernel

theorem part_6_30_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 30 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_30_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 30 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_30_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 30 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_30_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 30 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 30 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 30 ≤ t)) = [30, 31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 30 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 30 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_30_30, part_6_30_31, part_6_30_45, part_6_30_46, part_6_30_47, part_6_30_60, part_6_30_61, part_6_30_62, part_6_30_63]

theorem part_6_31_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 31 :: 31 :: tail)) = true := by decide +kernel

theorem part_6_31_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 31 :: 45 :: tail)) = true := by decide +kernel

theorem part_6_31_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 31 :: 46 :: tail)) = true := by decide +kernel

theorem part_6_31_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 31 :: 47 :: tail)) = true := by decide +kernel

theorem part_6_31_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 31 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_31_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 31 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_31_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 31 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_31_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 31 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 31 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 31 ≤ t)) = [31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 31 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 31 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_31_31, part_6_31_45, part_6_31_46, part_6_31_47, part_6_31_60, part_6_31_61, part_6_31_62, part_6_31_63]

theorem part_6_45_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 45 :: 45 :: tail)) = true := by decide +kernel

theorem part_6_45_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 45 :: 46 :: tail)) = true := by decide +kernel

theorem part_6_45_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 45 :: 47 :: tail)) = true := by decide +kernel

theorem part_6_45_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 45 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_45_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 45 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_45_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 45 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_45_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 45 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_45 : scanMasks (upperChoices initial) 3 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 45 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 45 ≤ t)) = [45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 45 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 45 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_45_45, part_6_45_46, part_6_45_47, part_6_45_60, part_6_45_61, part_6_45_62, part_6_45_63]

theorem part_6_46_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 46 :: 46 :: tail)) = true := by decide +kernel

theorem part_6_46_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 46 :: 47 :: tail)) = true := by decide +kernel

theorem part_6_46_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 46 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_46_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 46 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_46_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 46 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_46_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 46 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_46 : scanMasks (upperChoices initial) 3 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 46 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 46 ≤ t)) = [46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 46 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 46 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_46_46, part_6_46_47, part_6_46_60, part_6_46_61, part_6_46_62, part_6_46_63]

theorem part_6_47_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 47 :: 47 :: tail)) = true := by decide +kernel

theorem part_6_47_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 47 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_47_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 47 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_47_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 47 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_47_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 47 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_47 : scanMasks (upperChoices initial) 3 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 47 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 47 ≤ t)) = [47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 47 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 47 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_47_47, part_6_47_60, part_6_47_61, part_6_47_62, part_6_47_63]

theorem part_6_60_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 60 :: 60 :: tail)) = true := by decide +kernel

theorem part_6_60_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 60 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_60_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 60 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_60_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 60 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_60 : scanMasks (upperChoices initial) 3 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 60 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 60 ≤ t)) = [60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 60 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 60 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_60_60, part_6_60_61, part_6_60_62, part_6_60_63]

theorem part_6_61_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 61 :: 61 :: tail)) = true := by decide +kernel

theorem part_6_61_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 61 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_61_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 61 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_61 : scanMasks (upperChoices initial) 3 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 61 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 61 ≤ t)) = [61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 61 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 61 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_61_61, part_6_61_62, part_6_61_63]

theorem part_6_62_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 62 :: 62 :: tail)) = true := by decide +kernel

theorem part_6_62_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 62 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_62 : scanMasks (upperChoices initial) 3 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 62 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 62 ≤ t)) = [62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 62 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 62 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_62_62, part_6_62_63]

theorem part_6_63_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 63 :: 63 :: tail)) = true := by decide +kernel

theorem part_6_63 : scanMasks (upperChoices initial) 3 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 63 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 63 ≤ t)) = [63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 63 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 63 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_63_63]

theorem part_6 : scanMasks (upperChoices initial) 4 6 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 6 ≤ t)) = [6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 6 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_6, part_6_7, part_6_9, part_6_10, part_6_11, part_6_12, part_6_13, part_6_14, part_6_15, part_6_29, part_6_30, part_6_31, part_6_45, part_6_46, part_6_47, part_6_60, part_6_61, part_6_62, part_6_63]

#print axioms part_6

end FiniteTopology.SortedLayerCatalogue.Shape425WideBlock016
