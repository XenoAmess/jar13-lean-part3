module

public import FiniteTopologyTwelveSharpFourShape425WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape425WideBlock015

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

theorem part_10_10_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 27 :: tail)) = true := by decide +kernel

theorem part_10_10_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_10_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_10_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 45 :: tail)) = true := by decide +kernel

theorem part_10_10_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 46 :: tail)) = true := by decide +kernel

theorem part_10_10_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_10_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_10_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_10 : scanMasks (upperChoices initial) 3 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 10 ≤ t)) = [10, 11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 10 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_10_10, part_10_10_11, part_10_10_12, part_10_10_13, part_10_10_14, part_10_10_15, part_10_10_27, part_10_10_30, part_10_10_31, part_10_10_45, part_10_10_46, part_10_10_47, part_10_10_62, part_10_10_63]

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

theorem part_10_11_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 27 :: tail)) = true := by decide +kernel

theorem part_10_11_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_11_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_11_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 45 :: tail)) = true := by decide +kernel

theorem part_10_11_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 46 :: tail)) = true := by decide +kernel

theorem part_10_11_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_11_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_11_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_11 : scanMasks (upperChoices initial) 3 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 11 ≤ t)) = [11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 11 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_11_11, part_10_11_12, part_10_11_13, part_10_11_14, part_10_11_15, part_10_11_27, part_10_11_30, part_10_11_31, part_10_11_45, part_10_11_46, part_10_11_47, part_10_11_62, part_10_11_63]

theorem part_10_12_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 12 :: tail)) = true := by decide +kernel

theorem part_10_12_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 13 :: tail)) = true := by decide +kernel

theorem part_10_12_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 14 :: tail)) = true := by decide +kernel

theorem part_10_12_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 15 :: tail)) = true := by decide +kernel

theorem part_10_12_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 27 :: tail)) = true := by decide +kernel

theorem part_10_12_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_12_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_12_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 45 :: tail)) = true := by decide +kernel

theorem part_10_12_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 46 :: tail)) = true := by decide +kernel

theorem part_10_12_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_12_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_12_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_12 : scanMasks (upperChoices initial) 3 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 12 ≤ t)) = [12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 12 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_12_12, part_10_12_13, part_10_12_14, part_10_12_15, part_10_12_27, part_10_12_30, part_10_12_31, part_10_12_45, part_10_12_46, part_10_12_47, part_10_12_62, part_10_12_63]

theorem part_10_13_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 13 :: tail)) = true := by decide +kernel

theorem part_10_13_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 14 :: tail)) = true := by decide +kernel

theorem part_10_13_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 15 :: tail)) = true := by decide +kernel

theorem part_10_13_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 27 :: tail)) = true := by decide +kernel

theorem part_10_13_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_13_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_13_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 45 :: tail)) = true := by decide +kernel

theorem part_10_13_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 46 :: tail)) = true := by decide +kernel

theorem part_10_13_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_13_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_13_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 13 ≤ t)) = [13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 13 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_13_13, part_10_13_14, part_10_13_15, part_10_13_27, part_10_13_30, part_10_13_31, part_10_13_45, part_10_13_46, part_10_13_47, part_10_13_62, part_10_13_63]

theorem part_10_14_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 14 :: tail)) = true := by decide +kernel

theorem part_10_14_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 15 :: tail)) = true := by decide +kernel

theorem part_10_14_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 27 :: tail)) = true := by decide +kernel

theorem part_10_14_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_14_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_14_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 45 :: tail)) = true := by decide +kernel

theorem part_10_14_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 46 :: tail)) = true := by decide +kernel

theorem part_10_14_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_14_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_14_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 14 ≤ t)) = [14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 14 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_14_14, part_10_14_15, part_10_14_27, part_10_14_30, part_10_14_31, part_10_14_45, part_10_14_46, part_10_14_47, part_10_14_62, part_10_14_63]

theorem part_10_15_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 15 :: tail)) = true := by decide +kernel

theorem part_10_15_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 27 :: tail)) = true := by decide +kernel

theorem part_10_15_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_15_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_15_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 45 :: tail)) = true := by decide +kernel

theorem part_10_15_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 46 :: tail)) = true := by decide +kernel

theorem part_10_15_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_15_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_15_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 15 ≤ t)) = [15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 15 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_15_15, part_10_15_27, part_10_15_30, part_10_15_31, part_10_15_45, part_10_15_46, part_10_15_47, part_10_15_62, part_10_15_63]

theorem part_10_27_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 27 :: 27 :: tail)) = true := by decide +kernel

theorem part_10_27_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 27 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_27_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 27 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_27_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 27 :: 45 :: tail)) = true := by decide +kernel

theorem part_10_27_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 27 :: 46 :: tail)) = true := by decide +kernel

theorem part_10_27_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 27 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_27_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 27 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_27_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 27 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_27 : scanMasks (upperChoices initial) 3 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 27 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 27 ≤ t)) = [27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 27 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 27 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_27_27, part_10_27_30, part_10_27_31, part_10_27_45, part_10_27_46, part_10_27_47, part_10_27_62, part_10_27_63]

theorem part_10_30_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_30_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_30_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: 45 :: tail)) = true := by decide +kernel

theorem part_10_30_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: 46 :: tail)) = true := by decide +kernel

theorem part_10_30_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_30_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_30_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 30 ≤ t)) = [30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 30 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_30_30, part_10_30_31, part_10_30_45, part_10_30_46, part_10_30_47, part_10_30_62, part_10_30_63]

theorem part_10_31_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 31 :: 31 :: tail)) = true := by decide +kernel

theorem part_10_31_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 31 :: 45 :: tail)) = true := by decide +kernel

theorem part_10_31_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 31 :: 46 :: tail)) = true := by decide +kernel

theorem part_10_31_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 31 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_31_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 31 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_31_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 31 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 31 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 31 ≤ t)) = [31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 31 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 31 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_31_31, part_10_31_45, part_10_31_46, part_10_31_47, part_10_31_62, part_10_31_63]

theorem part_10_45_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 45 :: 45 :: tail)) = true := by decide +kernel

theorem part_10_45_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 45 :: 46 :: tail)) = true := by decide +kernel

theorem part_10_45_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 45 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_45_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 45 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_45_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 45 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_45 : scanMasks (upperChoices initial) 3 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 45 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 45 ≤ t)) = [45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 45 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 45 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_45_45, part_10_45_46, part_10_45_47, part_10_45_62, part_10_45_63]

theorem part_10_46_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 46 :: 46 :: tail)) = true := by decide +kernel

theorem part_10_46_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 46 :: 47 :: tail)) = true := by decide +kernel

theorem part_10_46_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 46 :: 62 :: tail)) = true := by decide +kernel

theorem part_10_46_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 46 :: 63 :: tail)) = true := by decide +kernel

theorem part_10_46 : scanMasks (upperChoices initial) 3 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 46 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 46 ≤ t)) = [46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 46 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 46 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_46_46, part_10_46_47, part_10_46_62, part_10_46_63]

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
  have valid : ((upperChoices initial).filter (fun t => 10 ≤ t)) = [10, 11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 10 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_10, part_10_11, part_10_12, part_10_13, part_10_14, part_10_15, part_10_27, part_10_30, part_10_31, part_10_45, part_10_46, part_10_47, part_10_62, part_10_63]

#print axioms part_10

end FiniteTopology.SortedLayerCatalogue.Shape425WideBlock015
