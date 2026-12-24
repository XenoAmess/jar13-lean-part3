module

public import FiniteTopologyTwelveSharpFourShape425WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape425WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem part_11_11_11 : scanMasks (upperChoices initial) 2 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: 11 :: tail)) = true := by decide +kernel

theorem part_11_11_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: 12 :: tail)) = true := by decide +kernel

theorem part_11_11_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: 13 :: tail)) = true := by decide +kernel

theorem part_11_11_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: 14 :: tail)) = true := by decide +kernel

theorem part_11_11_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: 15 :: tail)) = true := by decide +kernel

theorem part_11_11_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: 27 :: tail)) = true := by decide +kernel

theorem part_11_11_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: 30 :: tail)) = true := by decide +kernel

theorem part_11_11_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: 31 :: tail)) = true := by decide +kernel

theorem part_11_11_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: 45 :: tail)) = true := by decide +kernel

theorem part_11_11_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: 46 :: tail)) = true := by decide +kernel

theorem part_11_11_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: 47 :: tail)) = true := by decide +kernel

theorem part_11_11_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: 62 :: tail)) = true := by decide +kernel

theorem part_11_11_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: 63 :: tail)) = true := by decide +kernel

theorem part_11_11 : scanMasks (upperChoices initial) 3 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 11 ≤ t)) = [11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 11 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_11_11_11, part_11_11_12, part_11_11_13, part_11_11_14, part_11_11_15, part_11_11_27, part_11_11_30, part_11_11_31, part_11_11_45, part_11_11_46, part_11_11_47, part_11_11_62, part_11_11_63]

theorem part_11_12_12 : scanMasks (upperChoices initial) 2 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 12 :: 12 :: tail)) = true := by decide +kernel

theorem part_11_12_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 12 :: 13 :: tail)) = true := by decide +kernel

theorem part_11_12_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 12 :: 14 :: tail)) = true := by decide +kernel

theorem part_11_12_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 12 :: 15 :: tail)) = true := by decide +kernel

theorem part_11_12_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 12 :: 27 :: tail)) = true := by decide +kernel

theorem part_11_12_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 12 :: 30 :: tail)) = true := by decide +kernel

theorem part_11_12_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 12 :: 31 :: tail)) = true := by decide +kernel

theorem part_11_12_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 12 :: 45 :: tail)) = true := by decide +kernel

theorem part_11_12_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 12 :: 46 :: tail)) = true := by decide +kernel

theorem part_11_12_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 12 :: 47 :: tail)) = true := by decide +kernel

theorem part_11_12_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 12 :: 62 :: tail)) = true := by decide +kernel

theorem part_11_12_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 12 :: 63 :: tail)) = true := by decide +kernel

theorem part_11_12 : scanMasks (upperChoices initial) 3 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 12 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 12 ≤ t)) = [12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 12 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 12 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_11_12_12, part_11_12_13, part_11_12_14, part_11_12_15, part_11_12_27, part_11_12_30, part_11_12_31, part_11_12_45, part_11_12_46, part_11_12_47, part_11_12_62, part_11_12_63]

theorem part_11_13_13 : scanMasks (upperChoices initial) 2 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 13 :: 13 :: tail)) = true := by decide +kernel

theorem part_11_13_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 13 :: 14 :: tail)) = true := by decide +kernel

theorem part_11_13_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 13 :: 15 :: tail)) = true := by decide +kernel

theorem part_11_13_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 13 :: 27 :: tail)) = true := by decide +kernel

theorem part_11_13_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 13 :: 30 :: tail)) = true := by decide +kernel

theorem part_11_13_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 13 :: 31 :: tail)) = true := by decide +kernel

theorem part_11_13_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 13 :: 45 :: tail)) = true := by decide +kernel

theorem part_11_13_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 13 :: 46 :: tail)) = true := by decide +kernel

theorem part_11_13_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 13 :: 47 :: tail)) = true := by decide +kernel

theorem part_11_13_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 13 :: 62 :: tail)) = true := by decide +kernel

theorem part_11_13_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 13 :: 63 :: tail)) = true := by decide +kernel

theorem part_11_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 13 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 13 ≤ t)) = [13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 13 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 13 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_11_13_13, part_11_13_14, part_11_13_15, part_11_13_27, part_11_13_30, part_11_13_31, part_11_13_45, part_11_13_46, part_11_13_47, part_11_13_62, part_11_13_63]

theorem part_11_14_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 14 :: 14 :: tail)) = true := by decide +kernel

theorem part_11_14_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 14 :: 15 :: tail)) = true := by decide +kernel

theorem part_11_14_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 14 :: 27 :: tail)) = true := by decide +kernel

theorem part_11_14_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 14 :: 30 :: tail)) = true := by decide +kernel

theorem part_11_14_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 14 :: 31 :: tail)) = true := by decide +kernel

theorem part_11_14_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 14 :: 45 :: tail)) = true := by decide +kernel

theorem part_11_14_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 14 :: 46 :: tail)) = true := by decide +kernel

theorem part_11_14_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 14 :: 47 :: tail)) = true := by decide +kernel

theorem part_11_14_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 14 :: 62 :: tail)) = true := by decide +kernel

theorem part_11_14_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 14 :: 63 :: tail)) = true := by decide +kernel

theorem part_11_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 14 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 14 ≤ t)) = [14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 14 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 14 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_11_14_14, part_11_14_15, part_11_14_27, part_11_14_30, part_11_14_31, part_11_14_45, part_11_14_46, part_11_14_47, part_11_14_62, part_11_14_63]

theorem part_11_15_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 15 :: 15 :: tail)) = true := by decide +kernel

theorem part_11_15_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 15 :: 27 :: tail)) = true := by decide +kernel

theorem part_11_15_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 15 :: 30 :: tail)) = true := by decide +kernel

theorem part_11_15_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 15 :: 31 :: tail)) = true := by decide +kernel

theorem part_11_15_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 15 :: 45 :: tail)) = true := by decide +kernel

theorem part_11_15_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 15 :: 46 :: tail)) = true := by decide +kernel

theorem part_11_15_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 15 :: 47 :: tail)) = true := by decide +kernel

theorem part_11_15_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 15 :: 62 :: tail)) = true := by decide +kernel

theorem part_11_15_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 15 :: 63 :: tail)) = true := by decide +kernel

theorem part_11_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 15 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 15 ≤ t)) = [15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 15 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 15 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_11_15_15, part_11_15_27, part_11_15_30, part_11_15_31, part_11_15_45, part_11_15_46, part_11_15_47, part_11_15_62, part_11_15_63]

theorem part_11_27_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 27 :: 27 :: tail)) = true := by decide +kernel

theorem part_11_27_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 27 :: 30 :: tail)) = true := by decide +kernel

theorem part_11_27_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 27 :: 31 :: tail)) = true := by decide +kernel

theorem part_11_27_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 27 :: 45 :: tail)) = true := by decide +kernel

theorem part_11_27_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 27 :: 46 :: tail)) = true := by decide +kernel

theorem part_11_27_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 27 :: 47 :: tail)) = true := by decide +kernel

theorem part_11_27_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 27 :: 62 :: tail)) = true := by decide +kernel

theorem part_11_27_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 27 :: 63 :: tail)) = true := by decide +kernel

theorem part_11_27 : scanMasks (upperChoices initial) 3 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 27 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 27 ≤ t)) = [27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 27 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 27 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_11_27_27, part_11_27_30, part_11_27_31, part_11_27_45, part_11_27_46, part_11_27_47, part_11_27_62, part_11_27_63]

theorem part_11_30_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 30 :: 30 :: tail)) = true := by decide +kernel

theorem part_11_30_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 30 :: 31 :: tail)) = true := by decide +kernel

theorem part_11_30_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 30 :: 45 :: tail)) = true := by decide +kernel

theorem part_11_30_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 30 :: 46 :: tail)) = true := by decide +kernel

theorem part_11_30_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 30 :: 47 :: tail)) = true := by decide +kernel

theorem part_11_30_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 30 :: 62 :: tail)) = true := by decide +kernel

theorem part_11_30_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 30 :: 63 :: tail)) = true := by decide +kernel

theorem part_11_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 30 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 30 ≤ t)) = [30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 30 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 30 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_11_30_30, part_11_30_31, part_11_30_45, part_11_30_46, part_11_30_47, part_11_30_62, part_11_30_63]

theorem part_11_31_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 31 :: 31 :: tail)) = true := by decide +kernel

theorem part_11_31_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 31 :: 45 :: tail)) = true := by decide +kernel

theorem part_11_31_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 31 :: 46 :: tail)) = true := by decide +kernel

theorem part_11_31_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 31 :: 47 :: tail)) = true := by decide +kernel

theorem part_11_31_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 31 :: 62 :: tail)) = true := by decide +kernel

theorem part_11_31_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 31 :: 63 :: tail)) = true := by decide +kernel

theorem part_11_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 31 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 31 ≤ t)) = [31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 31 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 31 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_11_31_31, part_11_31_45, part_11_31_46, part_11_31_47, part_11_31_62, part_11_31_63]

theorem part_11_45_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 45 :: 45 :: tail)) = true := by decide +kernel

theorem part_11_45_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 45 :: 46 :: tail)) = true := by decide +kernel

theorem part_11_45_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 45 :: 47 :: tail)) = true := by decide +kernel

theorem part_11_45_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 45 :: 62 :: tail)) = true := by decide +kernel

theorem part_11_45_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 45 :: 63 :: tail)) = true := by decide +kernel

theorem part_11_45 : scanMasks (upperChoices initial) 3 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 45 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 45 ≤ t)) = [45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 45 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 45 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_11_45_45, part_11_45_46, part_11_45_47, part_11_45_62, part_11_45_63]

theorem part_11_46_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 46 :: 46 :: tail)) = true := by decide +kernel

theorem part_11_46_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 46 :: 47 :: tail)) = true := by decide +kernel

theorem part_11_46_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 46 :: 62 :: tail)) = true := by decide +kernel

theorem part_11_46_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 46 :: 63 :: tail)) = true := by decide +kernel

theorem part_11_46 : scanMasks (upperChoices initial) 3 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 46 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 46 ≤ t)) = [46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 46 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 46 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_11_46_46, part_11_46_47, part_11_46_62, part_11_46_63]

theorem part_11_47_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 47 :: 47 :: tail)) = true := by decide +kernel

theorem part_11_47_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 47 :: 62 :: tail)) = true := by decide +kernel

theorem part_11_47_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 47 :: 63 :: tail)) = true := by decide +kernel

theorem part_11_47 : scanMasks (upperChoices initial) 3 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 47 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 47 ≤ t)) = [47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 47 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 47 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_11_47_47, part_11_47_62, part_11_47_63]

theorem part_11_62_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 62 :: 62 :: tail)) = true := by decide +kernel

theorem part_11_62_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 62 :: 63 :: tail)) = true := by decide +kernel

theorem part_11_62 : scanMasks (upperChoices initial) 3 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 62 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 62 ≤ t)) = [62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 62 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 62 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_11_62_62, part_11_62_63]

theorem part_11_63_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 63 :: 63 :: tail)) = true := by decide +kernel

theorem part_11_63 : scanMasks (upperChoices initial) 3 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 63 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 63 ≤ t)) = [63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 63 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 63 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_11_63_63]

theorem part_11 : scanMasks (upperChoices initial) 4 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 11 ≤ t)) = [11, 12, 13, 14, 15, 27, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 11 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_11_11, part_11_12, part_11_13, part_11_14, part_11_15, part_11_27, part_11_30, part_11_31, part_11_45, part_11_46, part_11_47, part_11_62, part_11_63]

#print axioms part_11

end FiniteTopology.SortedLayerCatalogue.Shape425WideBlock015
