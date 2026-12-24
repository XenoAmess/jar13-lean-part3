module

public import FiniteTopologySortedLayerWideSupportBanks

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape425WideBlock004

set_option maxRecDepth 35000
set_option maxHeartbeats 0

def initial : Rows := [0, 0, 0, 0, 12, 31]
def rows : Array Rows := #[
  ]

def direct : PackedRelabelIndex := .empty

def bank : RelabelBank := ⟨rows, .empty, none, direct⟩

theorem choices_exact : upperChoices initial = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31] := by decide +kernel

theorem part_3_3 : scanMasks (upperChoices initial) 3 3 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: 3 :: tail)) = true := by decide +kernel

theorem part_3_5 : scanMasks (upperChoices initial) 3 5 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: 5 :: tail)) = true := by decide +kernel

theorem part_3_6 : scanMasks (upperChoices initial) 3 6 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: 6 :: tail)) = true := by decide +kernel

theorem part_3_7 : scanMasks (upperChoices initial) 3 7 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: 7 :: tail)) = true := by decide +kernel

theorem part_3_9 : scanMasks (upperChoices initial) 3 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: 9 :: tail)) = true := by decide +kernel

theorem part_3_10 : scanMasks (upperChoices initial) 3 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: 10 :: tail)) = true := by decide +kernel

theorem part_3_11 : scanMasks (upperChoices initial) 3 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: 11 :: tail)) = true := by decide +kernel

theorem part_3_12 : scanMasks (upperChoices initial) 3 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: 12 :: tail)) = true := by decide +kernel

theorem part_3_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: 13 :: tail)) = true := by decide +kernel

theorem part_3_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: 14 :: tail)) = true := by decide +kernel

theorem part_3_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: 15 :: tail)) = true := by decide +kernel

theorem part_3_29 : scanMasks (upperChoices initial) 3 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: 29 :: tail)) = true := by decide +kernel

theorem part_3_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: 30 :: tail)) = true := by decide +kernel

theorem part_3_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: 31 :: tail)) = true := by decide +kernel

theorem part_3 : scanMasks (upperChoices initial) 4 3 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 3 ≤ t)) = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 3 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (3 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_3_3, part_3_5, part_3_6, part_3_7, part_3_9, part_3_10, part_3_11, part_3_12, part_3_13, part_3_14, part_3_15, part_3_29, part_3_30, part_3_31]

theorem part_5_5 : scanMasks (upperChoices initial) 3 5 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 5 :: tail)) = true := by decide +kernel

theorem part_5_6 : scanMasks (upperChoices initial) 3 6 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 6 :: tail)) = true := by decide +kernel

theorem part_5_7 : scanMasks (upperChoices initial) 3 7 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 7 :: tail)) = true := by decide +kernel

theorem part_5_9 : scanMasks (upperChoices initial) 3 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 9 :: tail)) = true := by decide +kernel

theorem part_5_10 : scanMasks (upperChoices initial) 3 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 10 :: tail)) = true := by decide +kernel

theorem part_5_11 : scanMasks (upperChoices initial) 3 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 11 :: tail)) = true := by decide +kernel

theorem part_5_12 : scanMasks (upperChoices initial) 3 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 12 :: tail)) = true := by decide +kernel

theorem part_5_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 13 :: tail)) = true := by decide +kernel

theorem part_5_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 14 :: tail)) = true := by decide +kernel

theorem part_5_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 15 :: tail)) = true := by decide +kernel

theorem part_5_29 : scanMasks (upperChoices initial) 3 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 29 :: tail)) = true := by decide +kernel

theorem part_5_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 30 :: tail)) = true := by decide +kernel

theorem part_5_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: 31 :: tail)) = true := by decide +kernel

theorem part_5 : scanMasks (upperChoices initial) 4 5 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 5 ≤ t)) = [5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 5 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (5 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_5_5, part_5_6, part_5_7, part_5_9, part_5_10, part_5_11, part_5_12, part_5_13, part_5_14, part_5_15, part_5_29, part_5_30, part_5_31]

theorem part_6_6 : scanMasks (upperChoices initial) 3 6 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 6 :: tail)) = true := by decide +kernel

theorem part_6_7 : scanMasks (upperChoices initial) 3 7 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 7 :: tail)) = true := by decide +kernel

theorem part_6_9 : scanMasks (upperChoices initial) 3 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 9 :: tail)) = true := by decide +kernel

theorem part_6_10 : scanMasks (upperChoices initial) 3 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 10 :: tail)) = true := by decide +kernel

theorem part_6_11 : scanMasks (upperChoices initial) 3 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 11 :: tail)) = true := by decide +kernel

theorem part_6_12 : scanMasks (upperChoices initial) 3 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 12 :: tail)) = true := by decide +kernel

theorem part_6_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 13 :: tail)) = true := by decide +kernel

theorem part_6_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 14 :: tail)) = true := by decide +kernel

theorem part_6_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 15 :: tail)) = true := by decide +kernel

theorem part_6_29 : scanMasks (upperChoices initial) 3 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 29 :: tail)) = true := by decide +kernel

theorem part_6_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 30 :: tail)) = true := by decide +kernel

theorem part_6_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: 31 :: tail)) = true := by decide +kernel

theorem part_6 : scanMasks (upperChoices initial) 4 6 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 6 ≤ t)) = [6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 6 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (6 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_6_6, part_6_7, part_6_9, part_6_10, part_6_11, part_6_12, part_6_13, part_6_14, part_6_15, part_6_29, part_6_30, part_6_31]

theorem part_7_7 : scanMasks (upperChoices initial) 3 7 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (7 :: 7 :: tail)) = true := by decide +kernel

theorem part_7_9 : scanMasks (upperChoices initial) 3 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (7 :: 9 :: tail)) = true := by decide +kernel

theorem part_7_10 : scanMasks (upperChoices initial) 3 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (7 :: 10 :: tail)) = true := by decide +kernel

theorem part_7_11 : scanMasks (upperChoices initial) 3 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (7 :: 11 :: tail)) = true := by decide +kernel

theorem part_7_12 : scanMasks (upperChoices initial) 3 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (7 :: 12 :: tail)) = true := by decide +kernel

theorem part_7_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (7 :: 13 :: tail)) = true := by decide +kernel

theorem part_7_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (7 :: 14 :: tail)) = true := by decide +kernel

theorem part_7_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (7 :: 15 :: tail)) = true := by decide +kernel

theorem part_7_29 : scanMasks (upperChoices initial) 3 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (7 :: 29 :: tail)) = true := by decide +kernel

theorem part_7_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (7 :: 30 :: tail)) = true := by decide +kernel

theorem part_7_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (7 :: 31 :: tail)) = true := by decide +kernel

theorem part_7 : scanMasks (upperChoices initial) 4 7 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (7 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 7 ≤ t)) = [7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 7 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (7 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_7_7, part_7_9, part_7_10, part_7_11, part_7_12, part_7_13, part_7_14, part_7_15, part_7_29, part_7_30, part_7_31]

theorem part_9_9 : scanMasks (upperChoices initial) 3 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 9 :: tail)) = true := by decide +kernel

theorem part_9_10 : scanMasks (upperChoices initial) 3 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 10 :: tail)) = true := by decide +kernel

theorem part_9_11 : scanMasks (upperChoices initial) 3 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 11 :: tail)) = true := by decide +kernel

theorem part_9_12 : scanMasks (upperChoices initial) 3 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 12 :: tail)) = true := by decide +kernel

theorem part_9_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 13 :: tail)) = true := by decide +kernel

theorem part_9_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 14 :: tail)) = true := by decide +kernel

theorem part_9_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 15 :: tail)) = true := by decide +kernel

theorem part_9_29 : scanMasks (upperChoices initial) 3 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 29 :: tail)) = true := by decide +kernel

theorem part_9_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 30 :: tail)) = true := by decide +kernel

theorem part_9_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: 31 :: tail)) = true := by decide +kernel

theorem part_9 : scanMasks (upperChoices initial) 4 9 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 9 ≤ t)) = [9, 10, 11, 12, 13, 14, 15, 29, 30, 31] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 9 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (9 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_9_9, part_9_10, part_9_11, part_9_12, part_9_13, part_9_14, part_9_15, part_9_29, part_9_30, part_9_31]

theorem part_10_10 : scanMasks (upperChoices initial) 3 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 10 :: tail)) = true := by decide +kernel

theorem part_10_11 : scanMasks (upperChoices initial) 3 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 11 :: tail)) = true := by decide +kernel

theorem part_10_12 : scanMasks (upperChoices initial) 3 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 12 :: tail)) = true := by decide +kernel

theorem part_10_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 13 :: tail)) = true := by decide +kernel

theorem part_10_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 14 :: tail)) = true := by decide +kernel

theorem part_10_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 15 :: tail)) = true := by decide +kernel

theorem part_10_29 : scanMasks (upperChoices initial) 3 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 29 :: tail)) = true := by decide +kernel

theorem part_10_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 30 :: tail)) = true := by decide +kernel

theorem part_10_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: 31 :: tail)) = true := by decide +kernel

theorem part_10 : scanMasks (upperChoices initial) 4 10 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 10 ≤ t)) = [10, 11, 12, 13, 14, 15, 29, 30, 31] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 10 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (10 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_10_10, part_10_11, part_10_12, part_10_13, part_10_14, part_10_15, part_10_29, part_10_30, part_10_31]

theorem part_11_11 : scanMasks (upperChoices initial) 3 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 11 :: tail)) = true := by decide +kernel

theorem part_11_12 : scanMasks (upperChoices initial) 3 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 12 :: tail)) = true := by decide +kernel

theorem part_11_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 13 :: tail)) = true := by decide +kernel

theorem part_11_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 14 :: tail)) = true := by decide +kernel

theorem part_11_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 15 :: tail)) = true := by decide +kernel

theorem part_11_29 : scanMasks (upperChoices initial) 3 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 29 :: tail)) = true := by decide +kernel

theorem part_11_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 30 :: tail)) = true := by decide +kernel

theorem part_11_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: 31 :: tail)) = true := by decide +kernel

theorem part_11 : scanMasks (upperChoices initial) 4 11 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 11 ≤ t)) = [11, 12, 13, 14, 15, 29, 30, 31] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 11 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (11 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_11_11, part_11_12, part_11_13, part_11_14, part_11_15, part_11_29, part_11_30, part_11_31]

theorem part_12_12 : scanMasks (upperChoices initial) 3 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (12 :: 12 :: tail)) = true := by decide +kernel

theorem part_12_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (12 :: 13 :: tail)) = true := by decide +kernel

theorem part_12_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (12 :: 14 :: tail)) = true := by decide +kernel

theorem part_12_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (12 :: 15 :: tail)) = true := by decide +kernel

theorem part_12_29 : scanMasks (upperChoices initial) 3 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (12 :: 29 :: tail)) = true := by decide +kernel

theorem part_12_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (12 :: 30 :: tail)) = true := by decide +kernel

theorem part_12_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (12 :: 31 :: tail)) = true := by decide +kernel

theorem part_12 : scanMasks (upperChoices initial) 4 12 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (12 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 12 ≤ t)) = [12, 13, 14, 15, 29, 30, 31] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 12 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (12 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_12_12, part_12_13, part_12_14, part_12_15, part_12_29, part_12_30, part_12_31]

theorem part_13_13 : scanMasks (upperChoices initial) 3 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 13 :: tail)) = true := by decide +kernel

theorem part_13_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 14 :: tail)) = true := by decide +kernel

theorem part_13_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 15 :: tail)) = true := by decide +kernel

theorem part_13_29 : scanMasks (upperChoices initial) 3 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 29 :: tail)) = true := by decide +kernel

theorem part_13_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 30 :: tail)) = true := by decide +kernel

theorem part_13_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: 31 :: tail)) = true := by decide +kernel

theorem part_13 : scanMasks (upperChoices initial) 4 13 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 13 ≤ t)) = [13, 14, 15, 29, 30, 31] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 13 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (13 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_13_13, part_13_14, part_13_15, part_13_29, part_13_30, part_13_31]

theorem part_14_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 14 :: tail)) = true := by decide +kernel

theorem part_14_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 15 :: tail)) = true := by decide +kernel

theorem part_14_29 : scanMasks (upperChoices initial) 3 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 29 :: tail)) = true := by decide +kernel

theorem part_14_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 30 :: tail)) = true := by decide +kernel

theorem part_14_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 31 :: tail)) = true := by decide +kernel

theorem part_14 : scanMasks (upperChoices initial) 4 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 14 ≤ t)) = [14, 15, 29, 30, 31] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 14 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_14_14, part_14_15, part_14_29, part_14_30, part_14_31]

theorem part_15_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 15 :: tail)) = true := by decide +kernel

theorem part_15_29 : scanMasks (upperChoices initial) 3 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 29 :: tail)) = true := by decide +kernel

theorem part_15_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 30 :: tail)) = true := by decide +kernel

theorem part_15_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 31 :: tail)) = true := by decide +kernel

theorem part_15 : scanMasks (upperChoices initial) 4 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 15 ≤ t)) = [15, 29, 30, 31] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 15 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_15_15, part_15_29, part_15_30, part_15_31]

theorem part_29_29 : scanMasks (upperChoices initial) 3 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (29 :: 29 :: tail)) = true := by decide +kernel

theorem part_29_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (29 :: 30 :: tail)) = true := by decide +kernel

theorem part_29_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (29 :: 31 :: tail)) = true := by decide +kernel

theorem part_29 : scanMasks (upperChoices initial) 4 29 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (29 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 29 ≤ t)) = [29, 30, 31] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 29 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (29 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_29_29, part_29_30, part_29_31]

theorem part_30_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 30 :: tail)) = true := by decide +kernel

theorem part_30_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 31 :: tail)) = true := by decide +kernel

theorem part_30 : scanMasks (upperChoices initial) 4 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 30 ≤ t)) = [30, 31] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 30 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_30_30, part_30_31]

theorem part_31_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (31 :: 31 :: tail)) = true := by decide +kernel

theorem part_31 : scanMasks (upperChoices initial) 4 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (31 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 31 ≤ t)) = [31] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 31 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (31 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_31_31]

theorem checked_block : wideSupportLowerBlock 4 2 5 bank initial = true := by
  apply wideSupportLowerBlock_of_firsts (count := 4)
  intro first found
  simp only [choices_exact, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part_3
  · exact part_5
  · exact part_6
  · exact part_7
  · exact part_9
  · exact part_10
  · exact part_11
  · exact part_12
  · exact part_13
  · exact part_14
  · exact part_15
  · exact part_29
  · exact part_30
  · exact part_31

#print axioms checked_block

end FiniteTopology.SortedLayerCatalogue.Shape425WideBlock004
