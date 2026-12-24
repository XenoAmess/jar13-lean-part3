module

public import FiniteTopologyTwelveSharpFourShape425WideBlock014Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape425WideBlock014

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem part_14_14_14 : scanMasks (upperChoices initial) 2 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 14 :: 14 :: tail)) = true := by decide +kernel

theorem part_14_14_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 14 :: 15 :: tail)) = true := by decide +kernel

theorem part_14_14_23 : scanMasks (upperChoices initial) 2 23 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 14 :: 23 :: tail)) = true := by decide +kernel

theorem part_14_14_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 14 :: 27 :: tail)) = true := by decide +kernel

theorem part_14_14_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 14 :: 31 :: tail)) = true := by decide +kernel

theorem part_14_14_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 14 :: 45 :: tail)) = true := by decide +kernel

theorem part_14_14_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 14 :: 46 :: tail)) = true := by decide +kernel

theorem part_14_14_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 14 :: 47 :: tail)) = true := by decide +kernel

theorem part_14_14_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 14 :: 63 :: tail)) = true := by decide +kernel

theorem part_14_14 : scanMasks (upperChoices initial) 3 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 14 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 14 ≤ t)) = [14, 15, 23, 27, 31, 45, 46, 47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 14 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 14 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_14_14_14, part_14_14_15, part_14_14_23, part_14_14_27, part_14_14_31, part_14_14_45, part_14_14_46, part_14_14_47, part_14_14_63]

theorem part_14_15_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 15 :: 15 :: tail)) = true := by decide +kernel

theorem part_14_15_23 : scanMasks (upperChoices initial) 2 23 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 15 :: 23 :: tail)) = true := by decide +kernel

theorem part_14_15_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 15 :: 27 :: tail)) = true := by decide +kernel

theorem part_14_15_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 15 :: 31 :: tail)) = true := by decide +kernel

theorem part_14_15_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 15 :: 45 :: tail)) = true := by decide +kernel

theorem part_14_15_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 15 :: 46 :: tail)) = true := by decide +kernel

theorem part_14_15_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 15 :: 47 :: tail)) = true := by decide +kernel

theorem part_14_15_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 15 :: 63 :: tail)) = true := by decide +kernel

theorem part_14_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 15 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 15 ≤ t)) = [15, 23, 27, 31, 45, 46, 47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 15 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 15 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_14_15_15, part_14_15_23, part_14_15_27, part_14_15_31, part_14_15_45, part_14_15_46, part_14_15_47, part_14_15_63]

theorem part_14_23_23 : scanMasks (upperChoices initial) 2 23 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 23 :: 23 :: tail)) = true := by decide +kernel

theorem part_14_23_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 23 :: 27 :: tail)) = true := by decide +kernel

theorem part_14_23_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 23 :: 31 :: tail)) = true := by decide +kernel

theorem part_14_23_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 23 :: 45 :: tail)) = true := by decide +kernel

theorem part_14_23_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 23 :: 46 :: tail)) = true := by decide +kernel

theorem part_14_23_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 23 :: 47 :: tail)) = true := by decide +kernel

theorem part_14_23_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 23 :: 63 :: tail)) = true := by decide +kernel

theorem part_14_23 : scanMasks (upperChoices initial) 3 23 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 23 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 23 ≤ t)) = [23, 27, 31, 45, 46, 47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 23 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 23 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_14_23_23, part_14_23_27, part_14_23_31, part_14_23_45, part_14_23_46, part_14_23_47, part_14_23_63]

theorem part_14_27_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 27 :: 27 :: tail)) = true := by decide +kernel

theorem part_14_27_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 27 :: 31 :: tail)) = true := by decide +kernel

theorem part_14_27_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 27 :: 45 :: tail)) = true := by decide +kernel

theorem part_14_27_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 27 :: 46 :: tail)) = true := by decide +kernel

theorem part_14_27_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 27 :: 47 :: tail)) = true := by decide +kernel

theorem part_14_27_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 27 :: 63 :: tail)) = true := by decide +kernel

theorem part_14_27 : scanMasks (upperChoices initial) 3 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 27 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 27 ≤ t)) = [27, 31, 45, 46, 47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 27 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 27 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_14_27_27, part_14_27_31, part_14_27_45, part_14_27_46, part_14_27_47, part_14_27_63]

theorem part_14_31_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 31 :: 31 :: tail)) = true := by decide +kernel

theorem part_14_31_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 31 :: 45 :: tail)) = true := by decide +kernel

theorem part_14_31_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 31 :: 46 :: tail)) = true := by decide +kernel

theorem part_14_31_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 31 :: 47 :: tail)) = true := by decide +kernel

theorem part_14_31_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 31 :: 63 :: tail)) = true := by decide +kernel

theorem part_14_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 31 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 31 ≤ t)) = [31, 45, 46, 47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 31 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 31 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_14_31_31, part_14_31_45, part_14_31_46, part_14_31_47, part_14_31_63]

theorem part_14_45_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 45 :: 45 :: tail)) = true := by decide +kernel

theorem part_14_45_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 45 :: 46 :: tail)) = true := by decide +kernel

theorem part_14_45_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 45 :: 47 :: tail)) = true := by decide +kernel

theorem part_14_45_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 45 :: 63 :: tail)) = true := by decide +kernel

theorem part_14_45 : scanMasks (upperChoices initial) 3 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 45 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 45 ≤ t)) = [45, 46, 47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 45 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 45 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_14_45_45, part_14_45_46, part_14_45_47, part_14_45_63]

theorem part_14_46_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 46 :: 46 :: tail)) = true := by decide +kernel

theorem part_14_46_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 46 :: 47 :: tail)) = true := by decide +kernel

theorem part_14_46_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 46 :: 63 :: tail)) = true := by decide +kernel

theorem part_14_46 : scanMasks (upperChoices initial) 3 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 46 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 46 ≤ t)) = [46, 47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 46 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 46 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_14_46_46, part_14_46_47, part_14_46_63]

theorem part_14_47_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 47 :: 47 :: tail)) = true := by decide +kernel

theorem part_14_47_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 47 :: 63 :: tail)) = true := by decide +kernel

theorem part_14_47 : scanMasks (upperChoices initial) 3 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 47 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 47 ≤ t)) = [47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 47 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 47 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_14_47_47, part_14_47_63]

theorem part_14_63_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 63 :: 63 :: tail)) = true := by decide +kernel

theorem part_14_63 : scanMasks (upperChoices initial) 3 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 63 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 63 ≤ t)) = [63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 63 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: 63 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_14_63_63]

theorem part_14 : scanMasks (upperChoices initial) 4 14 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 14 ≤ t)) = [14, 15, 23, 27, 31, 45, 46, 47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 14 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (14 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_14_14, part_14_15, part_14_23, part_14_27, part_14_31, part_14_45, part_14_46, part_14_47, part_14_63]

#print axioms part_14

end FiniteTopology.SortedLayerCatalogue.Shape425WideBlock014
