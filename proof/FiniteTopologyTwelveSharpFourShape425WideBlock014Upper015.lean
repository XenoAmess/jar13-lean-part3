module

public import FiniteTopologyTwelveSharpFourShape425WideBlock014Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape425WideBlock014

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem part_15_15_15 : scanMasks (upperChoices initial) 2 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 15 :: 15 :: tail)) = true := by decide +kernel

theorem part_15_15_23 : scanMasks (upperChoices initial) 2 23 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 15 :: 23 :: tail)) = true := by decide +kernel

theorem part_15_15_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 15 :: 27 :: tail)) = true := by decide +kernel

theorem part_15_15_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 15 :: 31 :: tail)) = true := by decide +kernel

theorem part_15_15_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 15 :: 45 :: tail)) = true := by decide +kernel

theorem part_15_15_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 15 :: 46 :: tail)) = true := by decide +kernel

theorem part_15_15_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 15 :: 47 :: tail)) = true := by decide +kernel

theorem part_15_15_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 15 :: 63 :: tail)) = true := by decide +kernel

theorem part_15_15 : scanMasks (upperChoices initial) 3 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 15 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 15 ≤ t)) = [15, 23, 27, 31, 45, 46, 47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 15 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 15 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_15_15_15, part_15_15_23, part_15_15_27, part_15_15_31, part_15_15_45, part_15_15_46, part_15_15_47, part_15_15_63]

theorem part_15_23_23 : scanMasks (upperChoices initial) 2 23 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 23 :: 23 :: tail)) = true := by decide +kernel

theorem part_15_23_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 23 :: 27 :: tail)) = true := by decide +kernel

theorem part_15_23_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 23 :: 31 :: tail)) = true := by decide +kernel

theorem part_15_23_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 23 :: 45 :: tail)) = true := by decide +kernel

theorem part_15_23_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 23 :: 46 :: tail)) = true := by decide +kernel

theorem part_15_23_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 23 :: 47 :: tail)) = true := by decide +kernel

theorem part_15_23_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 23 :: 63 :: tail)) = true := by decide +kernel

theorem part_15_23 : scanMasks (upperChoices initial) 3 23 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 23 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 23 ≤ t)) = [23, 27, 31, 45, 46, 47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 23 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 23 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_15_23_23, part_15_23_27, part_15_23_31, part_15_23_45, part_15_23_46, part_15_23_47, part_15_23_63]

theorem part_15_27_27 : scanMasks (upperChoices initial) 2 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 27 :: 27 :: tail)) = true := by decide +kernel

theorem part_15_27_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 27 :: 31 :: tail)) = true := by decide +kernel

theorem part_15_27_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 27 :: 45 :: tail)) = true := by decide +kernel

theorem part_15_27_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 27 :: 46 :: tail)) = true := by decide +kernel

theorem part_15_27_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 27 :: 47 :: tail)) = true := by decide +kernel

theorem part_15_27_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 27 :: 63 :: tail)) = true := by decide +kernel

theorem part_15_27 : scanMasks (upperChoices initial) 3 27 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 27 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 27 ≤ t)) = [27, 31, 45, 46, 47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 27 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 27 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_15_27_27, part_15_27_31, part_15_27_45, part_15_27_46, part_15_27_47, part_15_27_63]

theorem part_15_31_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 31 :: 31 :: tail)) = true := by decide +kernel

theorem part_15_31_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 31 :: 45 :: tail)) = true := by decide +kernel

theorem part_15_31_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 31 :: 46 :: tail)) = true := by decide +kernel

theorem part_15_31_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 31 :: 47 :: tail)) = true := by decide +kernel

theorem part_15_31_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 31 :: 63 :: tail)) = true := by decide +kernel

theorem part_15_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 31 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 31 ≤ t)) = [31, 45, 46, 47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 31 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 31 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_15_31_31, part_15_31_45, part_15_31_46, part_15_31_47, part_15_31_63]

theorem part_15_45_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 45 :: 45 :: tail)) = true := by decide +kernel

theorem part_15_45_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 45 :: 46 :: tail)) = true := by decide +kernel

theorem part_15_45_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 45 :: 47 :: tail)) = true := by decide +kernel

theorem part_15_45_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 45 :: 63 :: tail)) = true := by decide +kernel

theorem part_15_45 : scanMasks (upperChoices initial) 3 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 45 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 45 ≤ t)) = [45, 46, 47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 45 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 45 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_15_45_45, part_15_45_46, part_15_45_47, part_15_45_63]

theorem part_15_46_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 46 :: 46 :: tail)) = true := by decide +kernel

theorem part_15_46_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 46 :: 47 :: tail)) = true := by decide +kernel

theorem part_15_46_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 46 :: 63 :: tail)) = true := by decide +kernel

theorem part_15_46 : scanMasks (upperChoices initial) 3 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 46 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 46 ≤ t)) = [46, 47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 46 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 46 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_15_46_46, part_15_46_47, part_15_46_63]

theorem part_15_47_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 47 :: 47 :: tail)) = true := by decide +kernel

theorem part_15_47_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 47 :: 63 :: tail)) = true := by decide +kernel

theorem part_15_47 : scanMasks (upperChoices initial) 3 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 47 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 47 ≤ t)) = [47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 47 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 47 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_15_47_47, part_15_47_63]

theorem part_15_63_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 63 :: 63 :: tail)) = true := by decide +kernel

theorem part_15_63 : scanMasks (upperChoices initial) 3 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 63 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 63 ≤ t)) = [63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 63 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: 63 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_15_63_63]

theorem part_15 : scanMasks (upperChoices initial) 4 15 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 15 ≤ t)) = [15, 23, 27, 31, 45, 46, 47, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 15 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (15 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_15_15, part_15_23, part_15_27, part_15_31, part_15_45, part_15_46, part_15_47, part_15_63]

#print axioms part_15

end FiniteTopology.SortedLayerCatalogue.Shape425WideBlock014
