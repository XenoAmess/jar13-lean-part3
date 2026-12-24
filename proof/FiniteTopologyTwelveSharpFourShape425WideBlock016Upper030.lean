module

public import FiniteTopologyTwelveSharpFourShape425WideBlock016Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape425WideBlock016

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem part_30_30_30 : scanMasks (upperChoices initial) 2 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 30 :: 30 :: tail)) = true := by decide +kernel

theorem part_30_30_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 30 :: 31 :: tail)) = true := by decide +kernel

theorem part_30_30_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 30 :: 45 :: tail)) = true := by decide +kernel

theorem part_30_30_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 30 :: 46 :: tail)) = true := by decide +kernel

theorem part_30_30_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 30 :: 47 :: tail)) = true := by decide +kernel

theorem part_30_30_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 30 :: 60 :: tail)) = true := by decide +kernel

theorem part_30_30_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 30 :: 61 :: tail)) = true := by decide +kernel

theorem part_30_30_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 30 :: 62 :: tail)) = true := by decide +kernel

theorem part_30_30_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 30 :: 63 :: tail)) = true := by decide +kernel

theorem part_30_30 : scanMasks (upperChoices initial) 3 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 30 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 30 ≤ t)) = [30, 31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 30 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 30 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_30_30_30, part_30_30_31, part_30_30_45, part_30_30_46, part_30_30_47, part_30_30_60, part_30_30_61, part_30_30_62, part_30_30_63]

theorem part_30_31_31 : scanMasks (upperChoices initial) 2 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 31 :: 31 :: tail)) = true := by decide +kernel

theorem part_30_31_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 31 :: 45 :: tail)) = true := by decide +kernel

theorem part_30_31_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 31 :: 46 :: tail)) = true := by decide +kernel

theorem part_30_31_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 31 :: 47 :: tail)) = true := by decide +kernel

theorem part_30_31_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 31 :: 60 :: tail)) = true := by decide +kernel

theorem part_30_31_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 31 :: 61 :: tail)) = true := by decide +kernel

theorem part_30_31_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 31 :: 62 :: tail)) = true := by decide +kernel

theorem part_30_31_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 31 :: 63 :: tail)) = true := by decide +kernel

theorem part_30_31 : scanMasks (upperChoices initial) 3 31 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 31 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 31 ≤ t)) = [31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 31 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 31 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_30_31_31, part_30_31_45, part_30_31_46, part_30_31_47, part_30_31_60, part_30_31_61, part_30_31_62, part_30_31_63]

theorem part_30_45_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 45 :: 45 :: tail)) = true := by decide +kernel

theorem part_30_45_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 45 :: 46 :: tail)) = true := by decide +kernel

theorem part_30_45_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 45 :: 47 :: tail)) = true := by decide +kernel

theorem part_30_45_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 45 :: 60 :: tail)) = true := by decide +kernel

theorem part_30_45_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 45 :: 61 :: tail)) = true := by decide +kernel

theorem part_30_45_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 45 :: 62 :: tail)) = true := by decide +kernel

theorem part_30_45_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 45 :: 63 :: tail)) = true := by decide +kernel

theorem part_30_45 : scanMasks (upperChoices initial) 3 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 45 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 45 ≤ t)) = [45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 45 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 45 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_30_45_45, part_30_45_46, part_30_45_47, part_30_45_60, part_30_45_61, part_30_45_62, part_30_45_63]

theorem part_30_46_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 46 :: 46 :: tail)) = true := by decide +kernel

theorem part_30_46_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 46 :: 47 :: tail)) = true := by decide +kernel

theorem part_30_46_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 46 :: 60 :: tail)) = true := by decide +kernel

theorem part_30_46_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 46 :: 61 :: tail)) = true := by decide +kernel

theorem part_30_46_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 46 :: 62 :: tail)) = true := by decide +kernel

theorem part_30_46_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 46 :: 63 :: tail)) = true := by decide +kernel

theorem part_30_46 : scanMasks (upperChoices initial) 3 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 46 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 46 ≤ t)) = [46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 46 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 46 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_30_46_46, part_30_46_47, part_30_46_60, part_30_46_61, part_30_46_62, part_30_46_63]

theorem part_30_47_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 47 :: 47 :: tail)) = true := by decide +kernel

theorem part_30_47_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 47 :: 60 :: tail)) = true := by decide +kernel

theorem part_30_47_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 47 :: 61 :: tail)) = true := by decide +kernel

theorem part_30_47_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 47 :: 62 :: tail)) = true := by decide +kernel

theorem part_30_47_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 47 :: 63 :: tail)) = true := by decide +kernel

theorem part_30_47 : scanMasks (upperChoices initial) 3 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 47 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 47 ≤ t)) = [47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 47 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 47 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_30_47_47, part_30_47_60, part_30_47_61, part_30_47_62, part_30_47_63]

theorem part_30_60_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 60 :: 60 :: tail)) = true := by decide +kernel

theorem part_30_60_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 60 :: 61 :: tail)) = true := by decide +kernel

theorem part_30_60_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 60 :: 62 :: tail)) = true := by decide +kernel

theorem part_30_60_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 60 :: 63 :: tail)) = true := by decide +kernel

theorem part_30_60 : scanMasks (upperChoices initial) 3 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 60 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 60 ≤ t)) = [60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 60 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 60 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_30_60_60, part_30_60_61, part_30_60_62, part_30_60_63]

theorem part_30_61_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 61 :: 61 :: tail)) = true := by decide +kernel

theorem part_30_61_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 61 :: 62 :: tail)) = true := by decide +kernel

theorem part_30_61_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 61 :: 63 :: tail)) = true := by decide +kernel

theorem part_30_61 : scanMasks (upperChoices initial) 3 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 61 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 61 ≤ t)) = [61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 61 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 61 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_30_61_61, part_30_61_62, part_30_61_63]

theorem part_30_62_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 62 :: 62 :: tail)) = true := by decide +kernel

theorem part_30_62_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 62 :: 63 :: tail)) = true := by decide +kernel

theorem part_30_62 : scanMasks (upperChoices initial) 3 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 62 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 62 ≤ t)) = [62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 62 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 62 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_30_62_62, part_30_62_63]

theorem part_30_63_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 63 :: 63 :: tail)) = true := by decide +kernel

theorem part_30_63 : scanMasks (upperChoices initial) 3 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 63 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 63 ≤ t)) = [63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 63 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: 63 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_30_63_63]

theorem part_30 : scanMasks (upperChoices initial) 4 30 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 30 ≤ t)) = [30, 31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 30 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (30 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_30_30, part_30_31, part_30_45, part_30_46, part_30_47, part_30_60, part_30_61, part_30_62, part_30_63]

#print axioms part_30

end FiniteTopology.SortedLayerCatalogue.Shape425WideBlock016
