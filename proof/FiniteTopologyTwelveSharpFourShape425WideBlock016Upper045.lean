module

public import FiniteTopologyTwelveSharpFourShape425WideBlock016Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape425WideBlock016

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem part_45_45_45 : scanMasks (upperChoices initial) 2 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 45 :: 45 :: tail)) = true := by decide +kernel

theorem part_45_45_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 45 :: 46 :: tail)) = true := by decide +kernel

theorem part_45_45_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 45 :: 47 :: tail)) = true := by decide +kernel

theorem part_45_45_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 45 :: 60 :: tail)) = true := by decide +kernel

theorem part_45_45_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 45 :: 61 :: tail)) = true := by decide +kernel

theorem part_45_45_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 45 :: 62 :: tail)) = true := by decide +kernel

theorem part_45_45_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 45 :: 63 :: tail)) = true := by decide +kernel

theorem part_45_45 : scanMasks (upperChoices initial) 3 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 45 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 45 ≤ t)) = [45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 45 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 45 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_45_45_45, part_45_45_46, part_45_45_47, part_45_45_60, part_45_45_61, part_45_45_62, part_45_45_63]

theorem part_45_46_46 : scanMasks (upperChoices initial) 2 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 46 :: 46 :: tail)) = true := by decide +kernel

theorem part_45_46_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 46 :: 47 :: tail)) = true := by decide +kernel

theorem part_45_46_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 46 :: 60 :: tail)) = true := by decide +kernel

theorem part_45_46_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 46 :: 61 :: tail)) = true := by decide +kernel

theorem part_45_46_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 46 :: 62 :: tail)) = true := by decide +kernel

theorem part_45_46_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 46 :: 63 :: tail)) = true := by decide +kernel

theorem part_45_46 : scanMasks (upperChoices initial) 3 46 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 46 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 46 ≤ t)) = [46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 46 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 46 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_45_46_46, part_45_46_47, part_45_46_60, part_45_46_61, part_45_46_62, part_45_46_63]

theorem part_45_47_47 : scanMasks (upperChoices initial) 2 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 47 :: 47 :: tail)) = true := by decide +kernel

theorem part_45_47_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 47 :: 60 :: tail)) = true := by decide +kernel

theorem part_45_47_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 47 :: 61 :: tail)) = true := by decide +kernel

theorem part_45_47_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 47 :: 62 :: tail)) = true := by decide +kernel

theorem part_45_47_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 47 :: 63 :: tail)) = true := by decide +kernel

theorem part_45_47 : scanMasks (upperChoices initial) 3 47 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 47 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 47 ≤ t)) = [47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 47 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 47 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_45_47_47, part_45_47_60, part_45_47_61, part_45_47_62, part_45_47_63]

theorem part_45_60_60 : scanMasks (upperChoices initial) 2 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 60 :: 60 :: tail)) = true := by decide +kernel

theorem part_45_60_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 60 :: 61 :: tail)) = true := by decide +kernel

theorem part_45_60_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 60 :: 62 :: tail)) = true := by decide +kernel

theorem part_45_60_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 60 :: 63 :: tail)) = true := by decide +kernel

theorem part_45_60 : scanMasks (upperChoices initial) 3 60 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 60 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 60 ≤ t)) = [60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 60 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 60 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_45_60_60, part_45_60_61, part_45_60_62, part_45_60_63]

theorem part_45_61_61 : scanMasks (upperChoices initial) 2 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 61 :: 61 :: tail)) = true := by decide +kernel

theorem part_45_61_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 61 :: 62 :: tail)) = true := by decide +kernel

theorem part_45_61_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 61 :: 63 :: tail)) = true := by decide +kernel

theorem part_45_61 : scanMasks (upperChoices initial) 3 61 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 61 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 61 ≤ t)) = [61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 61 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 61 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_45_61_61, part_45_61_62, part_45_61_63]

theorem part_45_62_62 : scanMasks (upperChoices initial) 2 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 62 :: 62 :: tail)) = true := by decide +kernel

theorem part_45_62_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 62 :: 63 :: tail)) = true := by decide +kernel

theorem part_45_62 : scanMasks (upperChoices initial) 3 62 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 62 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 62 ≤ t)) = [62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 62 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 62 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_45_62_62, part_45_62_63]

theorem part_45_63_63 : scanMasks (upperChoices initial) 2 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 63 :: 63 :: tail)) = true := by decide +kernel

theorem part_45_63 : scanMasks (upperChoices initial) 3 63 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 63 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 63 ≤ t)) = [63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 63 ≤ t)).all (fun s => scanMasks (upperChoices initial) 2 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: 63 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_45_63_63]

theorem part_45 : scanMasks (upperChoices initial) 4 45 (fun tail =>
  doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: tail)) = true := by
  have valid : ((upperChoices initial).filter (fun t => 45 ≤ t)) = [45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  change (((upperChoices initial).filter (fun t => 45 ≤ t)).all (fun s => scanMasks (upperChoices initial) 3 s (fun tail => doubleSupportLeaf 6 11 bank (prepare 4 2 initial) initial (45 :: s :: tail)))) = true
  rw [valid]
  simp only [List.all_cons, List.all_nil, Bool.true_and, part_45_45, part_45_46, part_45_47, part_45_60, part_45_61, part_45_62, part_45_63]

#print axioms part_45

end FiniteTopology.SortedLayerCatalogue.Shape425WideBlock016
