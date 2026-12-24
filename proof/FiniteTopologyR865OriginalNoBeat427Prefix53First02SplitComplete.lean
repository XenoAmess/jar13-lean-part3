module

public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves000
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves001
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves002
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves003
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves004
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves005
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves006
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves007
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves008
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves009
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves010
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves011
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves012
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves013
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves014
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves015
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves016
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves017
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves018
public import FiniteTopologyR865OriginalNoBeat427Prefix53First02SplitLeaves019

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem original427Prefix53First02SplitInternal000_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 2] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 2]).available = [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 3, original427Prefix53First02SplitCol 4, original427Prefix53First02SplitCol 5, original427Prefix53First02SplitCol 6, original427Prefix53First02SplitCol 7, original427Prefix53First02SplitCol 8, original427Prefix53First02SplitCol 9, original427Prefix53First02SplitCol 10, original427Prefix53First02SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First02SplitLeaf000_checked, original427Prefix53First02SplitLeaf001_checked, original427Prefix53First02SplitLeaf002_checked, original427Prefix53First02SplitLeaf003_checked, original427Prefix53First02SplitLeaf004_checked, original427Prefix53First02SplitLeaf005_checked, original427Prefix53First02SplitLeaf006_checked, original427Prefix53First02SplitLeaf007_checked, original427Prefix53First02SplitLeaf008_checked, original427Prefix53First02SplitLeaf009_checked, Bool.true_and]

private theorem original427Prefix53First02SplitInternal001_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 3] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 3]).available = [original427Prefix53First02SplitCol 3, original427Prefix53First02SplitCol 4, original427Prefix53First02SplitCol 5, original427Prefix53First02SplitCol 6, original427Prefix53First02SplitCol 7, original427Prefix53First02SplitCol 8, original427Prefix53First02SplitCol 9, original427Prefix53First02SplitCol 10, original427Prefix53First02SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First02SplitLeaf010_checked, original427Prefix53First02SplitLeaf011_checked, original427Prefix53First02SplitLeaf012_checked, original427Prefix53First02SplitLeaf013_checked, original427Prefix53First02SplitLeaf014_checked, original427Prefix53First02SplitLeaf015_checked, original427Prefix53First02SplitLeaf016_checked, original427Prefix53First02SplitLeaf017_checked, original427Prefix53First02SplitLeaf018_checked, Bool.true_and]

private theorem original427Prefix53First02SplitInternal002_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 4] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 4]).available = [original427Prefix53First02SplitCol 4, original427Prefix53First02SplitCol 5, original427Prefix53First02SplitCol 6, original427Prefix53First02SplitCol 7, original427Prefix53First02SplitCol 8, original427Prefix53First02SplitCol 9, original427Prefix53First02SplitCol 10, original427Prefix53First02SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First02SplitLeaf019_checked, original427Prefix53First02SplitLeaf020_checked, original427Prefix53First02SplitLeaf021_checked, original427Prefix53First02SplitLeaf022_checked, original427Prefix53First02SplitLeaf023_checked, original427Prefix53First02SplitLeaf024_checked, original427Prefix53First02SplitLeaf025_checked, original427Prefix53First02SplitLeaf026_checked, Bool.true_and]

private theorem original427Prefix53First02SplitInternal003_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 2] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 2]).available = [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 3, original427Prefix53First02SplitCol 4, original427Prefix53First02SplitCol 5, original427Prefix53First02SplitCol 6, original427Prefix53First02SplitCol 7, original427Prefix53First02SplitCol 8, original427Prefix53First02SplitCol 9, original427Prefix53First02SplitCol 10, original427Prefix53First02SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First02SplitInternal000_checked, original427Prefix53First02SplitInternal001_checked, original427Prefix53First02SplitInternal002_checked, original427Prefix53First02SplitLeaf027_checked, original427Prefix53First02SplitLeaf028_checked, original427Prefix53First02SplitLeaf029_checked, original427Prefix53First02SplitLeaf030_checked, original427Prefix53First02SplitLeaf031_checked, original427Prefix53First02SplitLeaf032_checked, original427Prefix53First02SplitLeaf033_checked, Bool.true_and]

private theorem original427Prefix53First02SplitInternal004_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 3, original427Prefix53First02SplitCol 3] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 3, original427Prefix53First02SplitCol 3]).available = [original427Prefix53First02SplitCol 3, original427Prefix53First02SplitCol 4, original427Prefix53First02SplitCol 5, original427Prefix53First02SplitCol 6, original427Prefix53First02SplitCol 7, original427Prefix53First02SplitCol 8, original427Prefix53First02SplitCol 9, original427Prefix53First02SplitCol 10, original427Prefix53First02SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First02SplitLeaf034_checked, original427Prefix53First02SplitLeaf035_checked, original427Prefix53First02SplitLeaf036_checked, original427Prefix53First02SplitLeaf037_checked, original427Prefix53First02SplitLeaf038_checked, original427Prefix53First02SplitLeaf039_checked, original427Prefix53First02SplitLeaf040_checked, original427Prefix53First02SplitLeaf041_checked, original427Prefix53First02SplitLeaf042_checked, Bool.true_and]

private theorem original427Prefix53First02SplitInternal005_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 3, original427Prefix53First02SplitCol 4] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 3, original427Prefix53First02SplitCol 4]).available = [original427Prefix53First02SplitCol 4, original427Prefix53First02SplitCol 5, original427Prefix53First02SplitCol 6, original427Prefix53First02SplitCol 7, original427Prefix53First02SplitCol 8, original427Prefix53First02SplitCol 9, original427Prefix53First02SplitCol 10, original427Prefix53First02SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First02SplitLeaf043_checked, original427Prefix53First02SplitLeaf044_checked, original427Prefix53First02SplitLeaf045_checked, original427Prefix53First02SplitLeaf046_checked, original427Prefix53First02SplitLeaf047_checked, original427Prefix53First02SplitLeaf048_checked, original427Prefix53First02SplitLeaf049_checked, original427Prefix53First02SplitLeaf050_checked, Bool.true_and]

private theorem original427Prefix53First02SplitInternal006_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 3] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 3]).available = [original427Prefix53First02SplitCol 3, original427Prefix53First02SplitCol 4, original427Prefix53First02SplitCol 5, original427Prefix53First02SplitCol 6, original427Prefix53First02SplitCol 7, original427Prefix53First02SplitCol 8, original427Prefix53First02SplitCol 9, original427Prefix53First02SplitCol 10, original427Prefix53First02SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First02SplitInternal004_checked, original427Prefix53First02SplitInternal005_checked, original427Prefix53First02SplitLeaf051_checked, original427Prefix53First02SplitLeaf052_checked, original427Prefix53First02SplitLeaf053_checked, original427Prefix53First02SplitLeaf054_checked, original427Prefix53First02SplitLeaf055_checked, original427Prefix53First02SplitLeaf056_checked, original427Prefix53First02SplitLeaf057_checked, Bool.true_and]

private theorem original427Prefix53First02SplitInternal007_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 4, original427Prefix53First02SplitCol 4] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 4, original427Prefix53First02SplitCol 4]).available = [original427Prefix53First02SplitCol 4, original427Prefix53First02SplitCol 5, original427Prefix53First02SplitCol 6, original427Prefix53First02SplitCol 7, original427Prefix53First02SplitCol 8, original427Prefix53First02SplitCol 9, original427Prefix53First02SplitCol 10, original427Prefix53First02SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First02SplitLeaf058_checked, original427Prefix53First02SplitLeaf059_checked, original427Prefix53First02SplitLeaf060_checked, original427Prefix53First02SplitLeaf061_checked, original427Prefix53First02SplitLeaf062_checked, original427Prefix53First02SplitLeaf063_checked, original427Prefix53First02SplitLeaf064_checked, original427Prefix53First02SplitLeaf065_checked, Bool.true_and]

private theorem original427Prefix53First02SplitInternal008_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 4] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 4]).available = [original427Prefix53First02SplitCol 4, original427Prefix53First02SplitCol 5, original427Prefix53First02SplitCol 6, original427Prefix53First02SplitCol 7, original427Prefix53First02SplitCol 8, original427Prefix53First02SplitCol 9, original427Prefix53First02SplitCol 10, original427Prefix53First02SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First02SplitInternal007_checked, original427Prefix53First02SplitLeaf066_checked, original427Prefix53First02SplitLeaf067_checked, original427Prefix53First02SplitLeaf068_checked, original427Prefix53First02SplitLeaf069_checked, original427Prefix53First02SplitLeaf070_checked, original427Prefix53First02SplitLeaf071_checked, original427Prefix53First02SplitLeaf072_checked, Bool.true_and]

private theorem original427Prefix53First02SplitInternal009_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 5] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 5]).available = [original427Prefix53First02SplitCol 5, original427Prefix53First02SplitCol 6, original427Prefix53First02SplitCol 7, original427Prefix53First02SplitCol 8, original427Prefix53First02SplitCol 9, original427Prefix53First02SplitCol 10, original427Prefix53First02SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First02SplitLeaf073_checked, original427Prefix53First02SplitLeaf074_checked, original427Prefix53First02SplitLeaf075_checked, original427Prefix53First02SplitLeaf076_checked, original427Prefix53First02SplitLeaf077_checked, original427Prefix53First02SplitLeaf078_checked, original427Prefix53First02SplitLeaf079_checked, Bool.true_and]

private theorem original427Prefix53First02SplitInternal010_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 6] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 6]).available = [original427Prefix53First02SplitCol 6, original427Prefix53First02SplitCol 7, original427Prefix53First02SplitCol 8, original427Prefix53First02SplitCol 9, original427Prefix53First02SplitCol 10, original427Prefix53First02SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First02SplitLeaf080_checked, original427Prefix53First02SplitLeaf081_checked, original427Prefix53First02SplitLeaf082_checked, original427Prefix53First02SplitLeaf083_checked, original427Prefix53First02SplitLeaf084_checked, original427Prefix53First02SplitLeaf085_checked, Bool.true_and]

private theorem original427Prefix53First02SplitInternal011_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First02SplitCol 2] 6 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First02SplitCol 2]).available = [original427Prefix53First02SplitCol 2, original427Prefix53First02SplitCol 3, original427Prefix53First02SplitCol 4, original427Prefix53First02SplitCol 5, original427Prefix53First02SplitCol 6, original427Prefix53First02SplitCol 7, original427Prefix53First02SplitCol 8, original427Prefix53First02SplitCol 9, original427Prefix53First02SplitCol 10, original427Prefix53First02SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 5) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First02SplitInternal003_checked, original427Prefix53First02SplitInternal006_checked, original427Prefix53First02SplitInternal008_checked, original427Prefix53First02SplitInternal009_checked, original427Prefix53First02SplitInternal010_checked, original427Prefix53First02SplitLeaf086_checked, original427Prefix53First02SplitLeaf087_checked, original427Prefix53First02SplitLeaf088_checked, original427Prefix53First02SplitLeaf089_checked, original427Prefix53First02SplitLeaf090_checked, Bool.true_and]

theorem original427Prefix53First02Split_checked :
    original427OrderedFirstWindow 53 2 1 = true := by
  rw [original427Prefix53First02SplitFirstWindow_eq]
  exact original427Prefix53First02SplitInternal011_checked

#print axioms original427Prefix53First02Split_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
