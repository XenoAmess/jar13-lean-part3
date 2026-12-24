module

public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves000
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves001
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves002
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves003
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves004
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves005
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves006
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves007
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves008
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves009
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves010
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves011
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves012
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves013
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves014
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves015
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves016
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves017
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves018
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves019
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves020
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves021
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves022
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves023
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves024
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves025
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves026
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves027
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves028
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves029
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves030
public import FiniteTopologyR865OriginalNoBeat427Prefix53First01SplitLeaves031

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem original427Prefix53First01SplitInternal000_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1] 3 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1]).available = [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 2, original427Prefix53First01SplitCol 3, original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 2) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitLeaf000_checked, original427Prefix53First01SplitLeaf001_checked, original427Prefix53First01SplitLeaf002_checked, original427Prefix53First01SplitLeaf003_checked, original427Prefix53First01SplitLeaf004_checked, original427Prefix53First01SplitLeaf005_checked, original427Prefix53First01SplitLeaf006_checked, original427Prefix53First01SplitLeaf007_checked, original427Prefix53First01SplitLeaf008_checked, original427Prefix53First01SplitLeaf009_checked, original427Prefix53First01SplitLeaf010_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal001_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1]).available = [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 2, original427Prefix53First01SplitCol 3, original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitInternal000_checked, original427Prefix53First01SplitLeaf011_checked, original427Prefix53First01SplitLeaf012_checked, original427Prefix53First01SplitLeaf013_checked, original427Prefix53First01SplitLeaf014_checked, original427Prefix53First01SplitLeaf015_checked, original427Prefix53First01SplitLeaf016_checked, original427Prefix53First01SplitLeaf017_checked, original427Prefix53First01SplitLeaf018_checked, original427Prefix53First01SplitLeaf019_checked, original427Prefix53First01SplitLeaf020_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal002_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 2] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 2]).available = [original427Prefix53First01SplitCol 2, original427Prefix53First01SplitCol 3, original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitLeaf021_checked, original427Prefix53First01SplitLeaf022_checked, original427Prefix53First01SplitLeaf023_checked, original427Prefix53First01SplitLeaf024_checked, original427Prefix53First01SplitLeaf025_checked, original427Prefix53First01SplitLeaf026_checked, original427Prefix53First01SplitLeaf027_checked, original427Prefix53First01SplitLeaf028_checked, original427Prefix53First01SplitLeaf029_checked, original427Prefix53First01SplitLeaf030_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal003_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 3] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 3]).available = [original427Prefix53First01SplitCol 3, original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitLeaf031_checked, original427Prefix53First01SplitLeaf032_checked, original427Prefix53First01SplitLeaf033_checked, original427Prefix53First01SplitLeaf034_checked, original427Prefix53First01SplitLeaf035_checked, original427Prefix53First01SplitLeaf036_checked, original427Prefix53First01SplitLeaf037_checked, original427Prefix53First01SplitLeaf038_checked, original427Prefix53First01SplitLeaf039_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal004_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 4] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 4]).available = [original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitLeaf040_checked, original427Prefix53First01SplitLeaf041_checked, original427Prefix53First01SplitLeaf042_checked, original427Prefix53First01SplitLeaf043_checked, original427Prefix53First01SplitLeaf044_checked, original427Prefix53First01SplitLeaf045_checked, original427Prefix53First01SplitLeaf046_checked, original427Prefix53First01SplitLeaf047_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal005_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 1]).available = [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 2, original427Prefix53First01SplitCol 3, original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitInternal001_checked, original427Prefix53First01SplitInternal002_checked, original427Prefix53First01SplitInternal003_checked, original427Prefix53First01SplitInternal004_checked, original427Prefix53First01SplitLeaf048_checked, original427Prefix53First01SplitLeaf049_checked, original427Prefix53First01SplitLeaf050_checked, original427Prefix53First01SplitLeaf051_checked, original427Prefix53First01SplitLeaf052_checked, original427Prefix53First01SplitLeaf053_checked, original427Prefix53First01SplitLeaf054_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal006_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 2, original427Prefix53First01SplitCol 2] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 2, original427Prefix53First01SplitCol 2]).available = [original427Prefix53First01SplitCol 2, original427Prefix53First01SplitCol 3, original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitLeaf055_checked, original427Prefix53First01SplitLeaf056_checked, original427Prefix53First01SplitLeaf057_checked, original427Prefix53First01SplitLeaf058_checked, original427Prefix53First01SplitLeaf059_checked, original427Prefix53First01SplitLeaf060_checked, original427Prefix53First01SplitLeaf061_checked, original427Prefix53First01SplitLeaf062_checked, original427Prefix53First01SplitLeaf063_checked, original427Prefix53First01SplitLeaf064_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal007_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 2, original427Prefix53First01SplitCol 3] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 2, original427Prefix53First01SplitCol 3]).available = [original427Prefix53First01SplitCol 3, original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitLeaf065_checked, original427Prefix53First01SplitLeaf066_checked, original427Prefix53First01SplitLeaf067_checked, original427Prefix53First01SplitLeaf068_checked, original427Prefix53First01SplitLeaf069_checked, original427Prefix53First01SplitLeaf070_checked, original427Prefix53First01SplitLeaf071_checked, original427Prefix53First01SplitLeaf072_checked, original427Prefix53First01SplitLeaf073_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal008_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 2, original427Prefix53First01SplitCol 4] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 2, original427Prefix53First01SplitCol 4]).available = [original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitLeaf074_checked, original427Prefix53First01SplitLeaf075_checked, original427Prefix53First01SplitLeaf076_checked, original427Prefix53First01SplitLeaf077_checked, original427Prefix53First01SplitLeaf078_checked, original427Prefix53First01SplitLeaf079_checked, original427Prefix53First01SplitLeaf080_checked, original427Prefix53First01SplitLeaf081_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal009_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 2] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 2]).available = [original427Prefix53First01SplitCol 2, original427Prefix53First01SplitCol 3, original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitInternal006_checked, original427Prefix53First01SplitInternal007_checked, original427Prefix53First01SplitInternal008_checked, original427Prefix53First01SplitLeaf082_checked, original427Prefix53First01SplitLeaf083_checked, original427Prefix53First01SplitLeaf084_checked, original427Prefix53First01SplitLeaf085_checked, original427Prefix53First01SplitLeaf086_checked, original427Prefix53First01SplitLeaf087_checked, original427Prefix53First01SplitLeaf088_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal010_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 3, original427Prefix53First01SplitCol 3] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 3, original427Prefix53First01SplitCol 3]).available = [original427Prefix53First01SplitCol 3, original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitLeaf089_checked, original427Prefix53First01SplitLeaf090_checked, original427Prefix53First01SplitLeaf091_checked, original427Prefix53First01SplitLeaf092_checked, original427Prefix53First01SplitLeaf093_checked, original427Prefix53First01SplitLeaf094_checked, original427Prefix53First01SplitLeaf095_checked, original427Prefix53First01SplitLeaf096_checked, original427Prefix53First01SplitLeaf097_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal011_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 3, original427Prefix53First01SplitCol 4] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 3, original427Prefix53First01SplitCol 4]).available = [original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitLeaf098_checked, original427Prefix53First01SplitLeaf099_checked, original427Prefix53First01SplitLeaf100_checked, original427Prefix53First01SplitLeaf101_checked, original427Prefix53First01SplitLeaf102_checked, original427Prefix53First01SplitLeaf103_checked, original427Prefix53First01SplitLeaf104_checked, original427Prefix53First01SplitLeaf105_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal012_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 3] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 3]).available = [original427Prefix53First01SplitCol 3, original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitInternal010_checked, original427Prefix53First01SplitInternal011_checked, original427Prefix53First01SplitLeaf106_checked, original427Prefix53First01SplitLeaf107_checked, original427Prefix53First01SplitLeaf108_checked, original427Prefix53First01SplitLeaf109_checked, original427Prefix53First01SplitLeaf110_checked, original427Prefix53First01SplitLeaf111_checked, original427Prefix53First01SplitLeaf112_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal013_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 4] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 4]).available = [original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitLeaf113_checked, original427Prefix53First01SplitLeaf114_checked, original427Prefix53First01SplitLeaf115_checked, original427Prefix53First01SplitLeaf116_checked, original427Prefix53First01SplitLeaf117_checked, original427Prefix53First01SplitLeaf118_checked, original427Prefix53First01SplitLeaf119_checked, original427Prefix53First01SplitLeaf120_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal014_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 4] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 4]).available = [original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitInternal013_checked, original427Prefix53First01SplitLeaf121_checked, original427Prefix53First01SplitLeaf122_checked, original427Prefix53First01SplitLeaf123_checked, original427Prefix53First01SplitLeaf124_checked, original427Prefix53First01SplitLeaf125_checked, original427Prefix53First01SplitLeaf126_checked, original427Prefix53First01SplitLeaf127_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal015_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 5] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 5]).available = [original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitLeaf128_checked, original427Prefix53First01SplitLeaf129_checked, original427Prefix53First01SplitLeaf130_checked, original427Prefix53First01SplitLeaf131_checked, original427Prefix53First01SplitLeaf132_checked, original427Prefix53First01SplitLeaf133_checked, original427Prefix53First01SplitLeaf134_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal016_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 6] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 6]).available = [original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitLeaf135_checked, original427Prefix53First01SplitLeaf136_checked, original427Prefix53First01SplitLeaf137_checked, original427Prefix53First01SplitLeaf138_checked, original427Prefix53First01SplitLeaf139_checked, original427Prefix53First01SplitLeaf140_checked, Bool.true_and]

private theorem original427Prefix53First01SplitInternal017_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First01SplitCol 1] 6 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First01SplitCol 1]).available = [original427Prefix53First01SplitCol 1, original427Prefix53First01SplitCol 2, original427Prefix53First01SplitCol 3, original427Prefix53First01SplitCol 4, original427Prefix53First01SplitCol 5, original427Prefix53First01SplitCol 6, original427Prefix53First01SplitCol 7, original427Prefix53First01SplitCol 8, original427Prefix53First01SplitCol 9, original427Prefix53First01SplitCol 10, original427Prefix53First01SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 5) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First01SplitInternal005_checked, original427Prefix53First01SplitInternal009_checked, original427Prefix53First01SplitInternal012_checked, original427Prefix53First01SplitInternal014_checked, original427Prefix53First01SplitInternal015_checked, original427Prefix53First01SplitInternal016_checked, original427Prefix53First01SplitLeaf141_checked, original427Prefix53First01SplitLeaf142_checked, original427Prefix53First01SplitLeaf143_checked, original427Prefix53First01SplitLeaf144_checked, original427Prefix53First01SplitLeaf145_checked, Bool.true_and]

theorem original427Prefix53First01Split_checked :
    original427OrderedFirstWindow 53 1 1 = true := by
  rw [original427Prefix53First01SplitFirstWindow_eq]
  exact original427Prefix53First01SplitInternal017_checked

#print axioms original427Prefix53First01Split_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
