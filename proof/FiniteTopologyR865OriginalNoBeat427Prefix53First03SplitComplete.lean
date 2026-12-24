module

public import FiniteTopologyR865OriginalNoBeat427Prefix53First03SplitLeaves000
public import FiniteTopologyR865OriginalNoBeat427Prefix53First03SplitLeaves001
public import FiniteTopologyR865OriginalNoBeat427Prefix53First03SplitLeaves002
public import FiniteTopologyR865OriginalNoBeat427Prefix53First03SplitLeaves003
public import FiniteTopologyR865OriginalNoBeat427Prefix53First03SplitLeaves004
public import FiniteTopologyR865OriginalNoBeat427Prefix53First03SplitLeaves005
public import FiniteTopologyR865OriginalNoBeat427Prefix53First03SplitLeaves006
public import FiniteTopologyR865OriginalNoBeat427Prefix53First03SplitLeaves007
public import FiniteTopologyR865OriginalNoBeat427Prefix53First03SplitLeaves008
public import FiniteTopologyR865OriginalNoBeat427Prefix53First03SplitLeaves009
public import FiniteTopologyR865OriginalNoBeat427Prefix53First03SplitLeaves010
public import FiniteTopologyR865OriginalNoBeat427Prefix53First03SplitLeaves011

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem original427Prefix53First03SplitInternal000_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 3] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 3]).available = [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 4, original427Prefix53First03SplitCol 5, original427Prefix53First03SplitCol 6, original427Prefix53First03SplitCol 7, original427Prefix53First03SplitCol 8, original427Prefix53First03SplitCol 9, original427Prefix53First03SplitCol 10, original427Prefix53First03SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First03SplitLeaf000_checked, original427Prefix53First03SplitLeaf001_checked, original427Prefix53First03SplitLeaf002_checked, original427Prefix53First03SplitLeaf003_checked, original427Prefix53First03SplitLeaf004_checked, original427Prefix53First03SplitLeaf005_checked, original427Prefix53First03SplitLeaf006_checked, original427Prefix53First03SplitLeaf007_checked, original427Prefix53First03SplitLeaf008_checked, Bool.true_and]

private theorem original427Prefix53First03SplitInternal001_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 4] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 4]).available = [original427Prefix53First03SplitCol 4, original427Prefix53First03SplitCol 5, original427Prefix53First03SplitCol 6, original427Prefix53First03SplitCol 7, original427Prefix53First03SplitCol 8, original427Prefix53First03SplitCol 9, original427Prefix53First03SplitCol 10, original427Prefix53First03SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First03SplitLeaf009_checked, original427Prefix53First03SplitLeaf010_checked, original427Prefix53First03SplitLeaf011_checked, original427Prefix53First03SplitLeaf012_checked, original427Prefix53First03SplitLeaf013_checked, original427Prefix53First03SplitLeaf014_checked, original427Prefix53First03SplitLeaf015_checked, original427Prefix53First03SplitLeaf016_checked, Bool.true_and]

private theorem original427Prefix53First03SplitInternal002_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 3] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 3]).available = [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 4, original427Prefix53First03SplitCol 5, original427Prefix53First03SplitCol 6, original427Prefix53First03SplitCol 7, original427Prefix53First03SplitCol 8, original427Prefix53First03SplitCol 9, original427Prefix53First03SplitCol 10, original427Prefix53First03SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First03SplitInternal000_checked, original427Prefix53First03SplitInternal001_checked, original427Prefix53First03SplitLeaf017_checked, original427Prefix53First03SplitLeaf018_checked, original427Prefix53First03SplitLeaf019_checked, original427Prefix53First03SplitLeaf020_checked, original427Prefix53First03SplitLeaf021_checked, original427Prefix53First03SplitLeaf022_checked, original427Prefix53First03SplitLeaf023_checked, Bool.true_and]

private theorem original427Prefix53First03SplitInternal003_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 4, original427Prefix53First03SplitCol 4] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 4, original427Prefix53First03SplitCol 4]).available = [original427Prefix53First03SplitCol 4, original427Prefix53First03SplitCol 5, original427Prefix53First03SplitCol 6, original427Prefix53First03SplitCol 7, original427Prefix53First03SplitCol 8, original427Prefix53First03SplitCol 9, original427Prefix53First03SplitCol 10, original427Prefix53First03SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First03SplitLeaf024_checked, original427Prefix53First03SplitLeaf025_checked, original427Prefix53First03SplitLeaf026_checked, original427Prefix53First03SplitLeaf027_checked, original427Prefix53First03SplitLeaf028_checked, original427Prefix53First03SplitLeaf029_checked, original427Prefix53First03SplitLeaf030_checked, original427Prefix53First03SplitLeaf031_checked, Bool.true_and]

private theorem original427Prefix53First03SplitInternal004_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 4] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 4]).available = [original427Prefix53First03SplitCol 4, original427Prefix53First03SplitCol 5, original427Prefix53First03SplitCol 6, original427Prefix53First03SplitCol 7, original427Prefix53First03SplitCol 8, original427Prefix53First03SplitCol 9, original427Prefix53First03SplitCol 10, original427Prefix53First03SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First03SplitInternal003_checked, original427Prefix53First03SplitLeaf032_checked, original427Prefix53First03SplitLeaf033_checked, original427Prefix53First03SplitLeaf034_checked, original427Prefix53First03SplitLeaf035_checked, original427Prefix53First03SplitLeaf036_checked, original427Prefix53First03SplitLeaf037_checked, original427Prefix53First03SplitLeaf038_checked, Bool.true_and]

private theorem original427Prefix53First03SplitInternal005_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 5] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 5]).available = [original427Prefix53First03SplitCol 5, original427Prefix53First03SplitCol 6, original427Prefix53First03SplitCol 7, original427Prefix53First03SplitCol 8, original427Prefix53First03SplitCol 9, original427Prefix53First03SplitCol 10, original427Prefix53First03SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First03SplitLeaf039_checked, original427Prefix53First03SplitLeaf040_checked, original427Prefix53First03SplitLeaf041_checked, original427Prefix53First03SplitLeaf042_checked, original427Prefix53First03SplitLeaf043_checked, original427Prefix53First03SplitLeaf044_checked, original427Prefix53First03SplitLeaf045_checked, Bool.true_and]

private theorem original427Prefix53First03SplitInternal006_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 6] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 6]).available = [original427Prefix53First03SplitCol 6, original427Prefix53First03SplitCol 7, original427Prefix53First03SplitCol 8, original427Prefix53First03SplitCol 9, original427Prefix53First03SplitCol 10, original427Prefix53First03SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First03SplitLeaf046_checked, original427Prefix53First03SplitLeaf047_checked, original427Prefix53First03SplitLeaf048_checked, original427Prefix53First03SplitLeaf049_checked, original427Prefix53First03SplitLeaf050_checked, original427Prefix53First03SplitLeaf051_checked, Bool.true_and]

private theorem original427Prefix53First03SplitInternal007_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First03SplitCol 3] 6 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First03SplitCol 3]).available = [original427Prefix53First03SplitCol 3, original427Prefix53First03SplitCol 4, original427Prefix53First03SplitCol 5, original427Prefix53First03SplitCol 6, original427Prefix53First03SplitCol 7, original427Prefix53First03SplitCol 8, original427Prefix53First03SplitCol 9, original427Prefix53First03SplitCol 10, original427Prefix53First03SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 5) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First03SplitInternal002_checked, original427Prefix53First03SplitInternal004_checked, original427Prefix53First03SplitInternal005_checked, original427Prefix53First03SplitInternal006_checked, original427Prefix53First03SplitLeaf052_checked, original427Prefix53First03SplitLeaf053_checked, original427Prefix53First03SplitLeaf054_checked, original427Prefix53First03SplitLeaf055_checked, original427Prefix53First03SplitLeaf056_checked, Bool.true_and]

theorem original427Prefix53First03Split_checked :
    original427OrderedFirstWindow 53 3 1 = true := by
  rw [original427Prefix53First03SplitFirstWindow_eq]
  exact original427Prefix53First03SplitInternal007_checked

#print axioms original427Prefix53First03Split_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
