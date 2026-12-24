module

public import FiniteTopologyR865OriginalNoBeat427Prefix53First04SplitLeaves000
public import FiniteTopologyR865OriginalNoBeat427Prefix53First04SplitLeaves001
public import FiniteTopologyR865OriginalNoBeat427Prefix53First04SplitLeaves002
public import FiniteTopologyR865OriginalNoBeat427Prefix53First04SplitLeaves003
public import FiniteTopologyR865OriginalNoBeat427Prefix53First04SplitLeaves004
public import FiniteTopologyR865OriginalNoBeat427Prefix53First04SplitLeaves005
public import FiniteTopologyR865OriginalNoBeat427Prefix53First04SplitLeaves006

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem original427Prefix53First04SplitInternal000_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First04SplitCol 4, original427Prefix53First04SplitCol 4, original427Prefix53First04SplitCol 4] 4 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First04SplitCol 4, original427Prefix53First04SplitCol 4, original427Prefix53First04SplitCol 4]).available = [original427Prefix53First04SplitCol 4, original427Prefix53First04SplitCol 5, original427Prefix53First04SplitCol 6, original427Prefix53First04SplitCol 7, original427Prefix53First04SplitCol 8, original427Prefix53First04SplitCol 9, original427Prefix53First04SplitCol 10, original427Prefix53First04SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 3) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First04SplitLeaf000_checked, original427Prefix53First04SplitLeaf001_checked, original427Prefix53First04SplitLeaf002_checked, original427Prefix53First04SplitLeaf003_checked, original427Prefix53First04SplitLeaf004_checked, original427Prefix53First04SplitLeaf005_checked, original427Prefix53First04SplitLeaf006_checked, original427Prefix53First04SplitLeaf007_checked, Bool.true_and]

private theorem original427Prefix53First04SplitInternal001_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First04SplitCol 4, original427Prefix53First04SplitCol 4] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First04SplitCol 4, original427Prefix53First04SplitCol 4]).available = [original427Prefix53First04SplitCol 4, original427Prefix53First04SplitCol 5, original427Prefix53First04SplitCol 6, original427Prefix53First04SplitCol 7, original427Prefix53First04SplitCol 8, original427Prefix53First04SplitCol 9, original427Prefix53First04SplitCol 10, original427Prefix53First04SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First04SplitInternal000_checked, original427Prefix53First04SplitLeaf008_checked, original427Prefix53First04SplitLeaf009_checked, original427Prefix53First04SplitLeaf010_checked, original427Prefix53First04SplitLeaf011_checked, original427Prefix53First04SplitLeaf012_checked, original427Prefix53First04SplitLeaf013_checked, original427Prefix53First04SplitLeaf014_checked, Bool.true_and]

private theorem original427Prefix53First04SplitInternal002_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First04SplitCol 4, original427Prefix53First04SplitCol 5] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First04SplitCol 4, original427Prefix53First04SplitCol 5]).available = [original427Prefix53First04SplitCol 5, original427Prefix53First04SplitCol 6, original427Prefix53First04SplitCol 7, original427Prefix53First04SplitCol 8, original427Prefix53First04SplitCol 9, original427Prefix53First04SplitCol 10, original427Prefix53First04SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First04SplitLeaf015_checked, original427Prefix53First04SplitLeaf016_checked, original427Prefix53First04SplitLeaf017_checked, original427Prefix53First04SplitLeaf018_checked, original427Prefix53First04SplitLeaf019_checked, original427Prefix53First04SplitLeaf020_checked, original427Prefix53First04SplitLeaf021_checked, Bool.true_and]

private theorem original427Prefix53First04SplitInternal003_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First04SplitCol 4, original427Prefix53First04SplitCol 6] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First04SplitCol 4, original427Prefix53First04SplitCol 6]).available = [original427Prefix53First04SplitCol 6, original427Prefix53First04SplitCol 7, original427Prefix53First04SplitCol 8, original427Prefix53First04SplitCol 9, original427Prefix53First04SplitCol 10, original427Prefix53First04SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First04SplitLeaf022_checked, original427Prefix53First04SplitLeaf023_checked, original427Prefix53First04SplitLeaf024_checked, original427Prefix53First04SplitLeaf025_checked, original427Prefix53First04SplitLeaf026_checked, original427Prefix53First04SplitLeaf027_checked, Bool.true_and]

private theorem original427Prefix53First04SplitInternal004_checked : originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First04SplitCol 4] 6 = true := by
  have split : (originalLargeTopStateAfter 4 2 53 [original427Prefix53First04SplitCol 4]).available = [original427Prefix53First04SplitCol 4, original427Prefix53First04SplitCol 5, original427Prefix53First04SplitCol 6, original427Prefix53First04SplitCol 7, original427Prefix53First04SplitCol 8, original427Prefix53First04SplitCol 9, original427Prefix53First04SplitCol 10, original427Prefix53First04SplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 5) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix53First04SplitInternal001_checked, original427Prefix53First04SplitInternal002_checked, original427Prefix53First04SplitInternal003_checked, original427Prefix53First04SplitLeaf028_checked, original427Prefix53First04SplitLeaf029_checked, original427Prefix53First04SplitLeaf030_checked, original427Prefix53First04SplitLeaf031_checked, original427Prefix53First04SplitLeaf032_checked, Bool.true_and]

theorem original427Prefix53First04Split_checked :
    original427OrderedFirstWindow 53 4 1 = true := by
  rw [original427Prefix53First04SplitFirstWindow_eq]
  exact original427Prefix53First04SplitInternal004_checked

#print axioms original427Prefix53First04Split_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
