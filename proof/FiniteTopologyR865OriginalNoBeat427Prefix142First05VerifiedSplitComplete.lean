module

public import FiniteTopologyR865OriginalNoBeat427Prefix142First05VerifiedSplitLeaves000
public import FiniteTopologyR865OriginalNoBeat427Prefix142First05VerifiedSplitLeaves001

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem original427Prefix142First05VerifiedSplitInternal000_checked : originalLargeTopSubtreeCheck 4 2 142 [original427Prefix142First05VerifiedSplitCol 5, original427Prefix142First05VerifiedSplitCol 5] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 142 [original427Prefix142First05VerifiedSplitCol 5, original427Prefix142First05VerifiedSplitCol 5]).available = [original427Prefix142First05VerifiedSplitCol 5, original427Prefix142First05VerifiedSplitCol 6, original427Prefix142First05VerifiedSplitCol 7, original427Prefix142First05VerifiedSplitCol 8, original427Prefix142First05VerifiedSplitCol 9, original427Prefix142First05VerifiedSplitCol 10, original427Prefix142First05VerifiedSplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix142First05VerifiedSplitLeaf000_checked, original427Prefix142First05VerifiedSplitLeaf001_checked, original427Prefix142First05VerifiedSplitLeaf002_checked, original427Prefix142First05VerifiedSplitLeaf003_checked, original427Prefix142First05VerifiedSplitLeaf004_checked, original427Prefix142First05VerifiedSplitLeaf005_checked, original427Prefix142First05VerifiedSplitLeaf006_checked, Bool.true_and]

private theorem original427Prefix142First05VerifiedSplitInternal001_checked : originalLargeTopSubtreeCheck 4 2 142 [original427Prefix142First05VerifiedSplitCol 5, original427Prefix142First05VerifiedSplitCol 6] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 142 [original427Prefix142First05VerifiedSplitCol 5, original427Prefix142First05VerifiedSplitCol 6]).available = [original427Prefix142First05VerifiedSplitCol 6, original427Prefix142First05VerifiedSplitCol 7, original427Prefix142First05VerifiedSplitCol 8, original427Prefix142First05VerifiedSplitCol 9, original427Prefix142First05VerifiedSplitCol 10, original427Prefix142First05VerifiedSplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix142First05VerifiedSplitLeaf007_checked, original427Prefix142First05VerifiedSplitLeaf008_checked, original427Prefix142First05VerifiedSplitLeaf009_checked, original427Prefix142First05VerifiedSplitLeaf010_checked, original427Prefix142First05VerifiedSplitLeaf011_checked, original427Prefix142First05VerifiedSplitLeaf012_checked, Bool.true_and]

private theorem original427Prefix142First05VerifiedSplitInternal002_checked : originalLargeTopSubtreeCheck 4 2 142 [original427Prefix142First05VerifiedSplitCol 5] 6 = true := by
  have split : (originalLargeTopStateAfter 4 2 142 [original427Prefix142First05VerifiedSplitCol 5]).available = [original427Prefix142First05VerifiedSplitCol 5, original427Prefix142First05VerifiedSplitCol 6, original427Prefix142First05VerifiedSplitCol 7, original427Prefix142First05VerifiedSplitCol 8, original427Prefix142First05VerifiedSplitCol 9, original427Prefix142First05VerifiedSplitCol 10, original427Prefix142First05VerifiedSplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 5) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix142First05VerifiedSplitInternal000_checked, original427Prefix142First05VerifiedSplitInternal001_checked, original427Prefix142First05VerifiedSplitLeaf013_checked, original427Prefix142First05VerifiedSplitLeaf014_checked, original427Prefix142First05VerifiedSplitLeaf015_checked, original427Prefix142First05VerifiedSplitLeaf016_checked, original427Prefix142First05VerifiedSplitLeaf017_checked, Bool.true_and]

theorem original427Prefix142First05VerifiedSplit_checked :
    original427OrderedFirstWindow 142 5 1 = true := by
  rw [original427Prefix142First05VerifiedSplitFirstWindow_eq]
  exact original427Prefix142First05VerifiedSplitInternal002_checked

#print axioms original427Prefix142First05VerifiedSplit_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
