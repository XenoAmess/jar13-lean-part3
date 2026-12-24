module

public import FiniteTopologyR865OriginalNoBeat427Prefix142First06VerifiedSplitLeaves000

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem original427Prefix142First06VerifiedSplitInternal000_checked : originalLargeTopSubtreeCheck 4 2 142 [original427Prefix142First06VerifiedSplitCol 6, original427Prefix142First06VerifiedSplitCol 6] 5 = true := by
  have split : (originalLargeTopStateAfter 4 2 142 [original427Prefix142First06VerifiedSplitCol 6, original427Prefix142First06VerifiedSplitCol 6]).available = [original427Prefix142First06VerifiedSplitCol 6, original427Prefix142First06VerifiedSplitCol 7, original427Prefix142First06VerifiedSplitCol 8, original427Prefix142First06VerifiedSplitCol 9, original427Prefix142First06VerifiedSplitCol 10, original427Prefix142First06VerifiedSplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 4) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix142First06VerifiedSplitLeaf000_checked, original427Prefix142First06VerifiedSplitLeaf001_checked, original427Prefix142First06VerifiedSplitLeaf002_checked, original427Prefix142First06VerifiedSplitLeaf003_checked, original427Prefix142First06VerifiedSplitLeaf004_checked, original427Prefix142First06VerifiedSplitLeaf005_checked, Bool.true_and]

private theorem original427Prefix142First06VerifiedSplitInternal001_checked : originalLargeTopSubtreeCheck 4 2 142 [original427Prefix142First06VerifiedSplitCol 6] 6 = true := by
  have split : (originalLargeTopStateAfter 4 2 142 [original427Prefix142First06VerifiedSplitCol 6]).available = [original427Prefix142First06VerifiedSplitCol 6, original427Prefix142First06VerifiedSplitCol 7, original427Prefix142First06VerifiedSplitCol 8, original427Prefix142First06VerifiedSplitCol 9, original427Prefix142First06VerifiedSplitCol 10, original427Prefix142First06VerifiedSplitCol 11] := by
    decide +kernel
  rw [original_large_top_subtree_step (k := 5) (by decide), split]
  simp only [List.all_cons, List.all_nil, List.cons_append, List.nil_append, original427Prefix142First06VerifiedSplitInternal000_checked, original427Prefix142First06VerifiedSplitLeaf006_checked, original427Prefix142First06VerifiedSplitLeaf007_checked, original427Prefix142First06VerifiedSplitLeaf008_checked, original427Prefix142First06VerifiedSplitLeaf009_checked, original427Prefix142First06VerifiedSplitLeaf010_checked, Bool.true_and]

theorem original427Prefix142First06VerifiedSplit_checked :
    original427OrderedFirstWindow 142 6 1 = true := by
  rw [original427Prefix142First06VerifiedSplitFirstWindow_eq]
  exact original427Prefix142First06VerifiedSplitInternal001_checked

#print axioms original427Prefix142First06VerifiedSplit_checked

end FiniteTopology.WeakDeletionAddSixNoBeat
