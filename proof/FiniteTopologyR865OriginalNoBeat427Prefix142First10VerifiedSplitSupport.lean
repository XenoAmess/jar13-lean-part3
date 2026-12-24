module

public import FiniteTopologyR865OriginalNoBeat13EarlySubtreeGate
public import FiniteTopologyR865OriginalNoBeat427OrderedFirstWindow

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original427Prefix142First10VerifiedSplitCol (j : Nat) : Nat × Nat := (original427PrefixChoices 142).getD j (0,0)

theorem original427Prefix142First10VerifiedSplitFirstWindow_eq :
    original427OrderedFirstWindow 142 10 1 =
      originalLargeTopSubtreeCheck 4 2 142 [original427Prefix142First10VerifiedSplitCol 10] 6 := by
  have firstWindow :
      (((original427PrefixChoices 142).drop 10).take 1) = [original427Prefix142First10VerifiedSplitCol 10] := by
    decide +kernel
  rw [original427OrderedFirstWindow, firstWindow]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rfl

#print axioms original427Prefix142First10VerifiedSplitFirstWindow_eq

end FiniteTopology.WeakDeletionAddSixNoBeat
