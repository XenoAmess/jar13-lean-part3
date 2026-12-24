module

public import FiniteTopologyR865OriginalNoBeat13OrderedTopSubtrees
public import FiniteTopologyR865OriginalNoBeat427OrderedFirstWindow

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original427Prefix53First02SplitCol (j : Nat) : Nat × Nat := (original427PrefixChoices 53).getD j (0,0)

theorem original427Prefix53First02SplitFirstWindow_eq :
    original427OrderedFirstWindow 53 2 1 =
      originalLargeTopSubtreeCheck 4 2 53 [original427Prefix53First02SplitCol 2] 6 := by
  have firstWindow :
      (((original427PrefixChoices 53).drop 2).take 1) = [original427Prefix53First02SplitCol 2] := by
    decide +kernel
  rw [original427OrderedFirstWindow, firstWindow]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rfl

#print axioms original427Prefix53First02SplitFirstWindow_eq

end FiniteTopology.WeakDeletionAddSixNoBeat
