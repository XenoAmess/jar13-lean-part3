module

public import FiniteTopologyR865OriginalNoBeat13RosterSubtree
public import FiniteTopologyR865OriginalNoBeat427OrderedFirstWindow

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original427Prefix093First06RosterSplitCol (j : Nat) : Nat × Nat := (original427PrefixChoices 93).getD j (0,0)

theorem original427Prefix093First06RosterSplitFirstWindow_eq :
    original427OrderedFirstWindow 93 6 1 =
      originalLargeTopSubtreeCheck 4 2 93 [original427Prefix093First06RosterSplitCol 6] 6 := by
  have firstWindow :
      (((original427PrefixChoices 93).drop 6).take 1) = [original427Prefix093First06RosterSplitCol 6] := by
    decide +kernel
  rw [original427OrderedFirstWindow, firstWindow]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rfl

#print axioms original427Prefix093First06RosterSplitFirstWindow_eq

end FiniteTopology.WeakDeletionAddSixNoBeat
