module

public import FiniteTopologyR865OriginalNoBeat13RosterSubtree
public import FiniteTopologyR865OriginalNoBeat427OrderedFirstWindow

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original427Prefix093First11RosterSplitCol (j : Nat) : Nat × Nat := (original427PrefixChoices 93).getD j (0,0)

theorem original427Prefix093First11RosterSplitFirstWindow_eq :
    original427OrderedFirstWindow 93 11 1 =
      originalLargeTopSubtreeCheck 4 2 93 [original427Prefix093First11RosterSplitCol 11] 6 := by
  have firstWindow :
      (((original427PrefixChoices 93).drop 11).take 1) = [original427Prefix093First11RosterSplitCol 11] := by
    decide +kernel
  rw [original427OrderedFirstWindow, firstWindow]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rfl

#print axioms original427Prefix093First11RosterSplitFirstWindow_eq

end FiniteTopology.WeakDeletionAddSixNoBeat
