module

public import FiniteTopologyR865OriginalNoBeat13UnorderedPairSubtree
public import FiniteTopologyR865OriginalNoBeat427OrderedFirstWindow

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixNoBeat
open R490FloorChecks R490FloorChecks.CoverGate WeakDeletionLevelLayouts
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def original427Prefix131First10UnorderedPairSplitCol (j : Nat) : Nat × Nat := (original427PrefixChoices 131).getD j (0,0)

theorem original427Prefix131First10UnorderedPairSplitFirstWindow_eq :
    original427OrderedFirstWindow 131 10 1 =
      originalLargeTopSubtreeCheck 4 2 131 [original427Prefix131First10UnorderedPairSplitCol 10] 6 := by
  have firstWindow :
      (((original427PrefixChoices 131).drop 10).take 1) = [original427Prefix131First10UnorderedPairSplitCol 10] := by
    decide +kernel
  rw [original427OrderedFirstWindow, firstWindow]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rfl

#print axioms original427Prefix131First10UnorderedPairSplitFirstWindow_eq

end FiniteTopology.WeakDeletionAddSixNoBeat
