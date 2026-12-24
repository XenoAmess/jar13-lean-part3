module

public import FiniteTopologyR490NoBeat426ArchivedPrefixCheck
public import FiniteTopologyR490CoverGateChoiceAssembly

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate WeakDeletionLevelLayouts

def archive426IndexOneChoices : List (Nat × Nat) :=
  (nextMasks (original426Base 1)).map fun col => (col, immediatePredecessors (original426Base 1) col)

def archive426IndexOneState : CoverState :=
  (coverColumns (original426Base 1) (original426Base 1)).foldl CoverState.add initialCoverState

def archive426IndexOneTest (tops : List Nat) : Bool :=
  noBeatCheckFast 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
    (rowsFromLowerFast 12 (original426Base 1 ++ tops))

theorem archive426IndexOneBase : original426Base 1 = [0, 0, 0, 0, 3, 5] := by
  decide +kernel

theorem archive426IndexOneAddress :
    (((prefixes 4 2).toArray.extract 0 14)[1]?) = some (original426Base 1) := by
  decide +kernel

#print axioms archive426IndexOneBase
#print axioms archive426IndexOneAddress

end FiniteTopology.R490FloorChecks
