module

public import FiniteTopologyR865Original308StructuralLayout

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open WeakDeletionLevelLayouts

def original308PendingAddresses : List Nat :=
  let original := (layouts 3 0 8).toArray
  (List.range original.size).filter fun i =>
    original[i]?.any fun row => !original308StructuralSkip row

set_option maxRecDepth 28000 in
#reduce original308PendingAddresses

end FiniteTopology.WeakDeletionAddSixTwoBeat
