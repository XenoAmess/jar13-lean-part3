module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle6Principal007Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle6Principal007LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1276⟩, ⟨2048, 1532⟩, ⟨2048, 1788⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle6Principal007Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle6Principal007LowerPart004
