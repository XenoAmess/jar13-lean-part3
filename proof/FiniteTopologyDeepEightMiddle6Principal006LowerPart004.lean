module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle6Principal006Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle6Principal006LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1272⟩, ⟨2048, 1276⟩, ⟨2048, 1528⟩, ⟨2048, 1532⟩, ⟨2048, 1784⟩, ⟨2048, 1788⟩, ⟨2048, 2040⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle6Principal006Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle6Principal006LowerPart004
