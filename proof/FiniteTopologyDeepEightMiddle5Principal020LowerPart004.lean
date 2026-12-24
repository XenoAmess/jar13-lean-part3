module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle5Principal020Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal020LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1916⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle5Principal020Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle5Principal020LowerPart004
