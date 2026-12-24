module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle5Principal025Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal025LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 2040⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle5Principal025Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle5Principal025LowerPart004
