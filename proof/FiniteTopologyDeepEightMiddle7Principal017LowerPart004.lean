module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle7Principal017Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle7Principal017LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 2040⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle7Principal017Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle7Principal017LowerPart004
