module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle5Principal014Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal014LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1660⟩, ⟨2048, 1788⟩, ⟨2048, 1916⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle5Principal014Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle5Principal014LowerPart004
