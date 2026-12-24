module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle5Principal006Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal006LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1148⟩, ⟨2048, 1276⟩, ⟨2048, 1404⟩, ⟨2048, 1532⟩, ⟨2048, 1660⟩, ⟨2048, 1788⟩, ⟨2048, 1916⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle5Principal006Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle5Principal006LowerPart004
