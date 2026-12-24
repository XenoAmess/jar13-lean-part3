module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle7Principal006Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle7Principal006LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1520⟩, ⟨2048, 1524⟩, ⟨2048, 1528⟩, ⟨2048, 1532⟩, ⟨2048, 2032⟩, ⟨2048, 2036⟩, ⟨2048, 2040⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle7Principal006Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle7Principal006LowerPart004
