module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle6Principal022Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle6Principal022LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 2040⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle6Principal022Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle6Principal022LowerPart004
