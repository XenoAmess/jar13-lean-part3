module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle7Principal005Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle7Principal005UpperPart000

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨0, 4092⟩]

theorem checked : items.all Middle7Principal005Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle7Principal005UpperPart000
