module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal003Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal003UpperPart000

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨0, 4092⟩]

theorem checked : items.all Middle8Principal003Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal003UpperPart000
