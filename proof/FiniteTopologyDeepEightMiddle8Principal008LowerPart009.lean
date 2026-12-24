module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal008Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal008LowerPart009

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1008⟩, ⟨2048, 1012⟩, ⟨2048, 1016⟩, ⟨2048, 1020⟩, ⟨2048, 2040⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle8Principal008Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal008LowerPart009
