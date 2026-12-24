module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle6Principal026Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle6Principal026UpperPart000

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨0, 3324⟩]

theorem checked : items.all Middle6Principal026Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle6Principal026UpperPart000
