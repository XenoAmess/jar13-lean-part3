module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle6Principal017Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle6Principal017UpperPart000

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨0, 4092⟩]

theorem checked : items.all Middle6Principal017Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle6Principal017UpperPart000
