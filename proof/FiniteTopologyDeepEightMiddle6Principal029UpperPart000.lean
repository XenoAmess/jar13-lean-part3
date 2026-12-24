module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle6Principal029Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle6Principal029UpperPart000

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨0, 3324⟩]

theorem checked : items.all Middle6Principal029Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle6Principal029UpperPart000
