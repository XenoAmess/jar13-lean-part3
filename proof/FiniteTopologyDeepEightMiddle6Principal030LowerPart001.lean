module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle6Principal030Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle6Principal030LowerPart001

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1248⟩, ⟨2048, 1252⟩, ⟨2048, 1256⟩, ⟨2048, 1260⟩, ⟨2048, 1264⟩, ⟨2048, 1268⟩, ⟨2048, 1272⟩, ⟨2048, 1276⟩]

theorem checked : items.all Middle6Principal030Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle6Principal030LowerPart001
