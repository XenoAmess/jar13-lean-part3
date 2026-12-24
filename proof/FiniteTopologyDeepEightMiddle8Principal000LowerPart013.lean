module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal000Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal000LowerPart013

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1456⟩, ⟨2048, 1460⟩, ⟨2048, 1464⟩, ⟨2048, 1468⟩, ⟨2048, 1472⟩, ⟨2048, 1476⟩, ⟨2048, 1480⟩, ⟨2048, 1484⟩, ⟨2048, 1488⟩, ⟨2048, 1492⟩, ⟨2048, 1496⟩, ⟨2048, 1500⟩, ⟨2048, 1504⟩, ⟨2048, 1508⟩, ⟨2048, 1512⟩, ⟨2048, 1516⟩, ⟨2048, 1520⟩, ⟨2048, 1524⟩, ⟨2048, 1528⟩, ⟨2048, 1532⟩, ⟨2048, 1536⟩, ⟨2048, 1540⟩, ⟨2048, 1544⟩, ⟨2048, 1548⟩, ⟨2048, 1552⟩, ⟨2048, 1556⟩, ⟨2048, 1560⟩, ⟨2048, 1564⟩]

theorem checked : items.all Middle8Principal000Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal000LowerPart013
