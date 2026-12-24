module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle7Principal024Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle7Principal024LowerPart002

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1408⟩, ⟨2048, 1412⟩, ⟨2048, 1416⟩, ⟨2048, 1420⟩, ⟨2048, 1424⟩, ⟨2048, 1428⟩, ⟨2048, 1432⟩, ⟨2048, 1436⟩, ⟨2048, 1440⟩, ⟨2048, 1444⟩, ⟨2048, 1448⟩, ⟨2048, 1452⟩, ⟨2048, 1456⟩, ⟨2048, 1460⟩, ⟨2048, 1464⟩, ⟨2048, 1468⟩, ⟨2048, 1472⟩, ⟨2048, 1476⟩, ⟨2048, 1480⟩, ⟨2048, 1484⟩, ⟨2048, 1488⟩, ⟨2048, 1492⟩, ⟨2048, 1496⟩, ⟨2048, 1500⟩, ⟨2048, 1504⟩, ⟨2048, 1508⟩, ⟨2048, 1512⟩, ⟨2048, 1516⟩, ⟨2048, 1520⟩, ⟨2048, 1524⟩, ⟨2048, 1528⟩, ⟨2048, 1532⟩]

theorem checked : items.all Middle7Principal024Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle7Principal024LowerPart002
