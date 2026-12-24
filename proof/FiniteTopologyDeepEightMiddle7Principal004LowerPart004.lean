module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle7Principal004Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle7Principal004LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1472⟩, ⟨2048, 1476⟩, ⟨2048, 1480⟩, ⟨2048, 1484⟩, ⟨2048, 1488⟩, ⟨2048, 1492⟩, ⟨2048, 1496⟩, ⟨2048, 1500⟩, ⟨2048, 1504⟩, ⟨2048, 1508⟩, ⟨2048, 1512⟩, ⟨2048, 1516⟩, ⟨2048, 1520⟩, ⟨2048, 1524⟩, ⟨2048, 1528⟩, ⟨2048, 1532⟩, ⟨2048, 1984⟩, ⟨2048, 1988⟩, ⟨2048, 1992⟩, ⟨2048, 1996⟩, ⟨2048, 2000⟩, ⟨2048, 2004⟩, ⟨2048, 2008⟩, ⟨2048, 2012⟩, ⟨2048, 2016⟩, ⟨2048, 2020⟩, ⟨2048, 2024⟩, ⟨2048, 2028⟩, ⟨2048, 2032⟩, ⟨2048, 2036⟩, ⟨2048, 2040⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle7Principal004Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle7Principal004LowerPart004
