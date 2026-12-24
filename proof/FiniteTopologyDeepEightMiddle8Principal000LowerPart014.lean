module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal000Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal000LowerPart014

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1568⟩, ⟨2048, 1572⟩, ⟨2048, 1576⟩, ⟨2048, 1580⟩, ⟨2048, 1584⟩, ⟨2048, 1588⟩, ⟨2048, 1592⟩, ⟨2048, 1596⟩, ⟨2048, 1600⟩, ⟨2048, 1604⟩, ⟨2048, 1608⟩, ⟨2048, 1612⟩, ⟨2048, 1616⟩, ⟨2048, 1620⟩, ⟨2048, 1624⟩, ⟨2048, 1628⟩, ⟨2048, 1632⟩, ⟨2048, 1636⟩, ⟨2048, 1640⟩, ⟨2048, 1644⟩, ⟨2048, 1648⟩, ⟨2048, 1652⟩, ⟨2048, 1656⟩, ⟨2048, 1660⟩, ⟨2048, 1664⟩, ⟨2048, 1668⟩, ⟨2048, 1672⟩, ⟨2048, 1676⟩]

theorem checked : items.all Middle8Principal000Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal000LowerPart014
