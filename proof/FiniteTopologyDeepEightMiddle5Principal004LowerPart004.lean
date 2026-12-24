module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle5Principal004Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal004LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1136⟩, ⟨2048, 1140⟩, ⟨2048, 1144⟩, ⟨2048, 1148⟩, ⟨2048, 1264⟩, ⟨2048, 1268⟩, ⟨2048, 1272⟩, ⟨2048, 1276⟩, ⟨2048, 1392⟩, ⟨2048, 1396⟩, ⟨2048, 1400⟩, ⟨2048, 1404⟩, ⟨2048, 1520⟩, ⟨2048, 1524⟩, ⟨2048, 1528⟩, ⟨2048, 1532⟩, ⟨2048, 1648⟩, ⟨2048, 1652⟩, ⟨2048, 1656⟩, ⟨2048, 1660⟩, ⟨2048, 1776⟩, ⟨2048, 1780⟩, ⟨2048, 1784⟩, ⟨2048, 1788⟩, ⟨2048, 1904⟩, ⟨2048, 1908⟩, ⟨2048, 1912⟩, ⟨2048, 1916⟩, ⟨2048, 2032⟩, ⟨2048, 2036⟩, ⟨2048, 2040⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle5Principal004Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle5Principal004LowerPart004
