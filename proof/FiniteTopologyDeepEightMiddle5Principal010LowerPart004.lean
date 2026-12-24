module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle5Principal010Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal010LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1600⟩, ⟨2048, 1604⟩, ⟨2048, 1608⟩, ⟨2048, 1612⟩, ⟨2048, 1616⟩, ⟨2048, 1620⟩, ⟨2048, 1624⟩, ⟨2048, 1628⟩, ⟨2048, 1632⟩, ⟨2048, 1636⟩, ⟨2048, 1640⟩, ⟨2048, 1644⟩, ⟨2048, 1648⟩, ⟨2048, 1652⟩, ⟨2048, 1656⟩, ⟨2048, 1660⟩, ⟨2048, 1728⟩, ⟨2048, 1732⟩, ⟨2048, 1736⟩, ⟨2048, 1740⟩, ⟨2048, 1744⟩, ⟨2048, 1748⟩, ⟨2048, 1752⟩, ⟨2048, 1756⟩, ⟨2048, 1760⟩, ⟨2048, 1764⟩, ⟨2048, 1768⟩, ⟨2048, 1772⟩, ⟨2048, 1776⟩, ⟨2048, 1780⟩, ⟨2048, 1784⟩, ⟨2048, 1788⟩, ⟨2048, 1856⟩, ⟨2048, 1860⟩, ⟨2048, 1864⟩, ⟨2048, 1868⟩, ⟨2048, 1872⟩, ⟨2048, 1876⟩, ⟨2048, 1880⟩, ⟨2048, 1884⟩, ⟨2048, 1888⟩, ⟨2048, 1892⟩, ⟨2048, 1896⟩, ⟨2048, 1900⟩, ⟨2048, 1904⟩, ⟨2048, 1908⟩, ⟨2048, 1912⟩, ⟨2048, 1916⟩, ⟨2048, 1984⟩, ⟨2048, 1988⟩, ⟨2048, 1992⟩, ⟨2048, 1996⟩, ⟨2048, 2000⟩, ⟨2048, 2004⟩, ⟨2048, 2008⟩, ⟨2048, 2012⟩, ⟨2048, 2016⟩, ⟨2048, 2020⟩, ⟨2048, 2024⟩, ⟨2048, 2028⟩, ⟨2048, 2032⟩, ⟨2048, 2036⟩, ⟨2048, 2040⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle5Principal010Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle5Principal010LowerPart004
