module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle5Principal011Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal011LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1632⟩, ⟨2048, 1636⟩, ⟨2048, 1640⟩, ⟨2048, 1644⟩, ⟨2048, 1648⟩, ⟨2048, 1652⟩, ⟨2048, 1656⟩, ⟨2048, 1660⟩, ⟨2048, 1760⟩, ⟨2048, 1764⟩, ⟨2048, 1768⟩, ⟨2048, 1772⟩, ⟨2048, 1776⟩, ⟨2048, 1780⟩, ⟨2048, 1784⟩, ⟨2048, 1788⟩, ⟨2048, 1888⟩, ⟨2048, 1892⟩, ⟨2048, 1896⟩, ⟨2048, 1900⟩, ⟨2048, 1904⟩, ⟨2048, 1908⟩, ⟨2048, 1912⟩, ⟨2048, 1916⟩, ⟨2048, 2016⟩, ⟨2048, 2020⟩, ⟨2048, 2024⟩, ⟨2048, 2028⟩, ⟨2048, 2032⟩, ⟨2048, 2036⟩, ⟨2048, 2040⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle5Principal011Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle5Principal011LowerPart004
