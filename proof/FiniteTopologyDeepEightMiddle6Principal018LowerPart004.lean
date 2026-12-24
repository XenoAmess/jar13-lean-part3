module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle6Principal018Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle6Principal018LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1920⟩, ⟨2048, 1924⟩, ⟨2048, 1928⟩, ⟨2048, 1932⟩, ⟨2048, 1936⟩, ⟨2048, 1940⟩, ⟨2048, 1944⟩, ⟨2048, 1948⟩, ⟨2048, 1952⟩, ⟨2048, 1956⟩, ⟨2048, 1960⟩, ⟨2048, 1964⟩, ⟨2048, 1968⟩, ⟨2048, 1972⟩, ⟨2048, 1976⟩, ⟨2048, 1980⟩, ⟨2048, 1984⟩, ⟨2048, 1988⟩, ⟨2048, 1992⟩, ⟨2048, 1996⟩, ⟨2048, 2000⟩, ⟨2048, 2004⟩, ⟨2048, 2008⟩, ⟨2048, 2012⟩, ⟨2048, 2016⟩, ⟨2048, 2020⟩, ⟨2048, 2024⟩, ⟨2048, 2028⟩, ⟨2048, 2032⟩, ⟨2048, 2036⟩, ⟨2048, 2040⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle6Principal018Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle6Principal018LowerPart004
