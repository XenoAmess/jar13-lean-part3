module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal003Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal003LowerPart010

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1888⟩, ⟨2048, 1892⟩, ⟨2048, 1896⟩, ⟨2048, 1900⟩, ⟨2048, 1904⟩, ⟨2048, 1908⟩, ⟨2048, 1912⟩, ⟨2048, 1916⟩, ⟨2048, 1920⟩, ⟨2048, 1924⟩, ⟨2048, 1928⟩, ⟨2048, 1932⟩, ⟨2048, 1936⟩, ⟨2048, 1940⟩, ⟨2048, 1944⟩, ⟨2048, 1948⟩, ⟨2048, 1952⟩, ⟨2048, 1956⟩, ⟨2048, 1960⟩, ⟨2048, 1964⟩, ⟨2048, 1968⟩, ⟨2048, 1972⟩, ⟨2048, 1976⟩, ⟨2048, 1980⟩, ⟨2048, 1984⟩, ⟨2048, 1988⟩, ⟨2048, 1992⟩, ⟨2048, 1996⟩]

theorem checked : items.all Middle8Principal003Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal003LowerPart010
