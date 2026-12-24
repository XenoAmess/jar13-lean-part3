module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle8Principal000Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal000LowerPart016

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1792⟩, ⟨2048, 1796⟩, ⟨2048, 1800⟩, ⟨2048, 1804⟩, ⟨2048, 1808⟩, ⟨2048, 1812⟩, ⟨2048, 1816⟩, ⟨2048, 1820⟩, ⟨2048, 1824⟩, ⟨2048, 1828⟩, ⟨2048, 1832⟩, ⟨2048, 1836⟩, ⟨2048, 1840⟩, ⟨2048, 1844⟩, ⟨2048, 1848⟩, ⟨2048, 1852⟩, ⟨2048, 1856⟩, ⟨2048, 1860⟩, ⟨2048, 1864⟩, ⟨2048, 1868⟩, ⟨2048, 1872⟩, ⟨2048, 1876⟩, ⟨2048, 1880⟩, ⟨2048, 1884⟩, ⟨2048, 1888⟩, ⟨2048, 1892⟩, ⟨2048, 1896⟩, ⟨2048, 1900⟩]

theorem checked : items.all Middle8Principal000Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle8Principal000LowerPart016
