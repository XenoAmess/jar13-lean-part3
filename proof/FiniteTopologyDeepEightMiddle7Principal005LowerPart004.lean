module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle7Principal005Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle7Principal005LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1504⟩, ⟨2048, 1508⟩, ⟨2048, 1512⟩, ⟨2048, 1516⟩, ⟨2048, 1520⟩, ⟨2048, 1524⟩, ⟨2048, 1528⟩, ⟨2048, 1532⟩, ⟨2048, 2016⟩, ⟨2048, 2020⟩, ⟨2048, 2024⟩, ⟨2048, 2028⟩, ⟨2048, 2032⟩, ⟨2048, 2036⟩, ⟨2048, 2040⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle7Principal005Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle7Principal005LowerPart004
