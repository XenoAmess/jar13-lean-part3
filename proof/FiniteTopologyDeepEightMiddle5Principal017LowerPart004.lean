module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightMiddle5Principal017Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal017LowerPart004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def items : List DownUpDescriptor := [⟨2048, 1888⟩, ⟨2048, 1892⟩, ⟨2048, 1896⟩, ⟨2048, 1900⟩, ⟨2048, 1904⟩, ⟨2048, 1908⟩, ⟨2048, 1912⟩, ⟨2048, 1916⟩, ⟨2048, 2016⟩, ⟨2048, 2020⟩, ⟨2048, 2024⟩, ⟨2048, 2028⟩, ⟨2048, 2032⟩, ⟨2048, 2036⟩, ⟨2048, 2040⟩, ⟨2048, 2044⟩]

theorem checked : items.all Middle5Principal017Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.Middle5Principal017LowerPart004
