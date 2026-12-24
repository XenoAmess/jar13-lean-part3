module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperEndpoint12Index162Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index162Part009

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entries : List DownUpDescriptor := [⟨2048,2016⟩, ⟨2048,2018⟩, ⟨2048,2020⟩, ⟨2048,2022⟩, ⟨2048,2024⟩, ⟨2048,2026⟩, ⟨2048,2028⟩, ⟨2048,2030⟩, ⟨2048,2032⟩, ⟨2048,2034⟩, ⟨2048,2036⟩, ⟨2048,2038⟩, ⟨2048,2040⟩, ⟨2048,2042⟩, ⟨2048,2044⟩, ⟨2048,2046⟩, ⟨0,4094⟩]

theorem checked : entries.all UpperEndpoint12Index162Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index162Part009
