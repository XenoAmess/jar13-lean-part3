module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperEndpoint12Index150Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index150Part001

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entries : List DownUpDescriptor := [⟨2048,1536⟩, ⟨2048,1568⟩, ⟨2048,1600⟩, ⟨2048,1632⟩, ⟨2048,1664⟩, ⟨2048,1696⟩, ⟨2048,1728⟩, ⟨2048,1760⟩, ⟨2048,1792⟩, ⟨2048,1824⟩, ⟨2048,1856⟩, ⟨2048,1888⟩, ⟨2048,1920⟩, ⟨2048,1952⟩, ⟨2048,1984⟩, ⟨2048,2016⟩, ⟨0,4064⟩]

theorem checked : entries.all UpperEndpoint12Index150Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index150Part001
