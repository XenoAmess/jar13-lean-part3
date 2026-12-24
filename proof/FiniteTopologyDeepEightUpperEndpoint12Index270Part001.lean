module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperEndpoint12Index270Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index270Part001

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entries : List DownUpDescriptor := [⟨2051,1536⟩, ⟨2051,1568⟩, ⟨2051,1600⟩, ⟨2051,1632⟩, ⟨2051,1664⟩, ⟨2051,1696⟩, ⟨2051,1728⟩, ⟨2051,1760⟩, ⟨2051,1792⟩, ⟨2051,1824⟩, ⟨2051,1856⟩, ⟨2051,1888⟩, ⟨2051,1920⟩, ⟨2051,1952⟩, ⟨2051,1984⟩, ⟨2051,2016⟩, ⟨0,4064⟩, ⟨1,4064⟩, ⟨2,4064⟩, ⟨3,4064⟩]

theorem checked : entries.all UpperEndpoint12Index270Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index270Part001
