module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperEndpoint12Index085Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index085Part001

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entries : List DownUpDescriptor := [⟨2054,1536⟩, ⟨2054,1568⟩, ⟨2054,1600⟩, ⟨2054,1632⟩, ⟨2054,1664⟩, ⟨2054,1696⟩, ⟨2054,1728⟩, ⟨2054,1760⟩, ⟨2054,1792⟩, ⟨2054,1824⟩, ⟨2054,1856⟩, ⟨2054,1888⟩, ⟨2054,1920⟩, ⟨2054,1952⟩, ⟨2054,1984⟩, ⟨2054,2016⟩, ⟨0,4064⟩, ⟨2,4064⟩, ⟨4,4064⟩, ⟨6,4064⟩]

theorem checked : entries.all UpperEndpoint12Index085Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index085Part001
