module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperEndpoint12Index140Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index140Part002

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entries : List DownUpDescriptor := [⟨2048,1536⟩, ⟨2048,1552⟩, ⟨2048,1568⟩, ⟨2048,1584⟩, ⟨2048,1600⟩, ⟨2048,1616⟩, ⟨2048,1632⟩, ⟨2048,1648⟩, ⟨2048,1664⟩, ⟨2048,1680⟩, ⟨2048,1696⟩, ⟨2048,1712⟩, ⟨2048,1728⟩, ⟨2048,1744⟩, ⟨2048,1760⟩, ⟨2048,1776⟩, ⟨2048,1792⟩, ⟨2048,1808⟩, ⟨2048,1824⟩, ⟨2048,1840⟩, ⟨2048,1856⟩, ⟨2048,1872⟩, ⟨2048,1888⟩, ⟨2048,1904⟩, ⟨2048,1920⟩, ⟨2048,1936⟩, ⟨2048,1952⟩, ⟨2048,1968⟩, ⟨2048,1984⟩, ⟨2048,2000⟩, ⟨2048,2016⟩, ⟨2048,2032⟩, ⟨0,4080⟩]

theorem checked : entries.all UpperEndpoint12Index140Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index140Part002
