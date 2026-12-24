module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperEndpoint12Index010Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index010Part000

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entries : List DownUpDescriptor := [⟨2048,0⟩, ⟨2048,8⟩, ⟨2048,16⟩, ⟨2048,24⟩, ⟨2048,32⟩, ⟨2048,40⟩, ⟨2048,48⟩, ⟨2048,56⟩, ⟨2048,64⟩, ⟨2048,72⟩, ⟨2048,80⟩, ⟨2048,88⟩, ⟨2048,96⟩, ⟨2048,104⟩, ⟨2048,112⟩, ⟨2048,120⟩, ⟨2048,128⟩, ⟨2048,136⟩, ⟨2048,144⟩, ⟨2048,152⟩, ⟨2048,160⟩, ⟨2048,168⟩, ⟨2048,176⟩, ⟨2048,184⟩, ⟨2048,192⟩, ⟨2048,200⟩, ⟨2048,208⟩, ⟨2048,216⟩, ⟨2048,224⟩, ⟨2048,232⟩, ⟨2048,240⟩, ⟨2048,248⟩, ⟨2048,256⟩, ⟨2048,264⟩, ⟨2048,272⟩, ⟨2048,280⟩, ⟨2048,288⟩, ⟨2048,296⟩, ⟨2048,304⟩, ⟨2048,312⟩, ⟨2048,320⟩, ⟨2048,328⟩, ⟨2048,336⟩, ⟨2048,344⟩, ⟨2048,352⟩, ⟨2048,360⟩, ⟨2048,368⟩, ⟨2048,376⟩]

theorem checked : entries.all UpperEndpoint12Index010Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index010Part000
