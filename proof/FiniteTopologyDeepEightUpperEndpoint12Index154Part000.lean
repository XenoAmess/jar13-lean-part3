module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperEndpoint12Index154Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index154Part000

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entries : List DownUpDescriptor := [⟨2048,0⟩, ⟨2048,32⟩, ⟨2048,64⟩, ⟨2048,96⟩, ⟨2048,128⟩, ⟨2048,160⟩, ⟨2048,192⟩, ⟨2048,224⟩, ⟨2048,256⟩, ⟨2048,288⟩, ⟨2048,320⟩, ⟨2048,352⟩, ⟨2048,384⟩, ⟨2048,416⟩, ⟨2048,448⟩, ⟨2048,480⟩, ⟨2048,512⟩, ⟨2048,544⟩, ⟨2048,576⟩, ⟨2048,608⟩, ⟨2048,640⟩, ⟨2048,672⟩, ⟨2048,704⟩, ⟨2048,736⟩, ⟨2048,768⟩, ⟨2048,800⟩, ⟨2048,832⟩, ⟨2048,864⟩, ⟨2048,896⟩, ⟨2048,928⟩, ⟨2048,960⟩, ⟨2048,992⟩, ⟨2048,1024⟩, ⟨2048,1056⟩, ⟨2048,1088⟩, ⟨2048,1120⟩, ⟨2048,1152⟩, ⟨2048,1184⟩, ⟨2048,1216⟩, ⟨2048,1248⟩, ⟨2048,1280⟩, ⟨2048,1312⟩, ⟨2048,1344⟩, ⟨2048,1376⟩, ⟨2048,1408⟩, ⟨2048,1440⟩, ⟨2048,1472⟩, ⟨2048,1504⟩]

theorem checked : entries.all UpperEndpoint12Index154Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index154Part000
