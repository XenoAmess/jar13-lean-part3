module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperEndpoint12Index004Data

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index004Part006

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entries : List DownUpDescriptor := [⟨0,4092⟩]

theorem checked : entries.all UpperEndpoint12Index004Data.check = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index004Part006
