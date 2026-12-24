module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreEndpointCoverage
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index162Data

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entry : UpperMarkedEndpoint := ⟨[2046, 1536, 1536, 0, 0, 0, 0, 0, 0, 0, 0, 2046], ⟨[⟨false, 12, 3⟩, ⟨false, 12, 4⟩, ⟨false, 12, 5⟩, ⟨false, 12, 6⟩, ⟨false, 12, 7⟩, ⟨false, 12, 8⟩, ⟨false, 12, 9⟩, ⟨false, 12, 10⟩, ⟨false, 12, 1⟩, ⟨false, 12, 2⟩, ⟨false, 11, 12⟩, ⟨true, 11, 12⟩], [(3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1)], [], []⟩⟩

def check : DownUpDescriptor → Bool := entry.screen.checkOneBeatAtAnchor entry.rows

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index162Data
