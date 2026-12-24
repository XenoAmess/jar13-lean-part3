module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreEndpointCoverage
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index159Data

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entry : UpperMarkedEndpoint := ⟨[2044, 2044, 2016, 0, 0, 0, 0, 0, 0, 0, 0, 2040], ⟨[⟨false, 12, 3⟩, ⟨false, 12, 4⟩, ⟨false, 12, 5⟩, ⟨false, 12, 6⟩, ⟨false, 12, 7⟩, ⟨false, 12, 8⟩, ⟨false, 12, 9⟩, ⟨false, 12, 10⟩, ⟨false, 11, 12⟩, ⟨true, 11, 12⟩], [(3, 4), (4, 3), (5, 3), (6, 3), (7, 3), (8, 3), (9, 3), (10, 3)], [], []⟩⟩

def check : DownUpDescriptor → Bool := entry.screen.checkOneBeatAtAnchor entry.rows

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index159Data
