module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreEndpointCoverage
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index272Data

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entry : UpperMarkedEndpoint := ⟨[4092, 4092, 2032, 0, 0, 0, 0, 0, 0, 0, 0, 2032], ⟨[⟨false, 12, 4⟩, ⟨false, 12, 5⟩, ⟨false, 12, 6⟩, ⟨false, 12, 7⟩, ⟨false, 12, 8⟩, ⟨false, 12, 9⟩, ⟨false, 12, 10⟩, ⟨false, 11, 12⟩, ⟨true, 12, 0⟩, ⟨true, 12, 1⟩, ⟨true, 11, 12⟩], [(4, 5), (5, 4), (6, 4), (7, 4), (8, 4), (9, 4), (10, 4)], [(0, 1)], []⟩⟩

def check : DownUpDescriptor → Bool := entry.screen.checkOneBeatAtAnchor entry.rows

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index272Data
