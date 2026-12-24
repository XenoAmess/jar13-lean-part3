module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreEndpointCoverage
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index131

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entry : UpperMarkedEndpoint := ⟨[2040, 4088, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1920], ⟨[⟨false, 12, 7⟩, ⟨false, 12, 8⟩, ⟨false, 12, 9⟩, ⟨false, 12, 10⟩, ⟨false, 11, 12⟩, ⟨true, 12, 1⟩, ⟨true, 12, 2⟩, ⟨true, 11, 12⟩], [(7, 8), (8, 7), (9, 7), (10, 7)], [(1, 2)], []⟩⟩

theorem checked : entry.check12 = true := by decide +kernel

def audited : { e : UpperMarkedEndpoint // e.check12 = true } := ⟨entry, checked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index131
