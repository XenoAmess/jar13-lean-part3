module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreEndpointCoverage
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index223

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entry : UpperMarkedEndpoint := ⟨[4064, 2040, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 1984], ⟨[⟨false, 12, 6⟩, ⟨false, 12, 7⟩, ⟨false, 12, 8⟩, ⟨false, 12, 9⟩, ⟨false, 12, 10⟩, ⟨false, 11, 12⟩, ⟨true, 12, 0⟩, ⟨true, 12, 2⟩, ⟨true, 11, 12⟩], [(6, 7), (7, 6), (8, 6), (9, 6), (10, 6)], [(0, 2)], []⟩⟩

theorem checked : entry.check12 = true := by decide +kernel

def audited : { e : UpperMarkedEndpoint // e.check12 = true } := ⟨entry, checked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index223
