module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreEndpointCoverage
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index237

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entry : UpperMarkedEndpoint := ⟨[4072, 4080, 4088, 1920, 0, 0, 0, 0, 0, 0, 0, 0], ⟨[⟨false, 11, 12⟩, ⟨true, 12, 0⟩, ⟨true, 12, 1⟩, ⟨true, 12, 2⟩, ⟨true, 11, 12⟩], [], [(0, 1), (1, 0), (2, 0)], []⟩⟩

theorem checked : entry.check12 = true := by decide +kernel

def audited : { e : UpperMarkedEndpoint // e.check12 = true } := ⟨entry, checked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index237
