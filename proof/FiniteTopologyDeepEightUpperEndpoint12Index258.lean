module

public import FiniteTopologyDeepEightUpperCorePriorityScreen
public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreEndpointCoverage
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index258

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entry : UpperMarkedEndpoint := ⟨[4080, 4088, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0], ⟨[⟨false, 11, 12⟩, ⟨true, 12, 0⟩, ⟨true, 12, 1⟩, ⟨true, 12, 2⟩, ⟨true, 12, 3⟩, ⟨true, 11, 12⟩], [], [(0, 1)], [⟨[8176, 8184, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 2048], 11, 95, ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩⟩, ⟨[8176, 4088, 8184, 3840, 0, 0, 0, 0, 0, 0, 0, 0, 2048], 11, 95, ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩⟩]⟩⟩

theorem checked : entry.check12 = true := by
  apply UpperMarkedEndpoint.check12_of_priority
  decide +kernel

def audited : { e : UpperMarkedEndpoint // e.check12 = true } := ⟨entry, checked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index258
