module

public import FiniteTopologyDeepEightUpperCorePriorityScreen
public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreEndpointCoverage
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index109

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entry : UpperMarkedEndpoint := ⟨[2040, 2044, 1792, 0, 0, 0, 0, 0, 0, 0, 0, 1924], ⟨[⟨false, 12, 7⟩, ⟨false, 12, 8⟩, ⟨false, 12, 9⟩, ⟨false, 12, 10⟩, ⟨false, 12, 2⟩, ⟨false, 11, 12⟩, ⟨true, 11, 12⟩], [(7, 2)], [], [⟨[2040, 2044, 1792, 0, 0, 0, 0, 0, 0, 0, 0, 6020, 384], 11, 63, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩⟩, ⟨[2040, 2044, 1792, 0, 0, 0, 0, 0, 0, 0, 0, 6020, 640], 11, 63, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 12, 11]⟩⟩, ⟨[2040, 2044, 1792, 0, 0, 0, 0, 0, 0, 0, 0, 6020, 1152], 11, 63, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8, 12, 11]⟩⟩]⟩⟩

theorem checked : entry.check12 = true := by
  apply UpperMarkedEndpoint.check12_of_priority
  decide +kernel

def audited : { e : UpperMarkedEndpoint // e.check12 = true } := ⟨entry, checked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index109
