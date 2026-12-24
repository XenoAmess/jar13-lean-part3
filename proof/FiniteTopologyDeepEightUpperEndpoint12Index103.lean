module

public import FiniteTopologyDeepEightUpperCorePriorityScreen
public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreEndpointCoverage
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index103

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entry : UpperMarkedEndpoint := ⟨[2040, 2044, 1536, 0, 0, 0, 0, 0, 0, 0, 0, 1796], ⟨[⟨false, 12, 8⟩, ⟨false, 12, 9⟩, ⟨false, 12, 10⟩, ⟨false, 12, 2⟩, ⟨false, 11, 12⟩, ⟨true, 11, 12⟩], [(8, 2)], [], [⟨[2040, 2044, 1536, 0, 0, 0, 0, 0, 0, 0, 0, 5892, 768], 11, 57, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩⟩, ⟨[2040, 2044, 1536, 0, 0, 0, 0, 0, 0, 0, 0, 5892, 1280], 11, 57, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 12, 11]⟩⟩]⟩⟩

theorem checked : entry.check12 = true := by
  apply UpperMarkedEndpoint.check12_of_priority
  decide +kernel

def audited : { e : UpperMarkedEndpoint // e.check12 = true } := ⟨entry, checked⟩

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperEndpoint12Index103
