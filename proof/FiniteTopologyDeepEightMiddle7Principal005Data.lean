module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightPrincipalInsertionAudit
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle7Principal005Data

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def group : PrincipalInsertionGroup :=
  ⟨⟨⟨[1020, 508, 0, 0, 0, 0, 0, 0, 0, 0, 480, 2044], [⟨true, 10, 12⟩, ⟨false, 12, 2⟩, ⟨false, 12, 3⟩, ⟨false, 12, 4⟩, ⟨false, 12, 5⟩, ⟨false, 12, 6⟩, ⟨false, 12, 7⟩, ⟨false, 12, 8⟩, ⟨false, 12, 9⟩, ⟨true, 11, 12⟩], [⟨2048, 572, 33, ⟨#v[0, 1, 6, 7, 8, 2, 3, 4, 5, 9, 10, 12, 11]⟩⟩, ⟨2048, 604, 33, ⟨#v[0, 1, 6, 7, 8, 3, 2, 4, 5, 9, 10, 12, 11]⟩⟩, ⟨2048, 668, 33, ⟨#v[0, 1, 6, 7, 8, 3, 4, 2, 5, 9, 10, 12, 11]⟩⟩, ⟨2048, 796, 33, ⟨#v[0, 1, 6, 7, 8, 3, 4, 5, 2, 9, 10, 12, 11]⟩⟩]⟩,
    [], [(2, 3), (3, 2), (4, 2), (9, 2)], []⟩,
    none, none⟩

def check : DownUpDescriptor → Bool :=
  group.source.checkCandidate (group.source.old.filter (fun w => w.holds group.source.original.base 11))

end FiniteTopology.DeepEightCatalogue.Middle7Principal005Data
