module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightPrincipalInsertionAudit
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle5Principal011Data

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def group : PrincipalInsertionGroup :=
  ⟨⟨⟨[1020, 124, 0, 0, 0, 0, 0, 0, 0, 0, 608, 2044], [⟨true, 10, 12⟩, ⟨false, 12, 2⟩, ⟨false, 12, 3⟩, ⟨false, 12, 4⟩, ⟨false, 12, 5⟩, ⟨false, 12, 6⟩, ⟨false, 12, 7⟩, ⟨false, 12, 8⟩, ⟨false, 12, 9⟩, ⟨true, 11, 12⟩], [⟨2048, 444, 6, ⟨#v[0, 1, 4, 5, 6, 2, 3, 8, 9, 7, 10, 12, 11]⟩⟩, ⟨2048, 476, 6, ⟨#v[0, 1, 4, 5, 6, 3, 2, 8, 9, 7, 10, 12, 11]⟩⟩, ⟨2048, 924, 7, ⟨#v[0, 1, 4, 5, 6, 2, 3, 8, 9, 7, 10, 12, 11]⟩⟩]⟩,
    [], [(2, 3), (3, 2), (4, 2), (7, 2), (8, 2)], []⟩,
    none, none⟩

def check : DownUpDescriptor → Bool :=
  group.source.checkCandidate (group.source.old.filter (fun w => w.holds group.source.original.base 11))

end FiniteTopology.DeepEightCatalogue.Middle5Principal011Data
