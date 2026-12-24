module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightPrincipalInsertionAudit
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle7Principal007Data

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def group : PrincipalInsertionGroup :=
  ⟨⟨⟨[1020, 508, 0, 0, 0, 0, 0, 0, 0, 0, 504, 2044], [⟨true, 10, 12⟩, ⟨false, 12, 2⟩, ⟨false, 12, 3⟩, ⟨false, 12, 4⟩, ⟨false, 12, 5⟩, ⟨false, 12, 6⟩, ⟨false, 12, 7⟩, ⟨false, 12, 8⟩, ⟨false, 12, 9⟩, ⟨true, 11, 12⟩], [⟨2048, 524, 35, ⟨#v[0, 1, 8, 2, 3, 4, 5, 6, 7, 9, 10, 12, 11]⟩⟩, ⟨2048, 532, 35, ⟨#v[0, 1, 8, 3, 2, 4, 5, 6, 7, 9, 10, 12, 11]⟩⟩, ⟨2048, 548, 35, ⟨#v[0, 1, 8, 3, 4, 2, 5, 6, 7, 9, 10, 12, 11]⟩⟩, ⟨2048, 580, 35, ⟨#v[0, 1, 8, 3, 4, 5, 2, 6, 7, 9, 10, 12, 11]⟩⟩, ⟨2048, 644, 35, ⟨#v[0, 1, 8, 3, 4, 5, 6, 2, 7, 9, 10, 12, 11]⟩⟩, ⟨2048, 772, 35, ⟨#v[0, 1, 8, 3, 4, 5, 6, 7, 2, 9, 10, 12, 11]⟩⟩]⟩,
    [], [(2, 3), (9, 2)], []⟩,
    none, none⟩

def check : DownUpDescriptor → Bool :=
  group.source.checkCandidate (group.source.old.filter (fun w => w.holds group.source.original.base 11))

end FiniteTopology.DeepEightCatalogue.Middle7Principal007Data
