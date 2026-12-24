module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightPrincipalInsertionAudit
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle6Principal016Data

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def group : PrincipalInsertionGroup :=
  ⟨⟨⟨[1020, 252, 0, 0, 0, 0, 0, 0, 0, 0, 764, 2044], [⟨true, 10, 12⟩, ⟨false, 12, 2⟩, ⟨false, 12, 3⟩, ⟨false, 12, 4⟩, ⟨false, 12, 5⟩, ⟨false, 12, 6⟩, ⟨false, 12, 7⟩, ⟨false, 12, 8⟩, ⟨false, 12, 9⟩, ⟨true, 11, 12⟩], [⟨2048, 260, 22, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 10]⟩⟩, ⟨2048, 264, 22, ⟨#v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 11, 12, 10]⟩⟩, ⟨2048, 272, 22, ⟨#v[0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 11, 12, 10]⟩⟩, ⟨2048, 288, 22, ⟨#v[0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 11, 12, 10]⟩⟩, ⟨2048, 320, 22, ⟨#v[0, 1, 3, 4, 5, 6, 2, 7, 8, 9, 11, 12, 10]⟩⟩, ⟨2048, 384, 22, ⟨#v[0, 1, 3, 4, 5, 6, 7, 2, 8, 9, 11, 12, 10]⟩⟩, ⟨2048, 768, 30, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 12, 11]⟩⟩]⟩,
    [], [(8, 2)], []⟩,
    none, none⟩

def check : DownUpDescriptor → Bool :=
  group.source.checkCandidate (group.source.old.filter (fun w => w.holds group.source.original.base 11))

end FiniteTopology.DeepEightCatalogue.Middle6Principal016Data
