module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightPrincipalInsertionAudit
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle7Principal008Data

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def group : PrincipalInsertionGroup :=
  ⟨⟨⟨[1020, 508, 0, 0, 0, 0, 0, 0, 0, 0, 508, 2044], [⟨true, 10, 12⟩, ⟨false, 12, 2⟩, ⟨false, 12, 3⟩, ⟨false, 12, 4⟩, ⟨false, 12, 5⟩, ⟨false, 12, 6⟩, ⟨false, 12, 7⟩, ⟨false, 12, 8⟩, ⟨false, 12, 9⟩, ⟨true, 11, 12⟩], [⟨2048, 516, 36, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩⟩, ⟨2048, 520, 36, ⟨#v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 12, 11]⟩⟩, ⟨2048, 528, 36, ⟨#v[0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10, 12, 11]⟩⟩, ⟨2048, 544, 36, ⟨#v[0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 10, 12, 11]⟩⟩, ⟨2048, 576, 36, ⟨#v[0, 1, 3, 4, 5, 6, 2, 7, 8, 9, 10, 12, 11]⟩⟩, ⟨2048, 640, 36, ⟨#v[0, 1, 3, 4, 5, 6, 7, 2, 8, 9, 10, 12, 11]⟩⟩, ⟨2048, 768, 36, ⟨#v[0, 1, 3, 4, 5, 6, 7, 8, 2, 9, 10, 12, 11]⟩⟩]⟩,
    [], [(9, 2)], []⟩,
    none, none⟩

def check : DownUpDescriptor → Bool :=
  group.source.checkCandidate (group.source.old.filter (fun w => w.holds group.source.original.base 11))

end FiniteTopology.DeepEightCatalogue.Middle7Principal008Data
