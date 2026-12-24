module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightPrincipalInsertionAudit
public import FiniteTopologyDeepEightLastInsertionSlices

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.Middle8Principal008Data

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def group : PrincipalInsertionGroup :=
  ⟨⟨⟨[1020, 1020, 0, 0, 0, 0, 0, 0, 0, 0, 1016, 2044], [⟨true, 10, 12⟩, ⟨false, 12, 2⟩, ⟨false, 12, 3⟩, ⟨false, 12, 4⟩, ⟨false, 12, 5⟩, ⟨false, 12, 6⟩, ⟨false, 12, 7⟩, ⟨false, 12, 8⟩, ⟨false, 12, 9⟩, ⟨true, 11, 12⟩], [⟨2048, 12, 43, ⟨#v[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 11, 12, 10]⟩⟩, ⟨2048, 20, 43, ⟨#v[0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 11, 12, 10]⟩⟩, ⟨2048, 36, 43, ⟨#v[0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 11, 12, 10]⟩⟩, ⟨2048, 68, 43, ⟨#v[0, 1, 3, 4, 5, 6, 2, 7, 8, 9, 11, 12, 10]⟩⟩, ⟨2048, 132, 43, ⟨#v[0, 1, 3, 4, 5, 6, 7, 2, 8, 9, 11, 12, 10]⟩⟩, ⟨2048, 260, 43, ⟨#v[0, 1, 3, 4, 5, 6, 7, 8, 2, 9, 11, 12, 10]⟩⟩, ⟨2048, 516, 43, ⟨#v[0, 1, 3, 4, 5, 6, 7, 8, 9, 2, 11, 12, 10]⟩⟩]⟩,
    [], [(2, 3)], []⟩,
    none, none⟩

def check : DownUpDescriptor → Bool :=
  group.source.checkCandidate (group.source.old.filter (fun w => w.holds group.source.original.base 11))

end FiniteTopology.DeepEightCatalogue.Middle8Principal008Data
