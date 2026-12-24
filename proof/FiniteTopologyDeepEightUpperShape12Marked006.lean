module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreShapeCoverage
public import FiniteTopologyDeepEightUpperShape12Rosters

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperShape12Marked006

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entries : List (MarkedCoreShapePlan 12) := [
  ⟨[4092, 4092, 4080, 4080, 0, 0, 0, 0, 0, 0, 0, 0], [⟨168, ⟨#v[11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩⟩, ⟨168, ⟨#v[0, 11, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩⟩, ⟨274, ⟨#v[0, 1, 11, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩⟩, ⟨274, ⟨#v[0, 1, 2, 11, 3, 4, 5, 6, 7, 8, 9, 10]⟩⟩, ⟨281, ⟨#v[0, 1, 2, 3, 11, 4, 5, 6, 7, 8, 9, 10]⟩⟩, ⟨281, ⟨#v[0, 1, 2, 3, 4, 11, 5, 6, 7, 8, 9, 10]⟩⟩, ⟨281, ⟨#v[0, 1, 2, 3, 4, 5, 11, 6, 7, 8, 9, 10]⟩⟩, ⟨281, ⟨#v[0, 1, 2, 3, 4, 5, 6, 11, 7, 8, 9, 10]⟩⟩, ⟨281, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 11, 8, 9, 10]⟩⟩, ⟨281, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 10]⟩⟩, ⟨281, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10]⟩⟩, ⟨281, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩]⟩
]

theorem checked : entries.all (fun p => p.check UpperShape12Rosters.marked 11) = true := by decide +kernel

def audited : List (MarkedCoreShapeAudit 12 UpperShape12Rosters.marked 11) :=
  entries.attach.map (fun p => ⟨p.val, List.all_eq_true.mp checked p.val p.property⟩)

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperShape12Marked006
