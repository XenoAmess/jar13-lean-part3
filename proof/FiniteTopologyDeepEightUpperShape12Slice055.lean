module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreShapeCoverage
public import FiniteTopologyDeepEightUpperShape12Rosters

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperShape12Slice055

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def entries : List (CoreShapePlan 12) := [
  ⟨[4092, 4092, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4092, 4092, 2048, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 2)⟩,
  ⟨[4092, 4092, 3072, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨42, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4092, 4092, 3584, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨43, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4092, 4092, 3840, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨44, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4092, 4092, 3968, 3968, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨45, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4092, 4092, 4032, 4032, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨46, ⟨#v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩
]

theorem exactRows : entries.map CoreShapePlan.rows = oneBeatCoreLayoutSlice 3 3 3 3 := by
  decide +kernel

theorem checked : entries.all (fun plan => plan.check UpperShape12Rosters.unmarked 0) = true := by
  decide +kernel

def audited : UpperRawSliceAudit 12
    (fun key => oneBeatCoreLayoutSlice key.a key.b key.first key.second) UpperShape12Rosters.unmarked 0 :=
  ⟨⟨3,3,3,3⟩, entries, exactRows, checked⟩

#print axioms exactRows
#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperShape12Slice055
