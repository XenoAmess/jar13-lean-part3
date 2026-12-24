module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreShapeCoverage
public import FiniteTopologyDeepEightUpperShape12Rosters

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperShape12Slice007

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def entries : List (CoreShapePlan 12) := [
  ⟨[4088, 4072, 4080, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 4072, 4080, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[4088, 4072, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨31, ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 4072, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨32, ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 4072, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨33, ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 4072, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨34, ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 4072, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨35, ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩
]

theorem exactRows : entries.map CoreShapePlan.rows = oneBeatCoreLayoutSlice 0 3 5 7 := by
  decide +kernel

theorem checked : entries.all (fun plan => plan.check UpperShape12Rosters.unmarked 0) = true := by
  decide +kernel

def audited : UpperRawSliceAudit 12
    (fun key => oneBeatCoreLayoutSlice key.a key.b key.first key.second) UpperShape12Rosters.unmarked 0 :=
  ⟨⟨0,3,5,7⟩, entries, exactRows, checked⟩

#print axioms exactRows
#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperShape12Slice007
