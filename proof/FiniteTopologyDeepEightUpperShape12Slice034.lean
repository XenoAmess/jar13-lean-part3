module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreShapeCoverage
public import FiniteTopologyDeepEightUpperShape12Rosters

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperShape12Slice034

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def entries : List (CoreShapePlan 12) := [
  ⟨[4080, 4088, 4072, 4064, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 2)⟩
]

theorem exactRows : entries.map CoreShapePlan.rows = oneBeatCoreLayoutSlice 0 6 3 15 := by
  decide +kernel

theorem checked : entries.all (fun plan => plan.check UpperShape12Rosters.unmarked 0) = true := by
  decide +kernel

def audited : UpperRawSliceAudit 12
    (fun key => oneBeatCoreLayoutSlice key.a key.b key.first key.second) UpperShape12Rosters.unmarked 0 :=
  ⟨⟨0,6,3,15⟩, entries, exactRows, checked⟩

#print axioms exactRows
#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperShape12Slice034
