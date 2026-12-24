module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreShapeCoverage
public import FiniteTopologyDeepEightUpperShape12Rosters

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperShape12Slice046

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def entries : List (CoreShapePlan 12) := [
  ⟨[4088, 24, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2040, 2072, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 2072, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[1016, 3096, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3064, 3096, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 3096, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[504, 3608, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2552, 3608, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3576, 3608, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 3608, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[248, 3864, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2296, 3864, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3320, 3864, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3832, 3864, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 3864, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[120, 3992, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2168, 3992, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3192, 3992, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3704, 3992, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3960, 3992, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 3992, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[56, 4056, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2104, 4056, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3128, 4056, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3640, 4056, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3896, 4056, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4024, 4056, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 4056, 4072, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩
]

theorem exactRows : entries.map CoreShapePlan.rows = oneBeatCoreLayoutSlice 0 7 3 5 := by
  decide +kernel

theorem checked : entries.all (fun plan => plan.check UpperShape12Rosters.unmarked 0) = true := by
  decide +kernel

def audited : UpperRawSliceAudit 12
    (fun key => oneBeatCoreLayoutSlice key.a key.b key.first key.second) UpperShape12Rosters.unmarked 0 :=
  ⟨⟨0,7,3,5⟩, entries, exactRows, checked⟩

#print axioms exactRows
#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperShape12Slice046
