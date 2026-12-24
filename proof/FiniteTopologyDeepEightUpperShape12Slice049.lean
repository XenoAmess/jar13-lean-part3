module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreShapeCoverage
public import FiniteTopologyDeepEightUpperShape12Rosters

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperShape12Slice049

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def entries : List (CoreShapePlan 12) := [
  ⟨[4088, 8, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2040, 2056, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 2056, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[1016, 3080, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3064, 3080, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 3080, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[504, 3592, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2552, 3592, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3576, 3592, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 3592, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[248, 3848, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2296, 3848, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3320, 3848, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3832, 3848, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 3848, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[120, 3976, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2168, 3976, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3192, 3976, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3704, 3976, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3960, 3976, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 3976, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[56, 4040, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2104, 4040, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3128, 4040, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3640, 4040, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3896, 4040, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4024, 4040, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 4040, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩
]

theorem exactRows : entries.map CoreShapePlan.rows = oneBeatCoreLayoutSlice 0 7 5 5 := by
  decide +kernel

theorem checked : entries.all (fun plan => plan.check UpperShape12Rosters.unmarked 0) = true := by
  decide +kernel

def audited : UpperRawSliceAudit 12
    (fun key => oneBeatCoreLayoutSlice key.a key.b key.first key.second) UpperShape12Rosters.unmarked 0 :=
  ⟨⟨0,7,5,5⟩, entries, exactRows, checked⟩

#print axioms exactRows
#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperShape12Slice049
