module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreShapeCoverage
public import FiniteTopologyDeepEightUpperShape12Rosters

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperShape12Slice036

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


open DeepEightScreen

def entries : List (CoreShapePlan 12) := [
  ⟨[16, 4072, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2064, 4072, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2064, 4072, 4088, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[3088, 4072, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3088, 4072, 4088, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[3088, 4072, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 5 4)⟩,
  ⟨[3600, 4072, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3600, 4072, 4088, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[3600, 4072, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 5 4)⟩,
  ⟨[3600, 4072, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 5 4)⟩,
  ⟨[3856, 4072, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3856, 4072, 4088, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[3856, 4072, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 5 4)⟩,
  ⟨[3856, 4072, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 5 4)⟩,
  ⟨[3856, 4072, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 5 4)⟩,
  ⟨[3984, 4072, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3984, 4072, 4088, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[3984, 4072, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 5 4)⟩,
  ⟨[3984, 4072, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 5 4)⟩,
  ⟨[3984, 4072, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 5 4)⟩,
  ⟨[3984, 4072, 4088, 3968, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 5 4)⟩,
  ⟨[4048, 4072, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4048, 4072, 4088, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[4048, 4072, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 5 4)⟩,
  ⟨[4048, 4072, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 5 4)⟩,
  ⟨[4048, 4072, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 5 4)⟩,
  ⟨[4048, 4072, 4088, 3968, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 5 4)⟩,
  ⟨[4048, 4072, 4088, 4032, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 5 4)⟩
]

theorem exactRows : entries.map CoreShapePlan.rows = oneBeatCoreLayoutSlice 0 6 5 6 := by
  decide +kernel

theorem checked : entries.all (fun plan => plan.check UpperShape12Rosters.unmarked 0) = true := by
  decide +kernel

def audited : UpperRawSliceAudit 12
    (fun key => oneBeatCoreLayoutSlice key.a key.b key.first key.second) UpperShape12Rosters.unmarked 0 :=
  ⟨⟨0,6,5,6⟩, entries, exactRows, checked⟩

#print axioms exactRows
#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperShape12Slice036
