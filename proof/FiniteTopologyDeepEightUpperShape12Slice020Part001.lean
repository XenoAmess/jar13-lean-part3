module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreShapeCoverage
public import FiniteTopologyDeepEightUpperShape12Rosters

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperShape12Slice020Part001

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entries : List (CoreShapePlan 12) := [
  ⟨[3960, 3968, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 7 4)⟩,
  ⟨[3960, 3968, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 7 4)⟩,
  ⟨[4088, 3968, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 3968, 4088, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[4088, 3968, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨9, ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 3968, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨10, ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 3968, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨11, ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 3968, 4088, 3968, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨12, ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[56, 4032, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2104, 4032, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2104, 4032, 4088, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[3128, 4032, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3128, 4032, 4088, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[3128, 4032, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[3640, 4032, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3640, 4032, 4088, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[3640, 4032, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[3640, 4032, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[3896, 4032, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3896, 4032, 4088, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[3896, 4032, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[3896, 4032, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[3896, 4032, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[4024, 4032, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4024, 4032, 4088, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[4024, 4032, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[4024, 4032, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[4024, 4032, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[4024, 4032, 4088, 3968, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[4088, 4032, 4088, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 4032, 4088, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[4088, 4032, 4088, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨16, ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 4032, 4088, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨17, ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 4032, 4088, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨18, ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 4032, 4088, 3968, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨19, ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 4032, 4088, 4032, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨20, ⟨#v[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩
]

theorem checked : entries.all (fun p => p.check UpperShape12Rosters.unmarked 0) = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperShape12Slice020Part001
