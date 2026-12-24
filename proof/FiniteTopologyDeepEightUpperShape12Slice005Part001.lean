module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreShapeCoverage
public import FiniteTopologyDeepEightUpperShape12Rosters

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperShape12Slice005Part001

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entries : List (CoreShapePlan 12) := [
  ⟨[3960, 3976, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 7 4)⟩,
  ⟨[3960, 3976, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 7 4)⟩,
  ⟨[4088, 3976, 4080, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 3976, 4080, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[4088, 3976, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨13, ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 3976, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨14, ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 3976, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨15, ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 3976, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 1)⟩,
  ⟨[56, 4040, 4080, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2104, 4040, 4080, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[2104, 4040, 4080, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[3128, 4040, 4080, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3128, 4040, 4080, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[3128, 4040, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[3640, 4040, 4080, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3640, 4040, 4080, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[3640, 4040, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[3640, 4040, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[3896, 4040, 4080, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3896, 4040, 4080, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[3896, 4040, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[3896, 4040, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[3896, 4040, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[4024, 4040, 4080, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4024, 4040, 4080, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[4024, 4040, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[4024, 4040, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[4024, 4040, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[4024, 4040, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[4088, 4040, 4080, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4088, 4040, 4080, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[4088, 4040, 4080, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨21, ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 4040, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨22, ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 4040, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨23, ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 4040, 4080, 3968, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨24, ⟨#v[2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4088, 4040, 4080, 4032, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 1)⟩
]

theorem checked : entries.all (fun p => p.check UpperShape12Rosters.unmarked 0) = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperShape12Slice005Part001
