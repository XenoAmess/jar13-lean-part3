module

public import FiniteTopologyDeepEightFirstInsertionAudit
public import FiniteTopologyDeepEightUpperCoreShapeCoverage
public import FiniteTopologyDeepEightUpperShape12Rosters

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue.UpperShape12Slice030Part004

open DeepEightSeedForms

set_option maxRecDepth 8000
set_option maxHeartbeats 0


def entries : List (CoreShapePlan 12) := [
  ⟨[3888, 4088, 4040, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[3888, 4088, 4040, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[3888, 4088, 4040, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[3888, 4088, 4040, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[3888, 4088, 4040, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[4016, 4088, 4040, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4016, 4088, 4040, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[4016, 4088, 4040, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[4016, 4088, 4040, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[4016, 4088, 4040, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[4016, 4088, 4040, 3968, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.pairedPeaks 6 4)⟩,
  ⟨[4080, 4088, 4040, 0, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl .wrongPeakCount⟩,
  ⟨[4080, 4088, 4040, 2048, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 3)⟩,
  ⟨[4080, 4088, 4040, 3072, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨21, ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4080, 4088, 4040, 3584, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨22, ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4080, 4088, 4040, 3840, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨23, ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4080, 4088, 4040, 3968, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inr ⟨24, ⟨#v[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩⟩⟩,
  ⟨[4080, 4088, 4040, 4032, 0, 0, 0, 0, 0, 0, 0, 0], Sum.inl (.beat 2)⟩
]

theorem checked : entries.all (fun p => p.check UpperShape12Rosters.unmarked 0) = true := by decide +kernel

#print axioms checked

end FiniteTopology.DeepEightCatalogue.UpperShape12Slice030Part004
