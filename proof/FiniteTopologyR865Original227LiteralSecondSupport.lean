module

public import FiniteTopologyR865Original227IndexedSecondWindow

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open WeakDeletionMaskedBeat

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def original227DownUpDecidableEq : DecidableEq DownUpDescriptor := fun a b =>
  decidable_of_iff (a.below = b.below ∧ a.above = b.above) (by
    cases a
    cases b
    simp only [DownUpDescriptor.mk.injEq])

def original227Row2ForLiteralCheck : Rows := original227OrderedRows.getD 2 []

end FiniteTopology.WeakDeletionAddSixTwoBeat
