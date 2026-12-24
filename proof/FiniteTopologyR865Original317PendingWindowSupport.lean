module

public import FiniteTopologyR865Original317PendingAddresses

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open WeakDeletionLevelLayouts

set_option maxRecDepth 28000
set_option maxHeartbeats 0

def original317AddressAccepted (i : Nat) : Bool :=
  let rows := (layouts 3 1 7).toArray
  rows[i]?.any fun row => !originalTwoBeatStructuralSkip 3 7 row

def original317AddressWindow (start count : Nat) : List Nat :=
  (List.range' start count).filter original317AddressAccepted

theorem original317_pending_is_address_window :
    original317PendingAddresses = original317AddressWindow 0 1110 := by
  simp only [original317PendingAddresses, original317AddressWindow,
    List.size_toArray, original317_layout_count, List.range_eq_range'] <;> rfl

#print axioms original317_pending_is_address_window

end FiniteTopology.WeakDeletionAddSixTwoBeat
