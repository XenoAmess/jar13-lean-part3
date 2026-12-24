module

public import FiniteTopologyR865Original317PendingWindow0000To0250
public import FiniteTopologyR865Original317PendingWindow0250To0500
public import FiniteTopologyR865Original317PendingWindow0500To0750
public import FiniteTopologyR865Original317PendingWindow0750To1000
public import FiniteTopologyR865Original317PendingWindow1000To1110

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open WeakDeletionLevelLayouts

set_option maxRecDepth 28000
set_option maxHeartbeats 0

theorem original317_pending_addresses_split_exact :
    original317PendingAddresses = [632, 636, 637, 641, 642, 643, 647, 648, 649, 650, 949, 950, 951, 952, 959, 962, 963, 966, 967, 968, 971, 972, 973, 974, 977, 978, 979, 980, 981, 984, 985, 986, 987, 988] := by
  rw [original317_pending_is_address_window]
  unfold original317AddressWindow
  have split : List.range' 0 1110 = (List.range' 0 250) ++ (List.range' 250 250) ++ (List.range' 500 250) ++ (List.range' 750 250) ++ (List.range' 1000 110) := by decide +kernel
  rw [split]
  simp only [List.filter_append]
  change original317AddressWindow 0 250 ++ original317AddressWindow 250 250 ++ original317AddressWindow 500 250 ++ original317AddressWindow 750 250 ++ original317AddressWindow 1000 110 = [632, 636, 637, 641, 642, 643, 647, 648, 649, 650, 949, 950, 951, 952, 959, 962, 963, 966, 967, 968, 971, 972, 973, 974, 977, 978, 979, 980, 981, 984, 985, 986, 987, 988]
  rw [original317_pending_window_0000_0250, original317_pending_window_0250_0500, original317_pending_window_0500_0750, original317_pending_window_0750_1000, original317_pending_window_1000_1110] <;> rfl

#print axioms original317_pending_addresses_split_exact

end FiniteTopology.WeakDeletionAddSixTwoBeat
