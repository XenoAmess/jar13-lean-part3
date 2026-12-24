module

public import FiniteTopologyR865OriginalEightSelectedDepthSemantics
public import ThirteenOneBeatMarkedLinks10

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open Topology WeakDeletionDepthOutcome WeakTwoThirteenEightDepthBanks
open ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 70000

namespace SelectedDepthC31

theorem marked_entries_checked : AnchoredLinks.C31.entries.all selectedOneBeatRoute = true := by
  decide +kernel

theorem no_deep_of_old_route {mark : Fin 12} {raw : Rows}
    (scanned : raw ∈ scannedMarkedRows AnchoredChecks.C31.core mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  obtain ⟨entry,listed,rfl,rfl⟩ := observed_entry_has_route
    (AnchoredLinks.C31.written_covered mark) (AnchoredChecks.C31.admits mark scanned)
  have proof := List.all_eq_true.mp marked_entries_checked entry listed
  exact no_deep_endpoint_of_selected_one_beat_row ord entry.mark proof

#print axioms marked_entries_checked
#print axioms no_deep_of_old_route

end SelectedDepthC31

namespace SelectedDepthC33

theorem marked_entries_checked : AnchoredLinks.C33.entries.all selectedOneBeatRoute = true := by
  decide +kernel

theorem no_deep_of_old_route {mark : Fin 12} {raw : Rows}
    (scanned : raw ∈ scannedMarkedRows AnchoredChecks.C33.core mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  obtain ⟨entry,listed,rfl,rfl⟩ := observed_entry_has_route
    (AnchoredLinks.C33.written_covered mark) (AnchoredChecks.C33.admits mark scanned)
  have proof := List.all_eq_true.mp marked_entries_checked entry listed
  exact no_deep_endpoint_of_selected_one_beat_row ord entry.mark proof

#print axioms marked_entries_checked
#print axioms no_deep_of_old_route

end SelectedDepthC33

namespace SelectedDepthC34

theorem marked_entries_checked : AnchoredLinks.C34.entries.all selectedOneBeatRoute = true := by
  decide +kernel

theorem no_deep_of_old_route {mark : Fin 12} {raw : Rows}
    (scanned : raw ∈ scannedMarkedRows AnchoredChecks.C34.core mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  obtain ⟨entry,listed,rfl,rfl⟩ := observed_entry_has_route
    (AnchoredLinks.C34.written_covered mark) (AnchoredChecks.C34.admits mark scanned)
  have proof := List.all_eq_true.mp marked_entries_checked entry listed
  exact no_deep_endpoint_of_selected_one_beat_row ord entry.mark proof

#print axioms marked_entries_checked
#print axioms no_deep_of_old_route

end SelectedDepthC34

end FiniteTopology.WeakTwoThirteenEightTallBoundary
