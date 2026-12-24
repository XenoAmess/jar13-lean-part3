module

public import FiniteTopologyR865OriginalEightSelectedDepthSemantics
public import ThirteenOneBeatMarkedLinks06

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open Topology WeakDeletionDepthOutcome WeakTwoThirteenEightDepthBanks
open ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 70000

namespace SelectedDepthC19

theorem marked_entries_checked : AnchoredLinks.C19.entries.all selectedOneBeatRoute = true := by
  decide +kernel

theorem no_deep_of_old_route {mark : Fin 12} {raw : Rows}
    (scanned : raw ∈ scannedMarkedRows AnchoredChecks.C19.core mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  obtain ⟨entry,listed,rfl,rfl⟩ := observed_entry_has_route
    (AnchoredLinks.C19.written_covered mark) (AnchoredChecks.C19.admits mark scanned)
  have proof := List.all_eq_true.mp marked_entries_checked entry listed
  exact no_deep_endpoint_of_selected_one_beat_row ord entry.mark proof

#print axioms marked_entries_checked
#print axioms no_deep_of_old_route

end SelectedDepthC19

namespace SelectedDepthC20

theorem marked_entries_checked : AnchoredLinks.C20.entries.all selectedOneBeatRoute = true := by
  decide +kernel

theorem no_deep_of_old_route {mark : Fin 12} {raw : Rows}
    (scanned : raw ∈ scannedMarkedRows AnchoredChecks.C20.core mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  obtain ⟨entry,listed,rfl,rfl⟩ := observed_entry_has_route
    (AnchoredLinks.C20.written_covered mark) (AnchoredChecks.C20.admits mark scanned)
  have proof := List.all_eq_true.mp marked_entries_checked entry listed
  exact no_deep_endpoint_of_selected_one_beat_row ord entry.mark proof

#print axioms marked_entries_checked
#print axioms no_deep_of_old_route

end SelectedDepthC20

namespace SelectedDepthC21

theorem marked_entries_checked : AnchoredLinks.C21.entries.all selectedOneBeatRoute = true := by
  decide +kernel

theorem no_deep_of_old_route {mark : Fin 12} {raw : Rows}
    (scanned : raw ∈ scannedMarkedRows AnchoredChecks.C21.core mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  obtain ⟨entry,listed,rfl,rfl⟩ := observed_entry_has_route
    (AnchoredLinks.C21.written_covered mark) (AnchoredChecks.C21.admits mark scanned)
  have proof := List.all_eq_true.mp marked_entries_checked entry listed
  exact no_deep_endpoint_of_selected_one_beat_row ord entry.mark proof

#print axioms marked_entries_checked
#print axioms no_deep_of_old_route

end SelectedDepthC21

end FiniteTopology.WeakTwoThirteenEightTallBoundary
