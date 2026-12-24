module

public import FiniteTopologyR865OriginalEightSelectedDepthSemantics
public import ThirteenOneBeatMarkedLinks05

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open Topology WeakDeletionDepthOutcome WeakTwoThirteenEightDepthBanks
open ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 70000

namespace SelectedDepthC15

theorem marked_entries_checked : AnchoredLinks.C15.entries.all selectedOneBeatRoute = true := by
  decide +kernel

theorem no_deep_of_old_route {mark : Fin 12} {raw : Rows}
    (scanned : raw ∈ scannedMarkedRows AnchoredChecks.C15.core mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  obtain ⟨entry,listed,rfl,rfl⟩ := observed_entry_has_route
    (AnchoredLinks.C15.written_covered mark) (AnchoredChecks.C15.admits mark scanned)
  have proof := List.all_eq_true.mp marked_entries_checked entry listed
  exact no_deep_endpoint_of_selected_one_beat_row ord entry.mark proof

#print axioms marked_entries_checked
#print axioms no_deep_of_old_route

end SelectedDepthC15

namespace SelectedDepthC17

theorem marked_entries_checked : AnchoredLinks.C17.entries.all selectedOneBeatRoute = true := by
  decide +kernel

theorem no_deep_of_old_route {mark : Fin 12} {raw : Rows}
    (scanned : raw ∈ scannedMarkedRows AnchoredChecks.C17.core mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  obtain ⟨entry,listed,rfl,rfl⟩ := observed_entry_has_route
    (AnchoredLinks.C17.written_covered mark) (AnchoredChecks.C17.admits mark scanned)
  have proof := List.all_eq_true.mp marked_entries_checked entry listed
  exact no_deep_endpoint_of_selected_one_beat_row ord entry.mark proof

#print axioms marked_entries_checked
#print axioms no_deep_of_old_route

end SelectedDepthC17

namespace SelectedDepthC18

theorem marked_entries_checked : AnchoredLinks.C18.entries.all selectedOneBeatRoute = true := by
  decide +kernel

theorem no_deep_of_old_route {mark : Fin 12} {raw : Rows}
    (scanned : raw ∈ scannedMarkedRows AnchoredChecks.C18.core mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  obtain ⟨entry,listed,rfl,rfl⟩ := observed_entry_has_route
    (AnchoredLinks.C18.written_covered mark) (AnchoredChecks.C18.admits mark scanned)
  have proof := List.all_eq_true.mp marked_entries_checked entry listed
  exact no_deep_endpoint_of_selected_one_beat_row ord entry.mark proof

#print axioms marked_entries_checked
#print axioms no_deep_of_old_route

end SelectedDepthC18

end FiniteTopology.WeakTwoThirteenEightTallBoundary
