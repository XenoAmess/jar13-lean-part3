module

public import FiniteTopologyR865OriginalEightSelectedDepthSemantics
public import ThirteenOneBeatMarkedLinks02

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open Topology WeakDeletionDepthOutcome WeakTwoThirteenEightDepthBanks
open ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 70000

namespace SelectedDepthC06

theorem marked_entries_checked : AnchoredLinks.C06.entries.all selectedOneBeatRoute = true := by
  decide +kernel

theorem no_deep_of_old_route {mark : Fin 12} {raw : Rows}
    (scanned : raw ∈ scannedMarkedRows AnchoredChecks.C06.core mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  obtain ⟨entry,listed,rfl,rfl⟩ := observed_entry_has_route
    (AnchoredLinks.C06.written_covered mark) (AnchoredChecks.C06.admits mark scanned)
  have proof := List.all_eq_true.mp marked_entries_checked entry listed
  exact no_deep_endpoint_of_selected_one_beat_row ord entry.mark proof

#print axioms marked_entries_checked
#print axioms no_deep_of_old_route

end SelectedDepthC06

namespace SelectedDepthC07

theorem marked_entries_checked : AnchoredLinks.C07.entries.all selectedOneBeatRoute = true := by
  decide +kernel

theorem no_deep_of_old_route {mark : Fin 12} {raw : Rows}
    (scanned : raw ∈ scannedMarkedRows AnchoredChecks.C07.core mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  obtain ⟨entry,listed,rfl,rfl⟩ := observed_entry_has_route
    (AnchoredLinks.C07.written_covered mark) (AnchoredChecks.C07.admits mark scanned)
  have proof := List.all_eq_true.mp marked_entries_checked entry listed
  exact no_deep_endpoint_of_selected_one_beat_row ord entry.mark proof

#print axioms marked_entries_checked
#print axioms no_deep_of_old_route

end SelectedDepthC07

namespace SelectedDepthC08

theorem marked_entries_checked : AnchoredLinks.C08.entries.all selectedOneBeatRoute = true := by
  decide +kernel

theorem no_deep_of_old_route {mark : Fin 12} {raw : Rows}
    (scanned : raw ∈ scannedMarkedRows AnchoredChecks.C08.core mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  obtain ⟨entry,listed,rfl,rfl⟩ := observed_entry_has_route
    (AnchoredLinks.C08.written_covered mark) (AnchoredChecks.C08.admits mark scanned)
  have proof := List.all_eq_true.mp marked_entries_checked entry listed
  exact no_deep_endpoint_of_selected_one_beat_row ord entry.mark proof

#print axioms marked_entries_checked
#print axioms no_deep_of_old_route

end SelectedDepthC08

end FiniteTopology.WeakTwoThirteenEightTallBoundary
