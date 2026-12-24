module

public import FiniteTopologyR865OriginalEightSelectedDepthSemantics
public import ThirteenOneBeatMarkedLinks13

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenEightTallBoundary

open Topology WeakDeletionDepthOutcome WeakTwoThirteenEightDepthBanks
open ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 70000

namespace SelectedDepthC43

theorem marked_entries_checked : AnchoredLinks.C43.entries.all selectedOneBeatRoute = true := by
  decide +kernel

theorem no_deep_of_old_route {mark : Fin 12} {raw : Rows}
    (scanned : raw ∈ scannedMarkedRows AnchoredChecks.C43.core mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  obtain ⟨entry,listed,rfl,rfl⟩ := observed_entry_has_route
    (AnchoredLinks.C43.written_covered mark) (AnchoredChecks.C43.admits mark scanned)
  have proof := List.all_eq_true.mp marked_entries_checked entry listed
  exact no_deep_endpoint_of_selected_one_beat_row ord entry.mark proof

#print axioms marked_entries_checked
#print axioms no_deep_of_old_route

end SelectedDepthC43

namespace SelectedDepthC44

theorem marked_entries_checked : AnchoredLinks.C44.entries.all selectedOneBeatRoute = true := by
  decide +kernel

theorem no_deep_of_old_route {mark : Fin 12} {raw : Rows}
    (scanned : raw ∈ scannedMarkedRows AnchoredChecks.C44.core mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  obtain ⟨entry,listed,rfl,rfl⟩ := observed_entry_has_route
    (AnchoredLinks.C44.written_covered mark) (AnchoredChecks.C44.admits mark scanned)
  have proof := List.all_eq_true.mp marked_entries_checked entry listed
  exact no_deep_endpoint_of_selected_one_beat_row ord entry.mark proof

#print axioms marked_entries_checked
#print axioms no_deep_of_old_route

end SelectedDepthC44

namespace SelectedDepthC45

theorem marked_entries_checked : AnchoredLinks.C45.entries.all selectedOneBeatRoute = true := by
  decide +kernel

theorem no_deep_of_old_route {mark : Fin 12} {raw : Rows}
    (scanned : raw ∈ scannedMarkedRows AnchoredChecks.C45.core mark)
    (ord : StrictOrder 13 raw) {b : Nat} :
    ¬ MarkedOrder.HasAtlasProfile (MarkedOrder.ofRows ord mark.castSucc) 8 1 b 2 := by
  obtain ⟨entry,listed,rfl,rfl⟩ := observed_entry_has_route
    (AnchoredLinks.C45.written_covered mark) (AnchoredChecks.C45.admits mark scanned)
  have proof := List.all_eq_true.mp marked_entries_checked entry listed
  exact no_deep_endpoint_of_selected_one_beat_row ord entry.mark proof

#print axioms marked_entries_checked
#print axioms no_deep_of_old_route

end SelectedDepthC45

end FiniteTopology.WeakTwoThirteenEightTallBoundary
