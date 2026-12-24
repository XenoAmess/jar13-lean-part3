module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed016_013Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor21

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r265 : Route := ⟨[1664, 2016, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 3, 3, 7, 31, 31, 31, 31],[9, 10, 7, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 2, 0, 0, 1]⟩

theorem r265_denies (order : StrictOrder 11 r265.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r265 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed016_013.denies_at_legacy_labels) order

def r266 : Route := ⟨[1920, 2016, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0],[0, 0, 0, 3, 3, 7, 31, 31, 31, 31],[9, 10, 7, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 2, 0, 0, 1]⟩

theorem r266_denies (order : StrictOrder 11 r266.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r266 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed016_013.denies_at_legacy_labels) order

def r286 : Route := ⟨[1792, 1888, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 3, 3, 7, 31, 31, 31, 31],[9, 10, 8, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 3, 2, 0, 1]⟩

theorem r286_denies (order : StrictOrder 11 r286.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r286 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed016_013.denies_at_legacy_labels) order

def r287 : Route := ⟨[1920, 1888, 1888, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 3, 3, 7, 31, 31, 31, 31],[9, 10, 8, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 2, 2, 0, 1]⟩

theorem r287_denies (order : StrictOrder 11 r287.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r287 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed016_013.denies_at_legacy_labels) order

#print axioms r265_denies
#print axioms r266_denies
#print axioms r286_denies
#print axioms r287_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor21
