module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed028_070Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor10

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r012 : Route := ⟨[1664, 1792, 1920, 384, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 11, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 2, 4, 5],[5, 6, 7, 7, 8, 9, 4, 2, 3, 0, 1]⟩

theorem r012_denies (order : StrictOrder 11 r012.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r012 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_070.denies_at_legacy_labels) order

def r026 : Route := ⟨[1664, 1152, 1792, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 11, 15, 31, 31],[9, 10, 7, 8, 6, 0, 2, 3, 4, 5],[5, 5, 6, 7, 8, 9, 4, 2, 3, 0, 1]⟩

theorem r026_denies (order : StrictOrder 11 r026.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r026 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_070.denies_at_legacy_labels) order

def r027 : Route := ⟨[1536, 1664, 1792, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 11, 15, 31, 31],[9, 10, 7, 8, 6, 1, 2, 3, 4, 5],[5, 5, 6, 7, 8, 9, 4, 2, 3, 0, 1]⟩

theorem r027_denies (order : StrictOrder 11 r027.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r027 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_070.denies_at_legacy_labels) order

def r055 : Route := ⟨[1792, 1664, 1920, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 11, 15, 31, 31],[9, 10, 8, 7, 6, 0, 1, 2, 4, 5],[5, 6, 7, 8, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r055_denies (order : StrictOrder 11 r055.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r055 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_070.denies_at_legacy_labels) order

#print axioms r012_denies
#print axioms r026_denies
#print axioms r027_denies
#print axioms r055_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor10
