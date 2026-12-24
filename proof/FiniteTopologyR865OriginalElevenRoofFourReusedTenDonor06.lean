module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed032_005Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor06

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r072 : Route := ⟨[1664, 1664, 1664, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 3, 3, 7, 7, 7, 31, 31],[9, 10, 7, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 2, 0, 0, 1]⟩

theorem r072_denies (order : StrictOrder 11 r072.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r072 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_005.denies_at_legacy_labels) order

def r075 : Route := ⟨[1664, 1664, 1920, 2016, 2016, 1536, 1792, 0, 0, 0, 0],[0, 0, 0, 3, 3, 7, 7, 7, 31, 31],[9, 10, 7, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 2, 0, 0, 1]⟩

theorem r075_denies (order : StrictOrder 11 r075.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r075 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_005.denies_at_legacy_labels) order

def r102 : Route := ⟨[1792, 1792, 1792, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 3, 3, 7, 7, 7, 31, 31],[9, 10, 8, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 3, 2, 0, 1]⟩

theorem r102_denies (order : StrictOrder 11 r102.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r102 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_005.denies_at_legacy_labels) order

def r110 : Route := ⟨[1792, 1792, 1920, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 3, 3, 7, 7, 7, 31, 31],[9, 10, 8, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 2, 2, 0, 1]⟩

theorem r110_denies (order : StrictOrder 11 r110.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r110 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_005.denies_at_legacy_labels) order

def r113 : Route := ⟨[1792, 1920, 1920, 1888, 1888, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 3, 3, 7, 7, 7, 31, 31],[9, 10, 8, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 2, 2, 0, 1]⟩

theorem r113_denies (order : StrictOrder 11 r113.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r113 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_005.denies_at_legacy_labels) order

#print axioms r072_denies
#print axioms r075_denies
#print axioms r102_denies
#print axioms r110_denies
#print axioms r113_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor06
