module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed031_101Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor07

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r063 : Route := ⟨[1792, 1792, 1792, 2016, 2016, 1920, 1920, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7, 31, 31],[8, 9, 10, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 0, 0, 1, 2]⟩

theorem r063_denies (order : StrictOrder 11 r063.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r063 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed031_101.denies_at_legacy_labels) order

def r066 : Route := ⟨[1792, 1792, 1920, 2016, 2016, 1792, 1920, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7, 31, 31],[8, 9, 10, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 0, 0, 1, 2]⟩

theorem r066_denies (order : StrictOrder 11 r066.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r066 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed031_101.denies_at_legacy_labels) order

def r101 : Route := ⟨[1792, 1792, 1792, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7, 31, 31],[8, 9, 10, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 3, 0, 1, 2]⟩

theorem r101_denies (order : StrictOrder 11 r101.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r101 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed031_101.denies_at_legacy_labels) order

def r109 : Route := ⟨[1792, 1792, 1920, 1888, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7, 31, 31],[8, 9, 10, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 0, 0, 1, 2]⟩

theorem r109_denies (order : StrictOrder 11 r109.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r109 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed031_101.denies_at_legacy_labels) order

def r112 : Route := ⟨[1792, 1920, 1920, 1888, 1888, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 7, 7, 7, 7, 7, 31, 31],[8, 9, 10, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 0, 0, 1, 2]⟩

theorem r112_denies (order : StrictOrder 11 r112.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r112 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed031_101.denies_at_legacy_labels) order

#print axioms r063_denies
#print axioms r066_denies
#print axioms r101_denies
#print axioms r109_denies
#print axioms r112_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor07
