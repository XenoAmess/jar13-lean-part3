module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed025_108Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor16

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r058 : Route := ⟨[1536, 1920, 1920, 2016, 2016, 1920, 1920, 0, 0, 0, 0],[0, 0, 0, 0, 15, 15, 15, 15, 63, 63],[7, 8, 9, 10, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 0, 1, 2, 3]⟩

theorem r058_denies (order : StrictOrder 11 r058.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r058 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed025_108.denies_at_legacy_labels) order

def r162 : Route := ⟨[1920, 1920, 2016, 2016, 2016, 1920, 1920, 0, 0, 0, 0],[0, 0, 0, 0, 15, 15, 15, 15, 63, 63],[7, 8, 9, 10, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 0, 1, 2, 3]⟩

theorem r162_denies (order : StrictOrder 11 r162.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r162 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed025_108.denies_at_legacy_labels) order

def r211 : Route := ⟨[1920, 1920, 2032, 2032, 1920, 1920, 1920, 0, 0, 0, 0],[0, 0, 0, 0, 15, 15, 15, 15, 63, 63],[7, 8, 9, 10, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 0, 1, 2, 3]⟩

theorem r211_denies (order : StrictOrder 11 r211.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r211 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed025_108.denies_at_legacy_labels) order

def r213 : Route := ⟨[1920, 1920, 2032, 2032, 1792, 1920, 1920, 0, 0, 0, 0],[0, 0, 0, 0, 15, 15, 15, 15, 63, 63],[7, 8, 9, 10, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 0, 1, 2, 3]⟩

theorem r213_denies (order : StrictOrder 11 r213.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r213 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed025_108.denies_at_legacy_labels) order

def r215 : Route := ⟨[1920, 1920, 2032, 2032, 1536, 1920, 1920, 0, 0, 0, 0],[0, 0, 0, 0, 15, 15, 15, 15, 63, 63],[7, 8, 9, 10, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 0, 1, 2, 3]⟩

theorem r215_denies (order : StrictOrder 11 r215.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r215 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed025_108.denies_at_legacy_labels) order

#print axioms r058_denies
#print axioms r162_denies
#print axioms r211_denies
#print axioms r213_denies
#print axioms r215_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor16
