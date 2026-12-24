module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed026_008Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor12

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r067 : Route := ⟨[1152, 1920, 1920, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 15, 63, 63],[8, 9, 10, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r067_denies (order : StrictOrder 11 r067.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r067 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed026_008.denies_at_legacy_labels) order

def r079 : Route := ⟨[1536, 1920, 1920, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 15, 63, 63],[8, 9, 10, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r079_denies (order : StrictOrder 11 r079.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r079 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed026_008.denies_at_legacy_labels) order

def r138 : Route := ⟨[1920, 1920, 1984, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 15, 63, 63],[8, 9, 10, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r138_denies (order : StrictOrder 11 r138.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r138 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed026_008.denies_at_legacy_labels) order

def r189 : Route := ⟨[1920, 1920, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 15, 63, 63],[8, 9, 10, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r189_denies (order : StrictOrder 11 r189.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r189 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed026_008.denies_at_legacy_labels) order

def r223 : Route := ⟨[1920, 1920, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 15, 63, 63],[8, 9, 10, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 3, 0, 1, 2]⟩

theorem r223_denies (order : StrictOrder 11 r223.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r223 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed026_008.denies_at_legacy_labels) order

def r225 : Route := ⟨[1920, 1920, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 15, 15, 63, 63],[8, 9, 10, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 3, 0, 1, 2]⟩

theorem r225_denies (order : StrictOrder 11 r225.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r225 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed026_008.denies_at_legacy_labels) order

#print axioms r067_denies
#print axioms r079_denies
#print axioms r138_denies
#print axioms r189_denies
#print axioms r223_denies
#print axioms r225_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor12
