module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed028_003Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor22

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r082 : Route := ⟨[1792, 1152, 1920, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 7, 15, 63, 63],[8, 9, 10, 7, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r082_denies (order : StrictOrder 11 r082.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r082 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_003.denies_at_legacy_labels) order

def r095 : Route := ⟨[1792, 1792, 1920, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 7, 15, 63, 63],[8, 9, 10, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r095_denies (order : StrictOrder 11 r095.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r095 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_003.denies_at_legacy_labels) order

def r096 : Route := ⟨[1536, 1792, 1920, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 7, 15, 63, 63],[8, 9, 10, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r096_denies (order : StrictOrder 11 r096.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r096 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_003.denies_at_legacy_labels) order

def r145 : Route := ⟨[1792, 1920, 1984, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 7, 15, 63, 63],[8, 9, 10, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r145_denies (order : StrictOrder 11 r145.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r145 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_003.denies_at_legacy_labels) order

def r199 : Route := ⟨[1792, 1920, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 7, 15, 63, 63],[8, 9, 10, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 0, 1, 2]⟩

theorem r199_denies (order : StrictOrder 11 r199.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r199 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_003.denies_at_legacy_labels) order

def r232 : Route := ⟨[1792, 1920, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 7, 15, 63, 63],[8, 9, 10, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 3, 0, 1, 2]⟩

theorem r232_denies (order : StrictOrder 11 r232.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r232 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_003.denies_at_legacy_labels) order

def r233 : Route := ⟨[1792, 1920, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 7, 15, 63, 63],[8, 9, 10, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 3, 0, 1, 2]⟩

theorem r233_denies (order : StrictOrder 11 r233.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r233 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_003.denies_at_legacy_labels) order

#print axioms r082_denies
#print axioms r095_denies
#print axioms r096_denies
#print axioms r145_denies
#print axioms r199_denies
#print axioms r232_denies
#print axioms r233_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor22
