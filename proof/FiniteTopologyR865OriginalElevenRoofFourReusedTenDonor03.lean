module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed028_004Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor03

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r016 : Route := ⟨[1792, 1792, 1152, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 7, 15, 31, 31],[8, 9, 10, 7, 6, 0, 1, 3, 4, 5],[5, 6, 7, 7, 8, 9, 4, 3, 0, 1, 2]⟩

theorem r016_denies (order : StrictOrder 11 r016.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r016 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_004.denies_at_legacy_labels) order

def r028 : Route := ⟨[1536, 1792, 1792, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 7, 15, 31, 31],[8, 9, 10, 7, 6, 1, 2, 3, 4, 5],[5, 5, 6, 7, 8, 9, 4, 3, 0, 1, 2]⟩

theorem r028_denies (order : StrictOrder 11 r028.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r028 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_004.denies_at_legacy_labels) order

def r043 : Route := ⟨[1792, 1792, 1920, 1984, 1984, 1984, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 7, 15, 31, 31],[8, 9, 10, 7, 6, 0, 1, 2, 4, 5],[5, 6, 7, 8, 8, 9, 4, 3, 0, 1, 2]⟩

theorem r043_denies (order : StrictOrder 11 r043.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r043 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_004.denies_at_legacy_labels) order

def r097 : Route := ⟨[1792, 1792, 1920, 2016, 2016, 1536, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 7, 15, 31, 31],[8, 9, 10, 7, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 4, 4, 3, 0, 1, 2]⟩

theorem r097_denies (order : StrictOrder 11 r097.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r097 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_004.denies_at_legacy_labels) order

#print axioms r016_denies
#print axioms r028_denies
#print axioms r043_denies
#print axioms r097_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor03
