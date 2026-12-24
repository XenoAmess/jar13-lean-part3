module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed028_110Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor04

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r001 : Route := ⟨[1920, 896, 1408, 384, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 13, 14, 15, 31, 31],[9, 10, 7, 8, 6, 1, 2, 0, 4, 5],[7, 5, 6, 7, 8, 9, 4, 2, 3, 0, 1]⟩

theorem r001_denies (order : StrictOrder 11 r001.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r001 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_110.denies_at_legacy_labels) order

def r004 : Route := ⟨[1280, 1920, 896, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 13, 14, 15, 31, 31],[9, 10, 7, 8, 6, 2, 3, 1, 4, 5],[7, 7, 5, 6, 8, 9, 4, 2, 3, 0, 1]⟩

theorem r004_denies (order : StrictOrder 11 r004.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r004 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_110.denies_at_legacy_labels) order

def r010 : Route := ⟨[1536, 1920, 896, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 13, 14, 15, 31, 31],[9, 10, 7, 8, 6, 2, 3, 1, 4, 5],[7, 7, 5, 6, 8, 9, 4, 2, 3, 0, 1]⟩

theorem r010_denies (order : StrictOrder 11 r010.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r010 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_110.denies_at_legacy_labels) order

def r048 : Route := ⟨[1920, 896, 1408, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 13, 14, 15, 31, 31],[9, 10, 7, 8, 6, 1, 2, 0, 4, 5],[7, 5, 6, 8, 8, 9, 4, 2, 3, 0, 1]⟩

theorem r048_denies (order : StrictOrder 11 r048.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r048 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_110.denies_at_legacy_labels) order

#print axioms r001_denies
#print axioms r004_denies
#print axioms r010_denies
#print axioms r048_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor04
