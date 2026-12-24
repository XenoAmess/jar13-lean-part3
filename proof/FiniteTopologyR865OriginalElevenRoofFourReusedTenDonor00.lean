module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed028_012Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor00

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r018 : Route := ⟨[1792, 1792, 1920, 384, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 7, 15, 31, 31],[9, 10, 8, 7, 6, 0, 1, 2, 4, 5],[5, 6, 7, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r018_denies (order : StrictOrder 11 r018.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r018 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_012.denies_at_legacy_labels) order

def r025 : Route := ⟨[1664, 1664, 1280, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 7, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 3, 4, 5],[5, 6, 7, 7, 8, 9, 4, 2, 3, 0, 1]⟩

theorem r025_denies (order : StrictOrder 11 r025.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r025 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_012.denies_at_legacy_labels) order

def r029 : Route := ⟨[1792, 1792, 1280, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 7, 15, 31, 31],[9, 10, 8, 7, 6, 0, 1, 3, 4, 5],[5, 6, 5, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r029_denies (order : StrictOrder 11 r029.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r029 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_012.denies_at_legacy_labels) order

def r030 : Route := ⟨[1536, 1792, 1792, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 7, 15, 31, 31],[9, 10, 8, 7, 6, 1, 2, 3, 4, 5],[5, 5, 6, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r030_denies (order : StrictOrder 11 r030.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r030 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_012.denies_at_legacy_labels) order

def r051 : Route := ⟨[1664, 1664, 1920, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 7, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 2, 4, 5],[5, 6, 7, 8, 8, 9, 4, 2, 3, 0, 1]⟩

theorem r051_denies (order : StrictOrder 11 r051.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r051 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_012.denies_at_legacy_labels) order

def r056 : Route := ⟨[1792, 1792, 1920, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 7, 15, 31, 31],[9, 10, 8, 7, 6, 0, 1, 2, 4, 5],[5, 6, 7, 8, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r056_denies (order : StrictOrder 11 r056.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r056 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_012.denies_at_legacy_labels) order

#print axioms r018_denies
#print axioms r025_denies
#print axioms r029_denies
#print axioms r030_denies
#print axioms r051_denies
#print axioms r056_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor00
