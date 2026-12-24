module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed016_080Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r122 : Route := ⟨[1792, 384, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 31, 31, 31, 31],[9, 10, 8, 7, 6, 0, 2, 3, 4, 5],[5, 6, 6, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r122_denies (order : StrictOrder 11 r122.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r122 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed016_080.denies_at_legacy_labels) order

def r125 : Route := ⟨[1664, 1792, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 31, 31, 31, 31],[9, 10, 8, 7, 6, 1, 2, 3, 4, 5],[6, 5, 6, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r125_denies (order : StrictOrder 11 r125.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r125 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed016_080.denies_at_legacy_labels) order

def r126 : Route := ⟨[1152, 1792, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 31, 31, 31, 31],[9, 10, 8, 7, 6, 1, 2, 3, 4, 5],[6, 5, 6, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r126_denies (order : StrictOrder 11 r126.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r126 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed016_080.denies_at_legacy_labels) order

def r127 : Route := ⟨[1792, 1792, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 31, 31, 31, 31],[9, 10, 8, 7, 6, 1, 2, 3, 4, 5],[5, 5, 6, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r127_denies (order : StrictOrder 11 r127.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r127 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed016_080.denies_at_legacy_labels) order

def r128 : Route := ⟨[1280, 1792, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 31, 31, 31, 31],[9, 10, 8, 7, 6, 1, 2, 3, 4, 5],[5, 5, 6, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r128_denies (order : StrictOrder 11 r128.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r128 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed016_080.denies_at_legacy_labels) order

def r129 : Route := ⟨[1536, 1792, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 31, 31, 31, 31],[9, 10, 8, 7, 6, 1, 2, 3, 4, 5],[5, 5, 6, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r129_denies (order : StrictOrder 11 r129.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r129 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed016_080.denies_at_legacy_labels) order

def r247 : Route := ⟨[1664, 1856, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 31, 31, 31, 31],[9, 10, 7, 8, 6, 0, 2, 3, 4, 5],[5, 6, 6, 7, 8, 9, 4, 2, 3, 0, 1]⟩

theorem r247_denies (order : StrictOrder 11 r247.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r247 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed016_080.denies_at_legacy_labels) order

def r248 : Route := ⟨[1792, 1856, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 31, 31, 31, 31],[9, 10, 8, 7, 6, 0, 2, 3, 4, 5],[5, 6, 6, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r248_denies (order : StrictOrder 11 r248.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r248 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed016_080.denies_at_legacy_labels) order

def r249 : Route := ⟨[1792, 1984, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 31, 31, 31, 31],[9, 10, 8, 7, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 4, 4, 3, 2, 0, 1]⟩

theorem r249_denies (order : StrictOrder 11 r249.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r249 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed016_080.denies_at_legacy_labels) order

#print axioms r122_denies
#print axioms r125_denies
#print axioms r126_denies
#print axioms r127_denies
#print axioms r128_denies
#print axioms r129_denies
#print axioms r247_denies
#print axioms r248_denies
#print axioms r249_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor09
