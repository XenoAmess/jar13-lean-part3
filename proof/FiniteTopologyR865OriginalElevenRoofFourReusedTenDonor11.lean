module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed029_063Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r037 : Route := ⟨[1792, 1920, 384, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 31, 31, 31],[9, 10, 8, 7, 6, 0, 1, 3, 4, 5],[5, 6, 6, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r037_denies (order : StrictOrder 11 r037.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r037 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_063.denies_at_legacy_labels) order

def r041 : Route := ⟨[1664, 1792, 1920, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 31, 31, 31],[9, 10, 8, 7, 6, 1, 2, 3, 4, 5],[6, 5, 6, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r041_denies (order : StrictOrder 11 r041.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r041 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_063.denies_at_legacy_labels) order

def r042 : Route := ⟨[1664, 1280, 1920, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 31, 31, 31],[9, 10, 7, 8, 6, 0, 2, 3, 4, 5],[5, 6, 6, 7, 8, 9, 4, 2, 3, 0, 1]⟩

theorem r042_denies (order : StrictOrder 11 r042.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r042 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_063.denies_at_legacy_labels) order

def r044 : Route := ⟨[1792, 1792, 1920, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 31, 31, 31],[9, 10, 8, 7, 6, 1, 2, 3, 4, 5],[5, 5, 6, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r044_denies (order : StrictOrder 11 r044.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r044 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_063.denies_at_legacy_labels) order

def r045 : Route := ⟨[1792, 1280, 1920, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 31, 31, 31],[9, 10, 8, 7, 6, 0, 2, 3, 4, 5],[5, 5, 6, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r045_denies (order : StrictOrder 11 r045.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r045 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_063.denies_at_legacy_labels) order

def r046 : Route := ⟨[1536, 1792, 1920, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 31, 31, 31],[9, 10, 8, 7, 6, 1, 2, 3, 4, 5],[5, 5, 6, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r046_denies (order : StrictOrder 11 r046.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r046 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_063.denies_at_legacy_labels) order

def r130 : Route := ⟨[1664, 1920, 1856, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 31, 31, 31],[9, 10, 7, 8, 6, 0, 1, 3, 4, 5],[5, 6, 7, 7, 8, 9, 4, 2, 3, 0, 1]⟩

theorem r130_denies (order : StrictOrder 11 r130.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r130 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_063.denies_at_legacy_labels) order

def r131 : Route := ⟨[1792, 1920, 1856, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 15, 31, 31, 31],[9, 10, 8, 7, 6, 0, 1, 3, 4, 5],[5, 6, 7, 7, 8, 9, 4, 3, 2, 0, 1]⟩

theorem r131_denies (order : StrictOrder 11 r131.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r131 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_063.denies_at_legacy_labels) order

#print axioms r037_denies
#print axioms r041_denies
#print axioms r042_denies
#print axioms r044_denies
#print axioms r045_denies
#print axioms r046_denies
#print axioms r130_denies
#print axioms r131_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor11
