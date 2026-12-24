module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed028_095Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r002 : Route := ⟨[1792, 1920, 1408, 384, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 13, 15, 31, 31],[10, 9, 8, 7, 6, 0, 2, 1, 4, 5],[5, 7, 6, 7, 8, 9, 4, 3, 2, 1, 0]⟩

theorem r002_denies (order : StrictOrder 11 r002.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r002 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_095.denies_at_legacy_labels) order

def r011 : Route := ⟨[1664, 1280, 1920, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 13, 15, 31, 31],[10, 9, 7, 8, 6, 0, 3, 2, 4, 5],[5, 7, 7, 6, 8, 9, 4, 2, 3, 1, 0]⟩

theorem r011_denies (order : StrictOrder 11 r011.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r011 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_095.denies_at_legacy_labels) order

def r013 : Route := ⟨[1664, 768, 1920, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 13, 15, 31, 31],[10, 9, 7, 8, 6, 0, 3, 2, 4, 5],[5, 7, 7, 6, 8, 9, 4, 2, 3, 1, 0]⟩

theorem r013_denies (order : StrictOrder 11 r013.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r013 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_095.denies_at_legacy_labels) order

def r017 : Route := ⟨[1792, 1280, 1920, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 13, 15, 31, 31],[10, 9, 8, 7, 6, 0, 3, 2, 4, 5],[5, 5, 7, 6, 8, 9, 4, 3, 2, 1, 0]⟩

theorem r017_denies (order : StrictOrder 11 r017.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r017 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_095.denies_at_legacy_labels) order

def r019 : Route := ⟨[1792, 768, 1920, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 13, 15, 31, 31],[10, 9, 8, 7, 6, 0, 3, 2, 4, 5],[5, 5, 7, 6, 8, 9, 4, 3, 2, 1, 0]⟩

theorem r019_denies (order : StrictOrder 11 r019.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r019 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_095.denies_at_legacy_labels) order

def r022 : Route := ⟨[1536, 1792, 1920, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 13, 15, 31, 31],[10, 9, 8, 7, 6, 1, 3, 2, 4, 5],[5, 5, 7, 6, 8, 9, 4, 3, 2, 1, 0]⟩

theorem r022_denies (order : StrictOrder 11 r022.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r022 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_095.denies_at_legacy_labels) order

def r049 : Route := ⟨[1664, 1920, 1408, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 13, 15, 31, 31],[10, 9, 7, 8, 6, 0, 2, 1, 4, 5],[5, 7, 6, 8, 8, 9, 4, 2, 3, 1, 0]⟩

theorem r049_denies (order : StrictOrder 11 r049.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r049 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_095.denies_at_legacy_labels) order

def r052 : Route := ⟨[1792, 1920, 1408, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 7, 13, 15, 31, 31],[10, 9, 8, 7, 6, 0, 2, 1, 4, 5],[5, 7, 6, 8, 8, 9, 4, 3, 2, 1, 0]⟩

theorem r052_denies (order : StrictOrder 11 r052.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r052 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_095.denies_at_legacy_labels) order

#print axioms r002_denies
#print axioms r011_denies
#print axioms r013_denies
#print axioms r017_denies
#print axioms r019_denies
#print axioms r022_denies
#print axioms r049_denies
#print axioms r052_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor08
