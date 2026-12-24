module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed029_007Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor02

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r088 : Route := ⟨[1792, 1920, 384, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 15, 63, 63],[9, 10, 8, 7, 5, 6, 0, 1, 3, 4],[6, 7, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r088_denies (order : StrictOrder 11 r088.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r088 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_007.denies_at_legacy_labels) order

def r093 : Route := ⟨[1664, 1792, 1920, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 15, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[7, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r093_denies (order : StrictOrder 11 r093.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r093 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_007.denies_at_legacy_labels) order

def r094 : Route := ⟨[1664, 1280, 1920, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 15, 63, 63],[9, 10, 7, 8, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r094_denies (order : StrictOrder 11 r094.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r094 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_007.denies_at_legacy_labels) order

def r098 : Route := ⟨[1792, 1792, 1920, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 15, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r098_denies (order : StrictOrder 11 r098.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r098 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_007.denies_at_legacy_labels) order

def r099 : Route := ⟨[1792, 1280, 1920, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 15, 63, 63],[9, 10, 8, 7, 5, 6, 0, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r099_denies (order : StrictOrder 11 r099.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r099 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_007.denies_at_legacy_labels) order

def r100 : Route := ⟨[1536, 1792, 1920, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 15, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r100_denies (order : StrictOrder 11 r100.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r100 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_007.denies_at_legacy_labels) order

def r152 : Route := ⟨[1664, 1920, 1856, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 15, 63, 63],[9, 10, 7, 8, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r152_denies (order : StrictOrder 11 r152.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r152 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_007.denies_at_legacy_labels) order

def r153 : Route := ⟨[1792, 1920, 1856, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 15, 63, 63],[9, 10, 8, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r153_denies (order : StrictOrder 11 r153.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r153 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_007.denies_at_legacy_labels) order

def r203 : Route := ⟨[1792, 1920, 1632, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 15, 63, 63],[9, 10, 8, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r203_denies (order : StrictOrder 11 r203.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r203 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_007.denies_at_legacy_labels) order

def r234 : Route := ⟨[1792, 1920, 2032, 2032, 1536, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 15, 63, 63],[9, 10, 8, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 3, 2, 0, 1]⟩

theorem r234_denies (order : StrictOrder 11 r234.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r234 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed029_007.denies_at_legacy_labels) order

#print axioms r088_denies
#print axioms r093_denies
#print axioms r094_denies
#print axioms r098_denies
#print axioms r099_denies
#print axioms r100_denies
#print axioms r152_denies
#print axioms r153_denies
#print axioms r203_denies
#print axioms r234_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor02
