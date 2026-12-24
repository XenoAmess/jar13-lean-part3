module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed028_056Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor20

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r068 : Route := ⟨[1408, 1664, 1920, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 11, 15, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[7, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r068_denies (order : StrictOrder 11 r068.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r068 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_056.denies_at_legacy_labels) order

def r069 : Route := ⟨[384, 1664, 1920, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 11, 15, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[7, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r069_denies (order : StrictOrder 11 r069.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r069 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_056.denies_at_legacy_labels) order

def r070 : Route := ⟨[1664, 1664, 1920, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 11, 15, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r070_denies (order : StrictOrder 11 r070.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r070 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_056.denies_at_legacy_labels) order

def r071 : Route := ⟨[1152, 1664, 1920, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 11, 15, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r071_denies (order : StrictOrder 11 r071.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r071 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_056.denies_at_legacy_labels) order

def r080 : Route := ⟨[1792, 1664, 1920, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 11, 15, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[7, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r080_denies (order : StrictOrder 11 r080.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r080 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_056.denies_at_legacy_labels) order

def r081 : Route := ⟨[1280, 1664, 1920, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 11, 15, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[7, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r081_denies (order : StrictOrder 11 r081.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r081 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_056.denies_at_legacy_labels) order

def r083 : Route := ⟨[1536, 1664, 1920, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 11, 15, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r083_denies (order : StrictOrder 11 r083.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r083 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_056.denies_at_legacy_labels) order

def r139 : Route := ⟨[1664, 1920, 1984, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 11, 15, 63, 63],[9, 10, 8, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r139_denies (order : StrictOrder 11 r139.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r139 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_056.denies_at_legacy_labels) order

def r190 : Route := ⟨[1664, 1920, 1888, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 11, 15, 63, 63],[9, 10, 8, 7, 5, 6, 0, 1, 3, 4],[6, 7, 8, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r190_denies (order : StrictOrder 11 r190.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r190 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_056.denies_at_legacy_labels) order

def r224 : Route := ⟨[1664, 1920, 2032, 2032, 1792, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 11, 15, 63, 63],[9, 10, 8, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 3, 2, 0, 1]⟩

theorem r224_denies (order : StrictOrder 11 r224.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r224 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_056.denies_at_legacy_labels) order

def r226 : Route := ⟨[1408, 1920, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 11, 15, 63, 63],[8, 10, 9, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 3, 0, 2, 1]⟩

theorem r226_denies (order : StrictOrder 11 r226.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r226 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_056.denies_at_legacy_labels) order

def r227 : Route := ⟨[1664, 1920, 2032, 2032, 1536, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 7, 7, 11, 15, 63, 63],[9, 10, 8, 7, 5, 6, 0, 1, 2, 3],[6, 7, 8, 9, 4, 4, 5, 3, 2, 0, 1]⟩

theorem r227_denies (order : StrictOrder 11 r227.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r227 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed028_056.denies_at_legacy_labels) order

#print axioms r068_denies
#print axioms r069_denies
#print axioms r070_denies
#print axioms r071_denies
#print axioms r080_denies
#print axioms r081_denies
#print axioms r083_denies
#print axioms r139_denies
#print axioms r190_denies
#print axioms r224_denies
#print axioms r226_denies
#print axioms r227_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor20
