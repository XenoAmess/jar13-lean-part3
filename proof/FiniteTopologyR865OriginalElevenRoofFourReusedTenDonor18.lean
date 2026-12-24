module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed012_073Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r179 : Route := ⟨[1792, 384, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 63, 63, 63],[9, 10, 8, 7, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r179_denies (order : StrictOrder 11 r179.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r179 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed012_073.denies_at_legacy_labels) order

def r184 : Route := ⟨[1664, 1792, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 63, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[7, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r184_denies (order : StrictOrder 11 r184.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r184 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed012_073.denies_at_legacy_labels) order

def r185 : Route := ⟨[1664, 1280, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 63, 63, 63],[9, 10, 7, 8, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r185_denies (order : StrictOrder 11 r185.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r185 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed012_073.denies_at_legacy_labels) order

def r186 : Route := ⟨[1792, 1792, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 63, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r186_denies (order : StrictOrder 11 r186.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r186 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed012_073.denies_at_legacy_labels) order

def r187 : Route := ⟨[1792, 1280, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 63, 63, 63],[9, 10, 8, 7, 5, 6, 0, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r187_denies (order : StrictOrder 11 r187.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r187 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed012_073.denies_at_legacy_labels) order

def r188 : Route := ⟨[1536, 1792, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 63, 63, 63],[9, 10, 8, 7, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r188_denies (order : StrictOrder 11 r188.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r188 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed012_073.denies_at_legacy_labels) order

def r258 : Route := ⟨[1664, 1856, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 63, 63, 63],[9, 10, 7, 8, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r258_denies (order : StrictOrder 11 r258.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r258 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed012_073.denies_at_legacy_labels) order

def r259 : Route := ⟨[1792, 1856, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 63, 63, 63],[9, 10, 8, 7, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r259_denies (order : StrictOrder 11 r259.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r259 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed012_073.denies_at_legacy_labels) order

def r282 : Route := ⟨[1792, 1632, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 7, 63, 63, 63],[9, 10, 8, 7, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 3, 2, 0, 1]⟩

theorem r282_denies (order : StrictOrder 11 r282.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r282 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed012_073.denies_at_legacy_labels) order

#print axioms r179_denies
#print axioms r184_denies
#print axioms r185_denies
#print axioms r186_denies
#print axioms r187_denies
#print axioms r188_denies
#print axioms r258_denies
#print axioms r259_denies
#print axioms r282_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor18
