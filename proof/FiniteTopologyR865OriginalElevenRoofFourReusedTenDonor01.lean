module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed032_079Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor01

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r172 : Route := ⟨[1920, 384, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 63, 63, 63],[9, 10, 7, 8, 5, 6, 0, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r172_denies (order : StrictOrder 11 r172.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r172 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_079.denies_at_legacy_labels) order

def r176 : Route := ⟨[1792, 1920, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 63, 63, 63],[9, 10, 7, 8, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r176_denies (order : StrictOrder 11 r176.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r176 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_079.denies_at_legacy_labels) order

def r181 : Route := ⟨[1280, 1920, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 63, 63, 63],[9, 10, 7, 8, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r181_denies (order : StrictOrder 11 r181.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r181 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_079.denies_at_legacy_labels) order

def r182 : Route := ⟨[1536, 1920, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 63, 63, 63],[9, 10, 7, 8, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r182_denies (order : StrictOrder 11 r182.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r182 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_079.denies_at_legacy_labels) order

def r256 : Route := ⟨[1920, 1856, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 63, 63, 63],[9, 10, 7, 8, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r256_denies (order : StrictOrder 11 r256.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r256 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_079.denies_at_legacy_labels) order

def r277 : Route := ⟨[1920, 1632, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 15, 63, 63, 63],[9, 10, 7, 8, 5, 6, 0, 2, 3, 4],[6, 7, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r277_denies (order : StrictOrder 11 r277.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r277 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed032_079.denies_at_legacy_labels) order

#print axioms r172_denies
#print axioms r176_denies
#print axioms r181_denies
#print axioms r182_denies
#print axioms r256_denies
#print axioms r277_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor01
