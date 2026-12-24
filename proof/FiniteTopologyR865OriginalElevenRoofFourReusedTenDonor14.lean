module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed034_110Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor14

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r168 : Route := ⟨[1664, 1664, 2016, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[0, 0, 0, 3, 3, 7, 7, 31, 31, 31],[9, 10, 7, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 2, 0, 0, 1]⟩

theorem r168_denies (order : StrictOrder 11 r168.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r168 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed034_110.denies_at_legacy_labels) order

def r170 : Route := ⟨[1664, 1920, 2016, 2016, 2016, 1536, 1792, 0, 0, 0, 0],[0, 0, 0, 3, 3, 7, 7, 31, 31, 31],[9, 10, 7, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 2, 0, 0, 1]⟩

theorem r170_denies (order : StrictOrder 11 r170.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r170 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed034_110.denies_at_legacy_labels) order

def r204 : Route := ⟨[1792, 1792, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 3, 3, 7, 7, 31, 31, 31],[9, 10, 8, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 3, 2, 0, 1]⟩

theorem r204_denies (order : StrictOrder 11 r204.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r204 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed034_110.denies_at_legacy_labels) order

def r209 : Route := ⟨[1792, 1920, 1888, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 3, 3, 7, 7, 31, 31, 31],[9, 10, 8, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 2, 2, 0, 1]⟩

theorem r209_denies (order : StrictOrder 11 r209.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r209 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed034_110.denies_at_legacy_labels) order

def r210 : Route := ⟨[1920, 1920, 1888, 1888, 1888, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 3, 3, 7, 7, 31, 31, 31],[9, 10, 8, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 2, 2, 0, 1]⟩

theorem r210_denies (order : StrictOrder 11 r210.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r210 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed034_110.denies_at_legacy_labels) order

#print axioms r168_denies
#print axioms r170_denies
#print axioms r204_denies
#print axioms r209_denies
#print axioms r210_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor14
