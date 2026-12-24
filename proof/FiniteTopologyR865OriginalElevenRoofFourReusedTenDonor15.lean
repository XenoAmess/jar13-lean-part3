module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed037_094Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor15

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r252 : Route := ⟨[384, 1984, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 31, 63, 63, 63],[9, 10, 7, 8, 6, 5, 1, 2, 3, 4],[6, 6, 7, 8, 9, 5, 4, 2, 3, 0, 1]⟩

theorem r252_denies (order : StrictOrder 11 r252.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r252 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed037_094.denies_at_legacy_labels) order

def r253 : Route := ⟨[1792, 1984, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 31, 63, 63, 63],[9, 10, 7, 8, 6, 5, 1, 2, 3, 4],[6, 6, 7, 8, 9, 5, 4, 2, 3, 0, 1]⟩

theorem r253_denies (order : StrictOrder 11 r253.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r253 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed037_094.denies_at_legacy_labels) order

def r254 : Route := ⟨[1280, 1984, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 31, 63, 63, 63],[9, 10, 7, 8, 6, 5, 1, 2, 3, 4],[6, 6, 7, 8, 9, 5, 4, 2, 3, 0, 1]⟩

theorem r254_denies (order : StrictOrder 11 r254.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r254 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed037_094.denies_at_legacy_labels) order

def r255 : Route := ⟨[1536, 1984, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 31, 63, 63, 63],[9, 10, 7, 8, 6, 5, 1, 2, 3, 4],[6, 6, 7, 8, 9, 5, 4, 2, 3, 0, 1]⟩

theorem r255_denies (order : StrictOrder 11 r255.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r255 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed037_094.denies_at_legacy_labels) order

def r290 : Route := ⟨[1824, 1984, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 31, 63, 63, 63],[9, 10, 7, 8, 6, 5, 1, 2, 3, 4],[7, 6, 7, 8, 9, 5, 4, 2, 3, 0, 1]⟩

theorem r290_denies (order : StrictOrder 11 r290.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r290 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed037_094.denies_at_legacy_labels) order

def r291 : Route := ⟨[1856, 1984, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 31, 63, 63, 63],[9, 10, 7, 8, 6, 5, 1, 2, 3, 4],[6, 6, 7, 8, 9, 5, 4, 2, 3, 0, 1]⟩

theorem r291_denies (order : StrictOrder 11 r291.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r291 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed037_094.denies_at_legacy_labels) order

def r295 : Route := ⟨[1984, 1632, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 31, 63, 63, 63],[9, 10, 7, 8, 6, 5, 0, 2, 3, 4],[6, 7, 7, 8, 9, 5, 4, 2, 3, 0, 1]⟩

theorem r295_denies (order : StrictOrder 11 r295.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r295 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed037_094.denies_at_legacy_labels) order

#print axioms r252_denies
#print axioms r253_denies
#print axioms r254_denies
#print axioms r255_denies
#print axioms r290_denies
#print axioms r291_denies
#print axioms r295_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor15
