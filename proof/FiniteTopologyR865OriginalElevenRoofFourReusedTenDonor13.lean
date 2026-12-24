module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed037_092Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor13

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r267 : Route := ⟨[384, 2016, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 63, 63, 63, 63],[9, 10, 7, 8, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r267_denies (order : StrictOrder 11 r267.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r267 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed037_092.denies_at_legacy_labels) order

def r268 : Route := ⟨[1792, 2016, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 63, 63, 63, 63],[9, 10, 7, 8, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r268_denies (order : StrictOrder 11 r268.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r268 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed037_092.denies_at_legacy_labels) order

def r269 : Route := ⟨[1280, 2016, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 63, 63, 63, 63],[9, 10, 7, 8, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r269_denies (order : StrictOrder 11 r269.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r269 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed037_092.denies_at_legacy_labels) order

def r270 : Route := ⟨[1536, 2016, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 63, 63, 63, 63],[9, 10, 7, 8, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r270_denies (order : StrictOrder 11 r270.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r270 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed037_092.denies_at_legacy_labels) order

def r292 : Route := ⟨[1856, 2016, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 63, 63, 63, 63],[9, 10, 7, 8, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r292_denies (order : StrictOrder 11 r292.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r292 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed037_092.denies_at_legacy_labels) order

def r297 : Route := ⟨[1888, 2016, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 63, 63, 63, 63],[9, 10, 7, 8, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r297_denies (order : StrictOrder 11 r297.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r297 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed037_092.denies_at_legacy_labels) order

def r298 : Route := ⟨[1632, 2016, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 3, 63, 63, 63, 63],[9, 10, 7, 8, 5, 6, 1, 2, 3, 4],[6, 6, 7, 8, 9, 4, 5, 2, 3, 0, 1]⟩

theorem r298_denies (order : StrictOrder 11 r298.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r298 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed037_092.denies_at_legacy_labels) order

#print axioms r267_denies
#print axioms r268_denies
#print axioms r269_denies
#print axioms r270_denies
#print axioms r292_denies
#print axioms r297_denies
#print axioms r298_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor13
