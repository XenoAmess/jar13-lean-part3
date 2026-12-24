module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed021_041Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor23

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r302 : Route := ⟨[1888, 1888, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 3, 3, 31, 31, 31, 31, 31],[9, 10, 8, 5, 6, 0, 1, 2, 3, 4],[5, 6, 7, 8, 9, 3, 4, 3, 2, 0, 1]⟩

theorem r302_denies (order : StrictOrder 11 r302.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r302 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed021_041.denies_at_legacy_labels) order

#print axioms r302_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor23
