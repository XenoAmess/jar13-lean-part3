module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865TenSplitMixed025_123Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor05

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r034 : Route := ⟨[1920, 1920, 1920, 384, 1728, 1856, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 23, 27, 15, 15, 15],[9, 10, 7, 8, 6, 4, 5, 0, 1, 2],[7, 8, 9, 7, 5, 6, 4, 2, 3, 0, 1]⟩

theorem r034_denies (order : StrictOrder 11 r034.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r034 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed025_123.denies_at_legacy_labels) order

def r035 : Route := ⟨[1152, 1920, 1920, 1920, 1728, 1856, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 23, 27, 15, 15, 15],[9, 10, 7, 8, 6, 4, 5, 1, 2, 3],[7, 7, 8, 9, 5, 6, 4, 2, 3, 0, 1]⟩

theorem r035_denies (order : StrictOrder 11 r035.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r035 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed025_123.denies_at_legacy_labels) order

def r036 : Route := ⟨[1536, 1920, 1920, 1920, 1728, 1856, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 23, 27, 15, 15, 15],[9, 10, 7, 8, 6, 4, 5, 1, 2, 3],[7, 7, 8, 9, 5, 6, 4, 2, 3, 0, 1]⟩

theorem r036_denies (order : StrictOrder 11 r036.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r036 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed025_123.denies_at_legacy_labels) order

def r057 : Route := ⟨[1920, 1920, 1920, 1728, 1728, 1856, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 23, 27, 15, 15, 15],[9, 10, 7, 8, 6, 4, 5, 0, 1, 2],[7, 8, 9, 5, 5, 6, 4, 2, 3, 0, 1]⟩

theorem r057_denies (order : StrictOrder 11 r057.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r057 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed025_123.denies_at_legacy_labels) order

def r111 : Route := ⟨[1920, 1920, 1920, 1760, 1888, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 23, 27, 15, 15, 15],[9, 10, 7, 8, 6, 3, 4, 0, 1, 2],[7, 8, 9, 5, 6, 4, 4, 2, 3, 0, 1]⟩

theorem r111_denies (order : StrictOrder 11 r111.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r111 (by decide +kernel)
    (fun _ => FiniteTopology.R865TenTargetReplay.SplitMixed025_123.denies_at_legacy_labels) order

#print axioms r034_denies
#print axioms r035_denies
#print axioms r036_denies
#print axioms r057_denies
#print axioms r111_denies

end FiniteTopology.R865OriginalElevenRoofFour.ReusedTenDonor05
