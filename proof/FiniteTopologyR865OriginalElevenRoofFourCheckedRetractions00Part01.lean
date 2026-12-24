module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865ElevenRoofFourMixedDonor00Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r054 : Route := ⟨[1536, 1920, 1920, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 1, 2, 4, 5],[5, 5, 6, 7, 7, 8, 4, 2, 3, 0, 1]⟩

theorem r054_denies (order : StrictOrder 11 r054.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r054 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r077 : Route := ⟨[1920, 1920, 384, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 3, 4],[5, 6, 5, 7, 8, 4, 4, 2, 3, 0, 1]⟩

theorem r077_denies (order : StrictOrder 11 r077.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r077 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r090 : Route := ⟨[1280, 1920, 1920, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 1, 2, 3, 4],[5, 5, 6, 7, 8, 4, 4, 2, 3, 0, 1]⟩

theorem r090_denies (order : StrictOrder 11 r090.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r090 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r091 : Route := ⟨[1536, 1920, 1920, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 1, 2, 3, 4],[5, 5, 6, 7, 8, 4, 4, 2, 3, 0, 1]⟩

theorem r091_denies (order : StrictOrder 11 r091.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r091 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r114 : Route := ⟨[1920, 1920, 1952, 1984, 2016, 1152, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[7, 10, 8, 9, 5, 0, 1, 2, 4],[5, 6, 7, 8, 8, 4, 8, 0, 2, 3, 1]⟩

theorem r114_denies (order : StrictOrder 11 r114.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r114 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r115 : Route := ⟨[1920, 1920, 1952, 1984, 2016, 384, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 3, 4],[5, 6, 8, 7, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r115_denies (order : StrictOrder 11 r115.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r115 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r116 : Route := ⟨[1920, 1920, 1440, 1984, 2016, 384, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 3, 4],[5, 6, 8, 7, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r116_denies (order : StrictOrder 11 r116.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r116 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r117 : Route := ⟨[1920, 1920, 1952, 1984, 2016, 1536, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 5, 0, 1, 2, 4],[5, 6, 7, 8, 8, 4, 8, 2, 3, 0, 1]⟩

theorem r117_denies (order : StrictOrder 11 r117.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r117 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r118 : Route := ⟨[1920, 1920, 1952, 1984, 2016, 1280, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 3, 4],[5, 6, 8, 7, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r118_denies (order : StrictOrder 11 r118.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r118 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r119 : Route := ⟨[1920, 1920, 1440, 1984, 2016, 1280, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 3, 4],[5, 6, 8, 7, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r119_denies (order : StrictOrder 11 r119.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r119 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r120 : Route := ⟨[1920, 1920, 1824, 1984, 2016, 1280, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 3, 4],[5, 6, 8, 7, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r120_denies (order : StrictOrder 11 r120.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r120 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r121 : Route := ⟨[1920, 1920, 1824, 1984, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 3, 4],[5, 6, 8, 7, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r121_denies (order : StrictOrder 11 r121.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r121 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

#print axioms r054_denies
#print axioms r077_denies
#print axioms r090_denies
#print axioms r091_denies
#print axioms r114_denies
#print axioms r115_denies
#print axioms r116_denies
#print axioms r117_denies
#print axioms r118_denies
#print axioms r119_denies
#print axioms r120_denies
#print axioms r121_denies

end FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part01
