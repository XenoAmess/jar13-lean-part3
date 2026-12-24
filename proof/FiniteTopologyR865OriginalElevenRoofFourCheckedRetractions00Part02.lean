module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865ElevenRoofFourMixedDonor00Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r132 : Route := ⟨[1920, 1920, 1728, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 4, 5],[5, 6, 7, 7, 7, 8, 4, 2, 3, 0, 1]⟩

theorem r132_denies (order : StrictOrder 11 r132.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r132 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r133 : Route := ⟨[1920, 1920, 1856, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 4, 5],[5, 6, 7, 7, 7, 8, 4, 2, 3, 0, 1]⟩

theorem r133_denies (order : StrictOrder 11 r133.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r133 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r135 : Route := ⟨[1920, 1920, 1984, 2016, 2016, 1920, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 2, 4],[5, 6, 7, 8, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r135_denies (order : StrictOrder 11 r135.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r135 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r136 : Route := ⟨[1920, 1920, 1984, 2016, 2016, 1408, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 2, 4],[5, 6, 7, 8, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r136_denies (order : StrictOrder 11 r136.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r136 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r137 : Route := ⟨[1920, 1920, 1984, 2016, 2016, 384, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 2, 4],[5, 6, 7, 8, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r137_denies (order : StrictOrder 11 r137.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r137 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r141 : Route := ⟨[1920, 1920, 1984, 2016, 2016, 1792, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 2, 4],[5, 6, 7, 8, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r141_denies (order : StrictOrder 11 r141.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r141 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r142 : Route := ⟨[1920, 1920, 1984, 2016, 2016, 1280, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 2, 4],[5, 6, 7, 8, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r142_denies (order : StrictOrder 11 r142.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r142 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r150 : Route := ⟨[1920, 1920, 1856, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 3, 4],[5, 6, 7, 7, 8, 4, 4, 2, 3, 0, 1]⟩

theorem r150_denies (order : StrictOrder 11 r150.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r150 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r155 : Route := ⟨[1920, 1920, 1984, 1888, 2016, 1792, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 2, 4],[5, 6, 7, 8, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r155_denies (order : StrictOrder 11 r155.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r155 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r156 : Route := ⟨[1920, 1920, 1984, 1888, 2016, 1280, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 2, 4],[5, 6, 7, 8, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r156_denies (order : StrictOrder 11 r156.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r156 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r157 : Route := ⟨[1920, 1920, 1984, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 2, 4],[5, 6, 7, 8, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r157_denies (order : StrictOrder 11 r157.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r157 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r159 : Route := ⟨[1920, 1920, 1984, 1632, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 2, 4],[5, 6, 7, 8, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r159_denies (order : StrictOrder 11 r159.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r159 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

#print axioms r132_denies
#print axioms r133_denies
#print axioms r135_denies
#print axioms r136_denies
#print axioms r137_denies
#print axioms r141_denies
#print axioms r142_denies
#print axioms r150_denies
#print axioms r155_denies
#print axioms r156_denies
#print axioms r157_denies
#print axioms r159_denies

end FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part02
