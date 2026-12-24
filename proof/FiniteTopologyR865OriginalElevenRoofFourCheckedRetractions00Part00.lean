module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865ElevenRoofFourMixedDonor00Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r000 : Route := ⟨[1920, 1920, 384, 384, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 4, 5],[5, 6, 5, 5, 7, 8, 4, 2, 3, 0, 1]⟩

theorem r000_denies (order : StrictOrder 11 r000.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r000 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r003 : Route := ⟨[1280, 1920, 1920, 384, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 1, 2, 4, 5],[5, 5, 6, 5, 7, 8, 4, 2, 3, 0, 1]⟩

theorem r003_denies (order : StrictOrder 11 r003.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r003 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r009 : Route := ⟨[1536, 1920, 1920, 384, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 1, 2, 4, 5],[5, 5, 6, 5, 7, 8, 4, 2, 3, 0, 1]⟩

theorem r009_denies (order : StrictOrder 11 r009.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r009 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r014 : Route := ⟨[1152, 1280, 1920, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 2, 3, 4, 5],[5, 5, 5, 6, 7, 8, 4, 2, 3, 0, 1]⟩

theorem r014_denies (order : StrictOrder 11 r014.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r014 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r015 : Route := ⟨[640, 1280, 1920, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 2, 3, 4, 5],[5, 5, 5, 6, 7, 8, 4, 2, 3, 0, 1]⟩

theorem r015_denies (order : StrictOrder 11 r015.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r015 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r020 : Route := ⟨[1280, 1280, 1920, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 2, 3, 4, 5],[5, 5, 5, 6, 7, 8, 4, 2, 3, 0, 1]⟩

theorem r020_denies (order : StrictOrder 11 r020.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r020 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r021 : Route := ⟨[768, 1280, 1920, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 2, 3, 4, 5],[5, 5, 5, 6, 7, 8, 4, 2, 3, 0, 1]⟩

theorem r021_denies (order : StrictOrder 11 r021.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r021 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r023 : Route := ⟨[1536, 1280, 1920, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 2, 3, 4, 5],[5, 5, 5, 6, 7, 8, 4, 2, 3, 0, 1]⟩

theorem r023_denies (order : StrictOrder 11 r023.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r023 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r024 : Route := ⟨[1536, 1536, 1920, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 2, 3, 4, 5],[5, 5, 5, 6, 7, 8, 4, 2, 3, 0, 1]⟩

theorem r024_denies (order : StrictOrder 11 r024.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r024 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r047 : Route := ⟨[1920, 1920, 384, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 4, 5],[5, 6, 5, 7, 7, 8, 4, 2, 3, 0, 1]⟩

theorem r047_denies (order : StrictOrder 11 r047.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r047 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r050 : Route := ⟨[1152, 1920, 1920, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 1, 2, 4, 5],[5, 5, 6, 7, 7, 8, 4, 2, 3, 0, 1]⟩

theorem r050_denies (order : StrictOrder 11 r050.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r050 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r053 : Route := ⟨[1280, 1920, 1920, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 1, 2, 4, 5],[5, 5, 6, 7, 7, 8, 4, 2, 3, 0, 1]⟩

theorem r053_denies (order : StrictOrder 11 r053.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r053 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

#print axioms r000_denies
#print axioms r003_denies
#print axioms r009_denies
#print axioms r014_denies
#print axioms r015_denies
#print axioms r020_denies
#print axioms r021_denies
#print axioms r023_denies
#print axioms r024_denies
#print axioms r047_denies
#print axioms r050_denies
#print axioms r053_denies

end FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part00
