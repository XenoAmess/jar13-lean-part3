module

public import FiniteTopologyR865OriginalElevenRoofFourRetractTransport
public import FiniteTopologyR865ElevenRoofFourMixedDonor00Terminal

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part03

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def r161 : Route := ⟨[1920, 1920, 1984, 2016, 2016, 1856, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 2, 4],[5, 6, 7, 8, 8, 8, 4, 2, 3, 0, 1]⟩

theorem r161_denies (order : StrictOrder 11 r161.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r161 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r192 : Route := ⟨[1920, 1920, 1888, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 3, 4],[5, 6, 7, 7, 8, 4, 4, 2, 3, 0, 1]⟩

theorem r192_denies (order : StrictOrder 11 r192.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r192 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r197 : Route := ⟨[1920, 1920, 1632, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 3, 4],[5, 6, 7, 7, 8, 4, 4, 2, 3, 0, 1]⟩

theorem r197_denies (order : StrictOrder 11 r197.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r197 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r230 : Route := ⟨[1920, 1920, 2032, 2032, 1536, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 1, 2, 3],[5, 6, 7, 8, 4, 4, 4, 2, 3, 0, 1]⟩

theorem r230_denies (order : StrictOrder 11 r230.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r230 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r237 : Route := ⟨[1920, 1952, 1952, 1984, 1984, 1152, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[7, 10, 8, 9, 5, 0, 4, 1, 2],[5, 7, 8, 6, 6, 4, 6, 0, 2, 3, 1]⟩

theorem r237_denies (order : StrictOrder 11 r237.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r237 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r238 : Route := ⟨[1920, 1952, 1952, 1984, 1984, 384, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 2, 3, 4],[5, 6, 6, 7, 8, 6, 4, 2, 3, 0, 1]⟩

theorem r238_denies (order : StrictOrder 11 r238.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r238 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r239 : Route := ⟨[1920, 1440, 1952, 1984, 1984, 384, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 2, 3, 4],[5, 6, 6, 7, 8, 6, 4, 2, 3, 0, 1]⟩

theorem r239_denies (order : StrictOrder 11 r239.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r239 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r240 : Route := ⟨[1920, 1952, 1952, 1984, 1984, 1536, 1792, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 5, 0, 4, 1, 2],[5, 7, 8, 6, 6, 4, 6, 2, 3, 0, 1]⟩

theorem r240_denies (order : StrictOrder 11 r240.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r240 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r241 : Route := ⟨[1920, 1952, 1952, 1984, 1984, 1280, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 2, 3, 4],[5, 6, 6, 7, 8, 6, 4, 2, 3, 0, 1]⟩

theorem r241_denies (order : StrictOrder 11 r241.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r241 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r242 : Route := ⟨[1920, 1440, 1952, 1984, 1984, 1280, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 2, 3, 4],[5, 6, 6, 7, 8, 6, 4, 2, 3, 0, 1]⟩

theorem r242_denies (order : StrictOrder 11 r242.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r242 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r243 : Route := ⟨[1920, 1824, 1952, 1984, 1984, 1280, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 2, 3, 4],[5, 6, 6, 7, 8, 6, 4, 2, 3, 0, 1]⟩

theorem r243_denies (order : StrictOrder 11 r243.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r243 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

def r244 : Route := ⟨[1920, 1824, 1952, 1984, 1984, 1536, 1536, 0, 0, 0, 0],[0, 0, 0, 0, 3, 15, 15, 31, 31],[9, 10, 7, 8, 6, 0, 2, 3, 4],[5, 6, 6, 7, 8, 6, 4, 2, 3, 0, 1]⟩

theorem r244_denies (order : StrictOrder 11 r244.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) := by
  exact denies_of_checked_smaller_retract r244 (by decide +kernel) FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor00.denies_at_original_order order

#print axioms r161_denies
#print axioms r192_denies
#print axioms r197_denies
#print axioms r230_denies
#print axioms r237_denies
#print axioms r238_denies
#print axioms r239_denies
#print axioms r240_denies
#print axioms r241_denies
#print axioms r242_denies
#print axioms r243_denies
#print axioms r244_denies

end FiniteTopology.R865OriginalElevenRoofFour.CheckedRetractions.Donor00.Part03
