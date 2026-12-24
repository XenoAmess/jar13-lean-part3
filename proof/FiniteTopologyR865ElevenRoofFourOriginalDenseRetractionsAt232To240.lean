module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At232To240

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r232 : Route := ⟨[1408, 1984, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 10],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r232_denies (order : StrictOrder 11 r232.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r232.denies (by decide +kernel) order

def r233 : Route := ⟨[1920, 2016, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r233_denies (order : StrictOrder 11 r233.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r233.denies (by decide +kernel) order

def r234 : Route := ⟨[1408, 2016, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 10],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r234_denies (order : StrictOrder 11 r234.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r234.denies (by decide +kernel) order

def r235 : Route := ⟨[1952, 1952, 1984, 1984, 1984, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r235_denies (order : StrictOrder 11 r235.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r235.denies (by decide +kernel) order

def r236 : Route := ⟨[1952, 1952, 1984, 1984, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r236_denies (order : StrictOrder 11 r236.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r236.denies (by decide +kernel) order

def r237 : Route := ⟨[1952, 1984, 1984, 1984, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r237_denies (order : StrictOrder 11 r237.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r237.denies (by decide +kernel) order

def r238 : Route := ⟨[1952, 1984, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r238_denies (order : StrictOrder 11 r238.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r238.denies (by decide +kernel) order

def r239 : Route := ⟨[1952, 1984, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r239_denies (order : StrictOrder 11 r239.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r239.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (14134, r232.source),
  (16282, r233.source),
  (16283, r234.source),
  (17841, r235.source),
  (17927, r236.source),
  (18018, r237.source),
  (18128, r238.source),
  (18251, r239.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r232_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r233_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r234_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r235_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r236_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r237_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r238_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r239_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At232To240
