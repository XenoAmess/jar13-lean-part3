module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At240To244

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r240 : Route := ⟨[1984, 1984, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8],[0, 1, 2, 3, 4, 5, 5, 6, 7, 5, 5]⟩

theorem r240_denies (order : StrictOrder 11 r240.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r240.denies (by decide +kernel) order

def r241 : Route := ⟨[1984, 1984, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8],[0, 1, 2, 3, 4, 5, 5, 6, 7, 5, 5]⟩

theorem r241_denies (order : StrictOrder 11 r241.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r241.denies (by decide +kernel) order

def r242 : Route := ⟨[1984, 2016, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8],[0, 1, 2, 3, 4, 5, 5, 6, 7, 5, 5]⟩

theorem r242_denies (order : StrictOrder 11 r242.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r242.denies (by decide +kernel) order

def r243 : Route := ⟨[2016, 2016, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8],[0, 1, 2, 3, 4, 5, 5, 6, 7, 5, 5]⟩

theorem r243_denies (order : StrictOrder 11 r243.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r243.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (18607, r240.source),
  (18677, r241.source),
  (18812, r242.source),
  (18941, r243.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r240_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r241_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r242_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r243_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At240To244
