module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At224To232

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r224 : Route := ⟨[1920, 1952, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r224_denies (order : StrictOrder 11 r224.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r224.denies (by decide +kernel) order

def r225 : Route := ⟨[1408, 1952, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 10],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r225_denies (order : StrictOrder 11 r225.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r225.denies (by decide +kernel) order

def r226 : Route := ⟨[1920, 1984, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 9],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r226_denies (order : StrictOrder 11 r226.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r226.denies (by decide +kernel) order

def r227 : Route := ⟨[1792, 1984, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 9],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r227_denies (order : StrictOrder 11 r227.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r227.denies (by decide +kernel) order

def r228 : Route := ⟨[1920, 1856, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[448, 384, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 9],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r228_denies (order : StrictOrder 11 r228.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r228.denies (by decide +kernel) order

def r229 : Route := ⟨[1920, 1984, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r229_denies (order : StrictOrder 11 r229.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r229.denies (by decide +kernel) order

def r230 : Route := ⟨[1408, 1984, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 10],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r230_denies (order : StrictOrder 11 r230.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r230.denies (by decide +kernel) order

def r231 : Route := ⟨[1920, 1984, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r231_denies (order : StrictOrder 11 r231.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r231.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (12694, r224.source),
  (12695, r225.source),
  (13491, r226.source),
  (13493, r227.source),
  (13495, r228.source),
  (13630, r229.source),
  (13631, r230.source),
  (14133, r231.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r224_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r225_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r226_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r227_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r228_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r229_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r230_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r231_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At224To232
