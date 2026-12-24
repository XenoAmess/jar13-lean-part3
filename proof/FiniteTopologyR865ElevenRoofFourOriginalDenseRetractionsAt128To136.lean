module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At128To136

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r128 : Route := ⟨[1280, 1920, 1408, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r128_denies (order : StrictOrder 11 r128.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r128.denies (by decide +kernel) order

def r129 : Route := ⟨[1792, 1920, 1408, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r129_denies (order : StrictOrder 11 r129.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r129.denies (by decide +kernel) order

def r130 : Route := ⟨[768, 1920, 1408, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[1, 2, 3, 4, 5, 7, 8, 10],[0, 0, 1, 2, 3, 4, 7, 5, 6, 7, 7]⟩

theorem r130_denies (order : StrictOrder 11 r130.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r130.denies (by decide +kernel) order

def r131 : Route := ⟨[1280, 1920, 1920, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r131_denies (order : StrictOrder 11 r131.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r131.denies (by decide +kernel) order

def r132 : Route := ⟨[1920, 1920, 1920, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 384, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 9],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r132_denies (order : StrictOrder 11 r132.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r132.denies (by decide +kernel) order

def r133 : Route := ⟨[1920, 1408, 1408, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 384, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r133_denies (order : StrictOrder 11 r133.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r133.denies (by decide +kernel) order

def r134 : Route := ⟨[1920, 1920, 1408, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 384, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r134_denies (order : StrictOrder 11 r134.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r134.denies (by decide +kernel) order

def r135 : Route := ⟨[1664, 1920, 1920, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[208, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r135_denies (order : StrictOrder 11 r135.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r135.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (1779, r128.source),
  (1782, r129.source),
  (1785, r130.source),
  (1786, r131.source),
  (1875, r132.source),
  (1876, r133.source),
  (1881, r134.source),
  (1884, r135.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r128_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r129_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r130_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r131_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r132_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r133_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r134_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r135_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At128To136
