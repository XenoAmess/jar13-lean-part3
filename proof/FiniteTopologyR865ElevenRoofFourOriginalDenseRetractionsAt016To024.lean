module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At016To024

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r016 : Route := ⟨[1920, 896, 1408, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[480, 224, 352, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r016_denies (order : StrictOrder 11 r016.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r016.denies (by decide +kernel) order

def r017 : Route := ⟨[1920, 1920, 1920, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r017_denies (order : StrictOrder 11 r017.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r017.denies (by decide +kernel) order

def r018 : Route := ⟨[1920, 1920, 1920, 384, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 192, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 9],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r018_denies (order : StrictOrder 11 r018.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r018.denies (by decide +kernel) order

def r019 : Route := ⟨[1920, 1920, 896, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[480, 480, 224, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r019_denies (order : StrictOrder 11 r019.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r019.denies (by decide +kernel) order

def r020 : Route := ⟨[1792, 1920, 1920, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[448, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r020_denies (order : StrictOrder 11 r020.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r020.denies (by decide +kernel) order

def r021 : Route := ⟨[1536, 1920, 1920, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[384, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r021_denies (order : StrictOrder 11 r021.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r021.denies (by decide +kernel) order

def r022 : Route := ⟨[1792, 1664, 1920, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[448, 416, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r022_denies (order : StrictOrder 11 r022.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r022.denies (by decide +kernel) order

def r023 : Route := ⟨[1280, 1664, 1920, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[320, 416, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r023_denies (order : StrictOrder 11 r023.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r023.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (55, r016.source),
  (56, r017.source),
  (57, r018.source),
  (58, r019.source),
  (59, r020.source),
  (60, r021.source),
  (61, r022.source),
  (62, r023.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r016_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r017_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r018_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r019_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r020_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r021_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r022_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r023_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At016To024
