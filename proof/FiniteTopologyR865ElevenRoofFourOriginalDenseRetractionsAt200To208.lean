module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At200To208

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r200 : Route := ⟨[1920, 1920, 1920, 1632, 1888, 1536, 1536, 0, 0, 0, 0],[240, 240, 240, 224, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r200_denies (order : StrictOrder 11 r200.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r200.denies (by decide +kernel) order

def r201 : Route := ⟨[1920, 1920, 1952, 1984, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r201_denies (order : StrictOrder 11 r201.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r201.denies (by decide +kernel) order

def r202 : Route := ⟨[1408, 1408, 1952, 1984, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 10],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r202_denies (order : StrictOrder 11 r202.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r202.denies (by decide +kernel) order

def r203 : Route := ⟨[1920, 1408, 1952, 1984, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 10],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r203_denies (order : StrictOrder 11 r203.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r203.denies (by decide +kernel) order

def r204 : Route := ⟨[1920, 1920, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 9],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r204_denies (order : StrictOrder 11 r204.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r204.denies (by decide +kernel) order

def r205 : Route := ⟨[1408, 1920, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r205_denies (order : StrictOrder 11 r205.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r205.denies (by decide +kernel) order

def r206 : Route := ⟨[384, 1920, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[192, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 9],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r206_denies (order : StrictOrder 11 r206.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r206.denies (by decide +kernel) order

def r207 : Route := ⟨[896, 1408, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 2, 3, 4, 5, 7, 8, 9],[0, 0, 1, 2, 3, 4, 7, 5, 6, 7, 7]⟩

theorem r207_denies (order : StrictOrder 11 r207.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r207.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (4255, r200.source),
  (4918, r201.source),
  (4919, r202.source),
  (4922, r203.source),
  (6083, r204.source),
  (6084, r205.source),
  (6085, r206.source),
  (6086, r207.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r200_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r201_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r202_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r203_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r204_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r205_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r206_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r207_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At200To208
