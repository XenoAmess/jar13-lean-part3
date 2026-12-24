module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At112To120

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r112 : Route := ⟨[1536, 1920, 1920, 1920, 1856, 1856, 1536, 0, 0, 0, 0],[384, 480, 480, 480, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r112_denies (order : StrictOrder 11 r112.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r112.denies (by decide +kernel) order

def r113 : Route := ⟨[1792, 1664, 1920, 1920, 1856, 1856, 1536, 0, 0, 0, 0],[448, 416, 480, 480, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r113_denies (order : StrictOrder 11 r113.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r113.denies (by decide +kernel) order

def r114 : Route := ⟨[1792, 1792, 1920, 1920, 1856, 1856, 1536, 0, 0, 0, 0],[448, 448, 480, 480, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r114_denies (order : StrictOrder 11 r114.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r114.denies (by decide +kernel) order

def r115 : Route := ⟨[1920, 1920, 1920, 1984, 1984, 1984, 1792, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r115_denies (order : StrictOrder 11 r115.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r115.denies (by decide +kernel) order

def r116 : Route := ⟨[1664, 1920, 1920, 1984, 1984, 1984, 1792, 0, 0, 0, 0],[208, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r116_denies (order : StrictOrder 11 r116.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r116.denies (by decide +kernel) order

def r117 : Route := ⟨[1920, 1920, 1920, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 9],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r117_denies (order : StrictOrder 11 r117.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r117.denies (by decide +kernel) order

def r118 : Route := ⟨[1920, 1408, 1408, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r118_denies (order : StrictOrder 11 r118.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r118.denies (by decide +kernel) order

def r119 : Route := ⟨[1920, 1408, 384, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 192, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r119_denies (order : StrictOrder 11 r119.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r119.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (1429, r112.source),
  (1442, r113.source),
  (1574, r114.source),
  (1724, r115.source),
  (1725, r116.source),
  (1741, r117.source),
  (1742, r118.source),
  (1745, r119.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r112_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r113_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r114_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r115_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r116_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r117_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r118_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r119_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At112To120
