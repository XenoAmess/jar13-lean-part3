module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At120To128

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r120 : Route := ⟨[896, 1408, 1408, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[1, 2, 3, 4, 5, 7, 8, 10],[0, 0, 1, 2, 3, 4, 7, 5, 6, 7, 7]⟩

theorem r120_denies (order : StrictOrder 11 r120.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r120.denies (by decide +kernel) order

def r121 : Route := ⟨[1920, 1920, 1408, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r121_denies (order : StrictOrder 11 r121.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r121.denies (by decide +kernel) order

def r122 : Route := ⟨[1920, 1920, 384, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 192, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 9],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r122_denies (order : StrictOrder 11 r122.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r122.denies (by decide +kernel) order

def r123 : Route := ⟨[1920, 896, 1408, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 3, 4, 5, 7, 8, 9],[0, 1, 0, 2, 3, 4, 7, 5, 6, 7, 7]⟩

theorem r123_denies (order : StrictOrder 11 r123.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r123.denies (by decide +kernel) order

def r124 : Route := ⟨[1792, 1920, 1920, 1984, 1984, 1984, 1792, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r124_denies (order : StrictOrder 11 r124.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r124.denies (by decide +kernel) order

def r125 : Route := ⟨[1792, 1920, 1920, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 9],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r125_denies (order : StrictOrder 11 r125.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r125.denies (by decide +kernel) order

def r126 : Route := ⟨[1792, 1408, 1408, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r126_denies (order : StrictOrder 11 r126.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r126.denies (by decide +kernel) order

def r127 : Route := ⟨[768, 1408, 1408, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[1, 2, 3, 4, 5, 7, 8, 10],[0, 0, 1, 2, 3, 4, 7, 5, 6, 7, 7]⟩

theorem r127_denies (order : StrictOrder 11 r127.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r127.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (1746, r120.source),
  (1747, r121.source),
  (1748, r122.source),
  (1749, r123.source),
  (1750, r124.source),
  (1773, r125.source),
  (1774, r126.source),
  (1778, r127.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r120_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r121_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r122_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r123_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r124_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r125_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r126_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r127_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At120To128
