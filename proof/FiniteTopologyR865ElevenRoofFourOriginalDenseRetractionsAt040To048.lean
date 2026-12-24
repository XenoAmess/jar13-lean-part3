module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At040To048

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r040 : Route := ⟨[1664, 1792, 1920, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[416, 448, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r040_denies (order : StrictOrder 11 r040.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r040.denies (by decide +kernel) order

def r041 : Route := ⟨[1664, 1792, 1920, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[416, 448, 480, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r041_denies (order : StrictOrder 11 r041.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r041.denies (by decide +kernel) order

def r042 : Route := ⟨[1664, 1280, 1920, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[416, 320, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r042_denies (order : StrictOrder 11 r042.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r042.denies (by decide +kernel) order

def r043 : Route := ⟨[1792, 1792, 1920, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[448, 448, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r043_denies (order : StrictOrder 11 r043.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r043.denies (by decide +kernel) order

def r044 : Route := ⟨[1536, 1792, 1920, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[384, 448, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r044_denies (order : StrictOrder 11 r044.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r044.denies (by decide +kernel) order

def r045 : Route := ⟨[1792, 1792, 1664, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[448, 448, 416, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r045_denies (order : StrictOrder 11 r045.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r045.denies (by decide +kernel) order

def r046 : Route := ⟨[1792, 1792, 1920, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r046_denies (order : StrictOrder 11 r046.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r046.denies (by decide +kernel) order

def r047 : Route := ⟨[1792, 1792, 1920, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 480, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r047_denies (order : StrictOrder 11 r047.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r047.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (168, r040.source),
  (191, r041.source),
  (197, r042.source),
  (199, r043.source),
  (200, r044.source),
  (203, r045.source),
  (258, r046.source),
  (281, r047.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r040_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r041_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r042_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r043_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r044_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r045_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r046_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r047_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At040To048
