module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At048To056

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r048 : Route := ⟨[1792, 1280, 1920, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[448, 320, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r048_denies (order : StrictOrder 11 r048.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r048.denies (by decide +kernel) order

def r049 : Route := ⟨[1536, 1792, 1920, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r049_denies (order : StrictOrder 11 r049.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r049.denies (by decide +kernel) order

def r050 : Route := ⟨[1664, 1664, 1792, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[416, 416, 448, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r050_denies (order : StrictOrder 11 r050.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r050.denies (by decide +kernel) order

def r051 : Route := ⟨[1792, 1792, 1792, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[448, 448, 448, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r051_denies (order : StrictOrder 11 r051.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r051.denies (by decide +kernel) order

def r052 : Route := ⟨[1792, 1792, 1792, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r052_denies (order : StrictOrder 11 r052.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r052.denies (by decide +kernel) order

def r053 : Route := ⟨[1920, 1920, 1920, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 448, 384, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 9],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r053_denies (order : StrictOrder 11 r053.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r053.denies (by decide +kernel) order

def r054 : Route := ⟨[1920, 1408, 1408, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 448, 384, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r054_denies (order : StrictOrder 11 r054.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r054.denies (by decide +kernel) order

def r055 : Route := ⟨[1920, 1920, 1408, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 448, 384, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r055_denies (order : StrictOrder 11 r055.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r055.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (287, r048.source),
  (289, r049.source),
  (313, r050.source),
  (363, r051.source),
  (394, r052.source),
  (510, r053.source),
  (511, r054.source),
  (518, r055.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r048_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r049_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r050_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r051_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r052_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r053_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r054_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r055_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At048To056
