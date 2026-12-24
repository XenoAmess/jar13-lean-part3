module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At008To016

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r008 : Route := ⟨[1408, 1408, 1664, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[352, 352, 416, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r008_denies (order : StrictOrder 11 r008.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r008.denies (by decide +kernel) order

def r009 : Route := ⟨[1664, 1664, 1664, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[416, 416, 416, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r009_denies (order : StrictOrder 11 r009.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r009.denies (by decide +kernel) order

def r010 : Route := ⟨[1920, 1920, 1920, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 9],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r010_denies (order : StrictOrder 11 r010.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r010.denies (by decide +kernel) order

def r011 : Route := ⟨[1920, 1408, 1408, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r011_denies (order : StrictOrder 11 r011.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r011.denies (by decide +kernel) order

def r012 : Route := ⟨[1920, 1408, 1408, 384, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 192, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r012_denies (order : StrictOrder 11 r012.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r012.denies (by decide +kernel) order

def r013 : Route := ⟨[896, 1408, 1408, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[1, 2, 3, 4, 5, 7, 8, 10],[0, 0, 1, 2, 3, 4, 7, 5, 6, 7, 7]⟩

theorem r013_denies (order : StrictOrder 11 r013.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r013.denies (by decide +kernel) order

def r014 : Route := ⟨[1920, 1920, 1408, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r014_denies (order : StrictOrder 11 r014.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r014.denies (by decide +kernel) order

def r015 : Route := ⟨[1920, 1920, 1408, 384, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 192, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r015_denies (order : StrictOrder 11 r015.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r015.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (10, r008.source),
  (17, r009.source),
  (42, r010.source),
  (43, r011.source),
  (48, r012.source),
  (49, r013.source),
  (50, r014.source),
  (53, r015.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r008_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r009_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r010_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r011_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r012_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r013_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r014_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r015_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At008To016
