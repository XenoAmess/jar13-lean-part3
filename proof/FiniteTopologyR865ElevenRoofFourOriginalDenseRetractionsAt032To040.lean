module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At032To040

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r032 : Route := ⟨[1792, 1920, 1408, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r032_denies (order : StrictOrder 11 r032.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r032.denies (by decide +kernel) order

def r033 : Route := ⟨[768, 1920, 1408, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[1, 2, 3, 4, 5, 7, 8, 10],[0, 0, 1, 2, 3, 4, 7, 5, 6, 7, 7]⟩

theorem r033_denies (order : StrictOrder 11 r033.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r033.denies (by decide +kernel) order

def r034 : Route := ⟨[1280, 1920, 1920, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r034_denies (order : StrictOrder 11 r034.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r034.denies (by decide +kernel) order

def r035 : Route := ⟨[1792, 1920, 1920, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r035_denies (order : StrictOrder 11 r035.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r035.denies (by decide +kernel) order

def r036 : Route := ⟨[1792, 1920, 1920, 384, 1984, 1984, 1536, 0, 0, 0, 0],[448, 480, 480, 96, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r036_denies (order : StrictOrder 11 r036.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r036.denies (by decide +kernel) order

def r037 : Route := ⟨[1792, 1920, 896, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[448, 480, 224, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r037_denies (order : StrictOrder 11 r037.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r037.denies (by decide +kernel) order

def r038 : Route := ⟨[768, 1920, 1920, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[192, 480, 480, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r038_denies (order : StrictOrder 11 r038.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r038.denies (by decide +kernel) order

def r039 : Route := ⟨[1280, 1920, 1920, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r039_denies (order : StrictOrder 11 r039.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r039.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (139, r032.source),
  (146, r033.source),
  (147, r034.source),
  (150, r035.source),
  (151, r036.source),
  (152, r037.source),
  (153, r038.source),
  (154, r039.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r032_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r033_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r034_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r035_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r036_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r037_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r038_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r039_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At032To040
