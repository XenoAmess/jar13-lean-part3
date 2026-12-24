module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At024To032

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r024 : Route := ⟨[1792, 1152, 1920, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[448, 288, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r024_denies (order : StrictOrder 11 r024.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r024.denies (by decide +kernel) order

def r025 : Route := ⟨[1536, 1664, 1920, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[384, 416, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r025_denies (order : StrictOrder 11 r025.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r025.denies (by decide +kernel) order

def r026 : Route := ⟨[1792, 1408, 1664, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[448, 352, 416, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r026_denies (order : StrictOrder 11 r026.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r026.denies (by decide +kernel) order

def r027 : Route := ⟨[1792, 1664, 1664, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[448, 416, 416, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r027_denies (order : StrictOrder 11 r027.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r027.denies (by decide +kernel) order

def r028 : Route := ⟨[1792, 1920, 1920, 1920, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 9],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r028_denies (order : StrictOrder 11 r028.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r028.denies (by decide +kernel) order

def r029 : Route := ⟨[1792, 1408, 1408, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r029_denies (order : StrictOrder 11 r029.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r029.denies (by decide +kernel) order

def r030 : Route := ⟨[768, 1408, 1408, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[1, 2, 3, 4, 5, 7, 8, 10],[0, 0, 1, 2, 3, 4, 7, 5, 6, 7, 7]⟩

theorem r030_denies (order : StrictOrder 11 r030.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r030.denies (by decide +kernel) order

def r031 : Route := ⟨[1280, 1920, 1408, 1408, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r031_denies (order : StrictOrder 11 r031.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r031.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (63, r024.source),
  (65, r025.source),
  (67, r026.source),
  (73, r027.source),
  (126, r028.source),
  (127, r029.source),
  (133, r030.source),
  (134, r031.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r024_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r025_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r026_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r027_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r028_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r029_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r030_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r031_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At024To032
