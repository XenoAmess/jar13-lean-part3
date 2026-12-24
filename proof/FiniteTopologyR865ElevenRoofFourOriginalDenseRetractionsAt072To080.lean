module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At072To080

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r072 : Route := ⟨[1664, 1664, 1664, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[416, 416, 416, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r072_denies (order : StrictOrder 11 r072.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r072.denies (by decide +kernel) order

def r073 : Route := ⟨[1792, 1920, 1920, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[448, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r073_denies (order : StrictOrder 11 r073.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r073.denies (by decide +kernel) order

def r074 : Route := ⟨[1792, 1920, 1408, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[448, 480, 352, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r074_denies (order : StrictOrder 11 r074.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r074.denies (by decide +kernel) order

def r075 : Route := ⟨[1280, 1920, 1920, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[320, 480, 480, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r075_denies (order : StrictOrder 11 r075.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r075.denies (by decide +kernel) order

def r076 : Route := ⟨[1792, 1920, 1920, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[448, 480, 480, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r076_denies (order : StrictOrder 11 r076.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r076.denies (by decide +kernel) order

def r077 : Route := ⟨[1792, 1920, 1920, 384, 1856, 1984, 1536, 0, 0, 0, 0],[448, 480, 480, 96, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r077_denies (order : StrictOrder 11 r077.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r077.denies (by decide +kernel) order

def r078 : Route := ⟨[1792, 1920, 896, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[448, 480, 224, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r078_denies (order : StrictOrder 11 r078.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r078.denies (by decide +kernel) order

def r079 : Route := ⟨[768, 1920, 1920, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[192, 480, 480, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r079_denies (order : StrictOrder 11 r079.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r079.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (587, r072.source),
  (615, r073.source),
  (628, r074.source),
  (636, r075.source),
  (639, r076.source),
  (640, r077.source),
  (641, r078.source),
  (642, r079.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r072_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r073_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r074_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r075_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r076_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r077_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r078_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r079_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At072To080
