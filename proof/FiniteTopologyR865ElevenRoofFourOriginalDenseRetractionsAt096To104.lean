module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At096To104

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r096 : Route := ⟨[1920, 1920, 1920, 1408, 1728, 1856, 1536, 0, 0, 0, 0],[240, 240, 240, 176, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 0, 0, 0, 4, 5, 6, 7]⟩

theorem r096_denies (order : StrictOrder 11 r096.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r096.denies (by decide +kernel) order

def r097 : Route := ⟨[1664, 1920, 1920, 1920, 1728, 1856, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 5, 6, 7]⟩

theorem r097_denies (order : StrictOrder 11 r097.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r097.denies (by decide +kernel) order

def r098 : Route := ⟨[1664, 1664, 1920, 1920, 1728, 1856, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 5, 6, 7]⟩

theorem r098_denies (order : StrictOrder 11 r098.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r098.denies (by decide +kernel) order

def r099 : Route := ⟨[1664, 1664, 1664, 1920, 1728, 1856, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 5, 6, 7]⟩

theorem r099_denies (order : StrictOrder 11 r099.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r099.denies (by decide +kernel) order

def r100 : Route := ⟨[1920, 1920, 1920, 1920, 1856, 1856, 1536, 0, 0, 0, 0],[480, 480, 480, 480, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r100_denies (order : StrictOrder 11 r100.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r100.denies (by decide +kernel) order

def r101 : Route := ⟨[1920, 1920, 1408, 1408, 1856, 1856, 1536, 0, 0, 0, 0],[480, 480, 352, 352, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r101_denies (order : StrictOrder 11 r101.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r101.denies (by decide +kernel) order

def r102 : Route := ⟨[1920, 1920, 1920, 1408, 1856, 1856, 1536, 0, 0, 0, 0],[480, 480, 480, 352, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r102_denies (order : StrictOrder 11 r102.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r102.denies (by decide +kernel) order

def r103 : Route := ⟨[1920, 1920, 1920, 384, 1856, 1856, 1536, 0, 0, 0, 0],[480, 480, 480, 96, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r103_denies (order : StrictOrder 11 r103.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r103.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (1029, r096.source),
  (1032, r097.source),
  (1061, r098.source),
  (1092, r099.source),
  (1295, r100.source),
  (1303, r101.source),
  (1309, r102.source),
  (1310, r103.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r096_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r097_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r098_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r099_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r100_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r101_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r102_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r103_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At096To104
