module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At056To064

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r056 : Route := ⟨[1920, 1920, 1408, 384, 1856, 1984, 1536, 0, 0, 0, 0],[480, 480, 352, 96, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r056_denies (order : StrictOrder 11 r056.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r056.denies (by decide +kernel) order

def r057 : Route := ⟨[1920, 896, 1408, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[480, 224, 352, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r057_denies (order : StrictOrder 11 r057.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r057.denies (by decide +kernel) order

def r058 : Route := ⟨[1920, 1920, 1920, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 448, 384, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r058_denies (order : StrictOrder 11 r058.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r058.denies (by decide +kernel) order

def r059 : Route := ⟨[1920, 1920, 1920, 384, 1856, 1984, 1536, 0, 0, 0, 0],[480, 480, 480, 96, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r059_denies (order : StrictOrder 11 r059.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r059.denies (by decide +kernel) order

def r060 : Route := ⟨[1920, 1920, 896, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[480, 480, 224, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r060_denies (order : StrictOrder 11 r060.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r060.denies (by decide +kernel) order

def r061 : Route := ⟨[1664, 1920, 1920, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[416, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r061_denies (order : StrictOrder 11 r061.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r061.denies (by decide +kernel) order

def r062 : Route := ⟨[1664, 1920, 1408, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[416, 480, 352, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r062_denies (order : StrictOrder 11 r062.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r062.denies (by decide +kernel) order

def r063 : Route := ⟨[1152, 1920, 1920, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[288, 480, 480, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r063_denies (order : StrictOrder 11 r063.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r063.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (521, r056.source),
  (523, r057.source),
  (524, r058.source),
  (525, r059.source),
  (526, r060.source),
  (527, r061.source),
  (540, r062.source),
  (548, r063.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r056_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r057_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r058_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r059_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r060_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r061_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r062_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r063_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At056To064
