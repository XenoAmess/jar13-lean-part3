module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At104To112

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r104 : Route := ⟨[1920, 1920, 896, 1408, 1856, 1856, 1536, 0, 0, 0, 0],[480, 480, 224, 352, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r104_denies (order : StrictOrder 11 r104.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r104.denies (by decide +kernel) order

def r105 : Route := ⟨[1664, 1920, 1920, 1920, 1856, 1856, 1536, 0, 0, 0, 0],[416, 480, 480, 480, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r105_denies (order : StrictOrder 11 r105.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r105.denies (by decide +kernel) order

def r106 : Route := ⟨[1664, 1920, 1920, 1408, 1856, 1856, 1536, 0, 0, 0, 0],[416, 480, 480, 352, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r106_denies (order : StrictOrder 11 r106.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r106.denies (by decide +kernel) order

def r107 : Route := ⟨[1152, 1920, 1920, 1920, 1856, 1856, 1536, 0, 0, 0, 0],[288, 480, 480, 480, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r107_denies (order : StrictOrder 11 r107.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r107.denies (by decide +kernel) order

def r108 : Route := ⟨[1664, 1664, 1920, 1920, 1856, 1856, 1536, 0, 0, 0, 0],[416, 416, 480, 480, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r108_denies (order : StrictOrder 11 r108.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r108.denies (by decide +kernel) order

def r109 : Route := ⟨[1792, 1920, 1920, 1920, 1856, 1856, 1536, 0, 0, 0, 0],[448, 480, 480, 480, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r109_denies (order : StrictOrder 11 r109.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r109.denies (by decide +kernel) order

def r110 : Route := ⟨[1792, 1920, 1920, 1408, 1856, 1856, 1536, 0, 0, 0, 0],[448, 480, 480, 352, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r110_denies (order : StrictOrder 11 r110.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r110.denies (by decide +kernel) order

def r111 : Route := ⟨[1280, 1920, 1920, 1920, 1856, 1856, 1536, 0, 0, 0, 0],[320, 480, 480, 480, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r111_denies (order : StrictOrder 11 r111.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r111.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (1311, r104.source),
  (1312, r105.source),
  (1336, r106.source),
  (1340, r107.source),
  (1341, r108.source),
  (1400, r109.source),
  (1424, r110.source),
  (1428, r111.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r104_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r105_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r106_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r107_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r108_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r109_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r110_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r111_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At104To112
