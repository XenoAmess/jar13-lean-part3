module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At088To096

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r088 : Route := ⟨[1792, 1664, 1664, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[448, 416, 416, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r088_denies (order : StrictOrder 11 r088.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r088.denies (by decide +kernel) order

def r089 : Route := ⟨[1792, 1792, 1920, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[448, 448, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r089_denies (order : StrictOrder 11 r089.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r089.denies (by decide +kernel) order

def r090 : Route := ⟨[1792, 1792, 1920, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[448, 448, 480, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r090_denies (order : StrictOrder 11 r090.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r090.denies (by decide +kernel) order

def r091 : Route := ⟨[1792, 1280, 1920, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[448, 320, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r091_denies (order : StrictOrder 11 r091.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r091.denies (by decide +kernel) order

def r092 : Route := ⟨[1536, 1792, 1920, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[384, 448, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r092_denies (order : StrictOrder 11 r092.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r092.denies (by decide +kernel) order

def r093 : Route := ⟨[1792, 1792, 1664, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[448, 448, 416, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r093_denies (order : StrictOrder 11 r093.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r093.denies (by decide +kernel) order

def r094 : Route := ⟨[1792, 1792, 1792, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[448, 448, 448, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r094_denies (order : StrictOrder 11 r094.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r094.denies (by decide +kernel) order

def r095 : Route := ⟨[1920, 1920, 1920, 1920, 1728, 1856, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 5, 6, 7]⟩

theorem r095_denies (order : StrictOrder 11 r095.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r095.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (718, r088.source),
  (789, r089.source),
  (812, r090.source),
  (818, r091.source),
  (820, r092.source),
  (844, r093.source),
  (939, r094.source),
  (1015, r095.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r088_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r089_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r090_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r091_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r092_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r093_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r094_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r095_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At088To096
