module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At208To216

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r208 : Route := ⟨[1792, 1920, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 9],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r208_denies (order : StrictOrder 11 r208.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r208.denies (by decide +kernel) order

def r209 : Route := ⟨[1280, 1920, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r209_denies (order : StrictOrder 11 r209.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r209.denies (by decide +kernel) order

def r210 : Route := ⟨[1792, 1408, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[384, 448, 448, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r210_denies (order : StrictOrder 11 r210.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r210.denies (by decide +kernel) order

def r211 : Route := ⟨[768, 1408, 1984, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[1, 2, 3, 4, 5, 7, 8, 10],[0, 0, 1, 2, 3, 4, 7, 5, 6, 7, 7]⟩

theorem r211_denies (order : StrictOrder 11 r211.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r211.denies (by decide +kernel) order

def r212 : Route := ⟨[1920, 1920, 1856, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 384, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 9],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r212_denies (order : StrictOrder 11 r212.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r212.denies (by decide +kernel) order

def r213 : Route := ⟨[1408, 1920, 1856, 1984, 1984, 1984, 1536, 0, 0, 0, 0],[448, 448, 384, 448, 448, 448, 0, 0, 0],[0, 1, 2, 3, 4, 5, 7, 8, 10],[0, 1, 2, 3, 4, 5, 8, 6, 7, 8, 8]⟩

theorem r213_denies (order : StrictOrder 11 r213.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r213.denies (by decide +kernel) order

def r214 : Route := ⟨[1920, 1920, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r214_denies (order : StrictOrder 11 r214.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r214.denies (by decide +kernel) order

def r215 : Route := ⟨[1408, 1408, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 10],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r215_denies (order : StrictOrder 11 r215.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r215.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (6093, r208.source),
  (6094, r209.source),
  (6095, r210.source),
  (6096, r211.source),
  (6113, r212.source),
  (6114, r213.source),
  (6689, r214.source),
  (6690, r215.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r208_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r209_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r210_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r211_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r212_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r213_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r214_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r215_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At208To216
