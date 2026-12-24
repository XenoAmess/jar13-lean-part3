module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At080To088

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r080 : Route := ⟨[1280, 1920, 1920, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[320, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r080_denies (order : StrictOrder 11 r080.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r080.denies (by decide +kernel) order

def r081 : Route := ⟨[1536, 1920, 1920, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[384, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r081_denies (order : StrictOrder 11 r081.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r081.denies (by decide +kernel) order

def r082 : Route := ⟨[1536, 1920, 1920, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[384, 480, 480, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r082_denies (order : StrictOrder 11 r082.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r082.denies (by decide +kernel) order

def r083 : Route := ⟨[1792, 1664, 1920, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[448, 416, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r083_denies (order : StrictOrder 11 r083.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r083.denies (by decide +kernel) order

def r084 : Route := ⟨[1792, 1664, 1920, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[448, 416, 480, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r084_denies (order : StrictOrder 11 r084.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r084.denies (by decide +kernel) order

def r085 : Route := ⟨[1792, 1152, 1920, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[448, 288, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r085_denies (order : StrictOrder 11 r085.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r085.denies (by decide +kernel) order

def r086 : Route := ⟨[1280, 1664, 1920, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[320, 416, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r086_denies (order : StrictOrder 11 r086.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r086.denies (by decide +kernel) order

def r087 : Route := ⟨[1536, 1664, 1920, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[384, 416, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r087_denies (order : StrictOrder 11 r087.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r087.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (643, r080.source),
  (644, r081.source),
  (654, r082.source),
  (657, r083.source),
  (691, r084.source),
  (698, r085.source),
  (700, r086.source),
  (701, r087.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r080_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r081_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r082_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r083_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r084_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r085_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r086_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r087_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At080To088
