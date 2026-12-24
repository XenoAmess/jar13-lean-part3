module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At136To144

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r136 : Route := ⟨[1792, 1920, 1920, 1856, 1984, 1984, 1536, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r136_denies (order : StrictOrder 11 r136.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r136.denies (by decide +kernel) order

def r137 : Route := ⟨[1920, 1920, 1920, 1728, 1856, 1984, 1536, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 5, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r137_denies (order : StrictOrder 11 r137.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r137.denies (by decide +kernel) order

def r138 : Route := ⟨[1920, 1920, 1408, 1728, 1856, 1984, 1536, 0, 0, 0, 0],[240, 240, 176, 240, 0, 0, 0, 0],[0, 1, 2, 5, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r138_denies (order : StrictOrder 11 r138.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r138.denies (by decide +kernel) order

def r139 : Route := ⟨[1664, 1920, 1920, 1728, 1856, 1984, 1536, 0, 0, 0, 0],[208, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 5, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r139_denies (order : StrictOrder 11 r139.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r139.denies (by decide +kernel) order

def r140 : Route := ⟨[1920, 1920, 1920, 1856, 1856, 1984, 1536, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 5, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r140_denies (order : StrictOrder 11 r140.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r140.denies (by decide +kernel) order

def r141 : Route := ⟨[1920, 1920, 1408, 1856, 1856, 1984, 1536, 0, 0, 0, 0],[240, 240, 176, 240, 0, 0, 0, 0],[0, 1, 2, 5, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r141_denies (order : StrictOrder 11 r141.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r141.denies (by decide +kernel) order

def r142 : Route := ⟨[1664, 1920, 1920, 1856, 1856, 1984, 1536, 0, 0, 0, 0],[208, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 5, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r142_denies (order : StrictOrder 11 r142.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r142.denies (by decide +kernel) order

def r143 : Route := ⟨[1792, 1920, 1920, 1856, 1856, 1984, 1536, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 5, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r143_denies (order : StrictOrder 11 r143.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r143.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (1915, r136.source),
  (2023, r137.source),
  (2029, r138.source),
  (2032, r139.source),
  (2112, r140.source),
  (2118, r141.source),
  (2121, r142.source),
  (2152, r143.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r136_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r137_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r138_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r139_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r140_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r141_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r142_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r143_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At136To144
