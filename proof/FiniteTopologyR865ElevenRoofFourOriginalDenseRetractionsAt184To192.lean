module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At184To192

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r184 : Route := ⟨[1920, 1920, 896, 1888, 2016, 1280, 1536, 0, 0, 0, 0],[240, 240, 112, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r184_denies (order : StrictOrder 11 r184.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r184.denies (by decide +kernel) order

def r185 : Route := ⟨[1408, 1920, 1920, 1888, 2016, 1280, 1536, 0, 0, 0, 0],[176, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r185_denies (order : StrictOrder 11 r185.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r185.denies (by decide +kernel) order

def r186 : Route := ⟨[1920, 1920, 1920, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r186_denies (order : StrictOrder 11 r186.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r186.denies (by decide +kernel) order

def r187 : Route := ⟨[1920, 1920, 1408, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[240, 240, 176, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r187_denies (order : StrictOrder 11 r187.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r187.denies (by decide +kernel) order

def r188 : Route := ⟨[1664, 1920, 1920, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[208, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r188_denies (order : StrictOrder 11 r188.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r188.denies (by decide +kernel) order

def r189 : Route := ⟨[1920, 1920, 1920, 1632, 2016, 1536, 1536, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r189_denies (order : StrictOrder 11 r189.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r189.denies (by decide +kernel) order

def r190 : Route := ⟨[1920, 1920, 1408, 1632, 2016, 1536, 1536, 0, 0, 0, 0],[240, 240, 176, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r190_denies (order : StrictOrder 11 r190.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r190.denies (by decide +kernel) order

def r191 : Route := ⟨[1792, 1920, 1920, 1888, 2016, 1792, 1792, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r191_denies (order : StrictOrder 11 r191.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r191.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (3488, r184.source),
  (3489, r185.source),
  (3525, r186.source),
  (3535, r187.source),
  (3538, r188.source),
  (3575, r189.source),
  (3585, r190.source),
  (3588, r191.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r184_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r185_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r186_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r187_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r188_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r189_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r190_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r191_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At184To192
