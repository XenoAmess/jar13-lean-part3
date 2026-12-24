module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At216To224

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r216 : Route := ⟨[1920, 1408, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 10],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r216_denies (order : StrictOrder 11 r216.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r216.denies (by decide +kernel) order

def r217 : Route := ⟨[1920, 1920, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r217_denies (order : StrictOrder 11 r217.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r217.denies (by decide +kernel) order

def r218 : Route := ⟨[1408, 1408, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 10],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r218_denies (order : StrictOrder 11 r218.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r218.denies (by decide +kernel) order

def r219 : Route := ⟨[1920, 1408, 2016, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 10],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r219_denies (order : StrictOrder 11 r219.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r219.denies (by decide +kernel) order

def r220 : Route := ⟨[1920, 1952, 1952, 1984, 1984, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r220_denies (order : StrictOrder 11 r220.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r220.denies (by decide +kernel) order

def r221 : Route := ⟨[1408, 1952, 1952, 1984, 1984, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 10],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r221_denies (order : StrictOrder 11 r221.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r221.denies (by decide +kernel) order

def r222 : Route := ⟨[1920, 1952, 1984, 1984, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r222_denies (order : StrictOrder 11 r222.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r222.denies (by decide +kernel) order

def r223 : Route := ⟨[1408, 1952, 1984, 1984, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 10],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r223_denies (order : StrictOrder 11 r223.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r223.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (6693, r216.source),
  (8233, r217.source),
  (8234, r218.source),
  (8237, r219.source),
  (11591, r220.source),
  (11592, r221.source),
  (12006, r222.source),
  (12007, r223.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r216_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r217_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r218_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r219_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r220_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r221_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r222_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r223_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At216To224
