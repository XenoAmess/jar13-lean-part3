module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At192To200

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r192 : Route := ⟨[1792, 1920, 1920, 1888, 2016, 1536, 1792, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r192_denies (order : StrictOrder 11 r192.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r192.denies (by decide +kernel) order

def r193 : Route := ⟨[1792, 1920, 1920, 1888, 2016, 1280, 1536, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r193_denies (order : StrictOrder 11 r193.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r193.denies (by decide +kernel) order

def r194 : Route := ⟨[1792, 1920, 1920, 1888, 2016, 1536, 1536, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r194_denies (order : StrictOrder 11 r194.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r194.denies (by decide +kernel) order

def r195 : Route := ⟨[1792, 1920, 1920, 1632, 2016, 1536, 1536, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r195_denies (order : StrictOrder 11 r195.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r195.denies (by decide +kernel) order

def r196 : Route := ⟨[1920, 1920, 1920, 1888, 1888, 1792, 1792, 0, 0, 0, 0],[240, 240, 240, 224, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r196_denies (order : StrictOrder 11 r196.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r196.denies (by decide +kernel) order

def r197 : Route := ⟨[1920, 1920, 1920, 1888, 1888, 1536, 1792, 0, 0, 0, 0],[240, 240, 240, 224, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r197_denies (order : StrictOrder 11 r197.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r197.denies (by decide +kernel) order

def r198 : Route := ⟨[1920, 1920, 1920, 1888, 1888, 1280, 1536, 0, 0, 0, 0],[240, 240, 240, 224, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r198_denies (order : StrictOrder 11 r198.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r198.denies (by decide +kernel) order

def r199 : Route := ⟨[1920, 1920, 1920, 1888, 1888, 1536, 1536, 0, 0, 0, 0],[240, 240, 240, 224, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r199_denies (order : StrictOrder 11 r199.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r199.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (3615, r192.source),
  (3675, r193.source),
  (3733, r194.source),
  (3797, r195.source),
  (4098, r196.source),
  (4121, r197.source),
  (4165, r198.source),
  (4205, r199.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r192_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r193_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r194_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r195_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r196_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r197_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r198_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r199_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At192To200
