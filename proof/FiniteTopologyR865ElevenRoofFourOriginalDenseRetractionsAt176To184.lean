module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At176To184

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r176 : Route := ⟨[1792, 1920, 1920, 2016, 2016, 1280, 1536, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r176_denies (order : StrictOrder 11 r176.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r176.denies (by decide +kernel) order

def r177 : Route := ⟨[1792, 1920, 1920, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r177_denies (order : StrictOrder 11 r177.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r177.denies (by decide +kernel) order

def r178 : Route := ⟨[1920, 1920, 1920, 1888, 2016, 1792, 1792, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r178_denies (order : StrictOrder 11 r178.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r178.denies (by decide +kernel) order

def r179 : Route := ⟨[1664, 1920, 1920, 1888, 2016, 1792, 1792, 0, 0, 0, 0],[208, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r179_denies (order : StrictOrder 11 r179.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r179.denies (by decide +kernel) order

def r180 : Route := ⟨[1920, 1920, 1920, 1888, 2016, 1536, 1792, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r180_denies (order : StrictOrder 11 r180.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r180.denies (by decide +kernel) order

def r181 : Route := ⟨[1408, 1920, 1920, 1888, 2016, 1536, 1792, 0, 0, 0, 0],[176, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r181_denies (order : StrictOrder 11 r181.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r181.denies (by decide +kernel) order

def r182 : Route := ⟨[1664, 1920, 1920, 1888, 2016, 1536, 1792, 0, 0, 0, 0],[208, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r182_denies (order : StrictOrder 11 r182.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r182.denies (by decide +kernel) order

def r183 : Route := ⟨[1920, 1920, 1920, 1888, 2016, 1280, 1536, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 4, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r183_denies (order : StrictOrder 11 r183.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r183.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (3145, r176.source),
  (3203, r177.source),
  (3418, r178.source),
  (3419, r179.source),
  (3441, r180.source),
  (3442, r181.source),
  (3454, r182.source),
  (3485, r183.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r176_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r177_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r178_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r179_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r180_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r181_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r182_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r183_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At176To184
