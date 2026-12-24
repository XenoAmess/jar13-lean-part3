module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At152To160

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r152 : Route := ⟨[1792, 1920, 1920, 2016, 2016, 1536, 1920, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r152_denies (order : StrictOrder 11 r152.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r152.denies (by decide +kernel) order

def r153 : Route := ⟨[1920, 1920, 1920, 2016, 2016, 1664, 1792, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r153_denies (order : StrictOrder 11 r153.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r153.denies (by decide +kernel) order

def r154 : Route := ⟨[1408, 1920, 1920, 2016, 2016, 1664, 1792, 0, 0, 0, 0],[176, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r154_denies (order : StrictOrder 11 r154.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r154.denies (by decide +kernel) order

def r155 : Route := ⟨[1920, 1920, 1920, 2016, 2016, 1152, 1792, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r155_denies (order : StrictOrder 11 r155.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r155.denies (by decide +kernel) order

def r156 : Route := ⟨[896, 1920, 1920, 2016, 2016, 1152, 1792, 0, 0, 0, 0],[112, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r156_denies (order : StrictOrder 11 r156.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r156.denies (by decide +kernel) order

def r157 : Route := ⟨[1664, 1920, 1920, 2016, 2016, 1664, 1792, 0, 0, 0, 0],[208, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r157_denies (order : StrictOrder 11 r157.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r157.denies (by decide +kernel) order

def r158 : Route := ⟨[1664, 1920, 1920, 2016, 2016, 1152, 1792, 0, 0, 0, 0],[208, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r158_denies (order : StrictOrder 11 r158.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r158.denies (by decide +kernel) order

def r159 : Route := ⟨[1920, 1920, 1920, 2016, 2016, 384, 1536, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r159_denies (order : StrictOrder 11 r159.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r159.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (2575, r152.source),
  (2669, r153.source),
  (2670, r154.source),
  (2682, r155.source),
  (2683, r156.source),
  (2686, r157.source),
  (2703, r158.source),
  (2753, r159.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r152_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r153_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r154_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r155_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r156_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r157_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r158_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r159_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At152To160
