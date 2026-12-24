module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At144To152

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r144 : Route := ⟨[1920, 1920, 1920, 1856, 1856, 1856, 1536, 0, 0, 0, 0],[240, 240, 240, 224, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r144_denies (order : StrictOrder 11 r144.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r144.denies (by decide +kernel) order

def r145 : Route := ⟨[1920, 1920, 1920, 2016, 2016, 1920, 1920, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r145_denies (order : StrictOrder 11 r145.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r145.denies (by decide +kernel) order

def r146 : Route := ⟨[1792, 1920, 1920, 2016, 2016, 1920, 1920, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r146_denies (order : StrictOrder 11 r146.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r146.denies (by decide +kernel) order

def r147 : Route := ⟨[1920, 1920, 1920, 2016, 2016, 1792, 1920, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r147_denies (order : StrictOrder 11 r147.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r147.denies (by decide +kernel) order

def r148 : Route := ⟨[1664, 1920, 1920, 2016, 2016, 1792, 1920, 0, 0, 0, 0],[208, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r148_denies (order : StrictOrder 11 r148.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r148.denies (by decide +kernel) order

def r149 : Route := ⟨[1920, 1920, 1920, 2016, 2016, 1536, 1920, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r149_denies (order : StrictOrder 11 r149.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r149.denies (by decide +kernel) order

def r150 : Route := ⟨[1408, 1920, 1920, 2016, 2016, 1536, 1920, 0, 0, 0, 0],[176, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r150_denies (order : StrictOrder 11 r150.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r150.denies (by decide +kernel) order

def r151 : Route := ⟨[1792, 1920, 1920, 2016, 2016, 1792, 1920, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r151_denies (order : StrictOrder 11 r151.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r151.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (2384, r144.source),
  (2482, r145.source),
  (2483, r146.source),
  (2512, r147.source),
  (2513, r148.source),
  (2535, r149.source),
  (2536, r150.source),
  (2548, r151.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r144_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r145_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r146_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r147_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r148_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r149_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r150_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r151_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At144To152
