module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At160To168

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r160 : Route := ⟨[1408, 1920, 1920, 2016, 2016, 1408, 1536, 0, 0, 0, 0],[176, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r160_denies (order : StrictOrder 11 r160.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r160.denies (by decide +kernel) order

def r161 : Route := ⟨[1408, 1920, 1920, 2016, 2016, 384, 1536, 0, 0, 0, 0],[176, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r161_denies (order : StrictOrder 11 r161.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r161.denies (by decide +kernel) order

def r162 : Route := ⟨[1920, 1920, 1920, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r162_denies (order : StrictOrder 11 r162.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r162.denies (by decide +kernel) order

def r163 : Route := ⟨[1664, 1920, 1920, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[208, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r163_denies (order : StrictOrder 11 r163.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r163.denies (by decide +kernel) order

def r164 : Route := ⟨[1920, 1920, 1920, 2016, 2016, 1536, 1792, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r164_denies (order : StrictOrder 11 r164.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r164.denies (by decide +kernel) order

def r165 : Route := ⟨[1408, 1920, 1920, 2016, 2016, 1536, 1792, 0, 0, 0, 0],[176, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r165_denies (order : StrictOrder 11 r165.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r165.denies (by decide +kernel) order

def r166 : Route := ⟨[1664, 1920, 1920, 2016, 2016, 1536, 1792, 0, 0, 0, 0],[208, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r166_denies (order : StrictOrder 11 r166.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r166.denies (by decide +kernel) order

def r167 : Route := ⟨[1920, 1920, 1920, 2016, 2016, 1280, 1536, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r167_denies (order : StrictOrder 11 r167.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r167.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (2754, r160.source),
  (2760, r161.source),
  (2938, r162.source),
  (2939, r163.source),
  (2961, r164.source),
  (2962, r165.source),
  (2974, r166.source),
  (3005, r167.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r160_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r161_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r162_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r163_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r164_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r165_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r166_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r167_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At160To168
