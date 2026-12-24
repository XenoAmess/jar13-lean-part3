module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At000To008

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r000 : Route := ⟨[1920, 1920, 1920, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[480, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r000_denies (order : StrictOrder 11 r000.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r000.denies (by decide +kernel) order

def r001 : Route := ⟨[1664, 1920, 1920, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[416, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r001_denies (order : StrictOrder 11 r001.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r001.denies (by decide +kernel) order

def r002 : Route := ⟨[1152, 1920, 1920, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[288, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r002_denies (order : StrictOrder 11 r002.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r002.denies (by decide +kernel) order

def r003 : Route := ⟨[1408, 1664, 1920, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[352, 416, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r003_denies (order : StrictOrder 11 r003.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r003.denies (by decide +kernel) order

def r004 : Route := ⟨[384, 1664, 1920, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[96, 416, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r004_denies (order : StrictOrder 11 r004.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r004.denies (by decide +kernel) order

def r005 : Route := ⟨[1664, 1664, 1920, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[416, 416, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r005_denies (order : StrictOrder 11 r005.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r005.denies (by decide +kernel) order

def r006 : Route := ⟨[1152, 1664, 1920, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[288, 416, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r006_denies (order : StrictOrder 11 r006.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r006.denies (by decide +kernel) order

def r007 : Route := ⟨[896, 1408, 1664, 1920, 1984, 1984, 1792, 0, 0, 0, 0],[224, 352, 416, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r007_denies (order : StrictOrder 11 r007.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r007.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (0, r000.source),
  (1, r001.source),
  (2, r002.source),
  (3, r003.source),
  (4, r004.source),
  (5, r005.source),
  (6, r006.source),
  (9, r007.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r000_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r001_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r002_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r003_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r004_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r005_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r006_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r007_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At000To008
