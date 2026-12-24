module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At064To072

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r064 : Route := ⟨[1664, 1920, 1920, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[416, 480, 480, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r064_denies (order : StrictOrder 11 r064.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r064.denies (by decide +kernel) order

def r065 : Route := ⟨[1664, 1920, 1920, 384, 1856, 1984, 1536, 0, 0, 0, 0],[416, 480, 480, 96, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r065_denies (order : StrictOrder 11 r065.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r065.denies (by decide +kernel) order

def r066 : Route := ⟨[1664, 1920, 896, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[416, 480, 224, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r066_denies (order : StrictOrder 11 r066.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r066.denies (by decide +kernel) order

def r067 : Route := ⟨[640, 1920, 1920, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[160, 480, 480, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r067_denies (order : StrictOrder 11 r067.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r067.denies (by decide +kernel) order

def r068 : Route := ⟨[1152, 1920, 1920, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[288, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r068_denies (order : StrictOrder 11 r068.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r068.denies (by decide +kernel) order

def r069 : Route := ⟨[1664, 1664, 1920, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[416, 416, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r069_denies (order : StrictOrder 11 r069.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r069.denies (by decide +kernel) order

def r070 : Route := ⟨[1664, 1664, 1920, 1408, 1856, 1984, 1536, 0, 0, 0, 0],[416, 416, 480, 352, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r070_denies (order : StrictOrder 11 r070.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r070.denies (by decide +kernel) order

def r071 : Route := ⟨[1664, 1152, 1920, 1920, 1856, 1984, 1536, 0, 0, 0, 0],[416, 288, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 5, 7, 8, 9, 10],[0, 1, 2, 3, 4, 4, 4, 5, 6, 7, 8]⟩

theorem r071_denies (order : StrictOrder 11 r071.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r071.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (551, r064.source),
  (552, r065.source),
  (553, r066.source),
  (554, r067.source),
  (555, r068.source),
  (556, r069.source),
  (579, r070.source),
  (585, r071.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r064_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r065_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r066_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r067_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r068_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r069_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r070_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r071_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At064To072
