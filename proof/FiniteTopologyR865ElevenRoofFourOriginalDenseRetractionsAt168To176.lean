module

public import FiniteTopologyR865ElevenDenseMixedRetraction
public import FiniteTopologyR865ElevenRoofFourActualSemantics

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At168To176

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction
universe u

set_option maxHeartbeats 0
set_option maxRecDepth 36000

def r168 : Route := ⟨[1920, 1920, 896, 2016, 2016, 1280, 1536, 0, 0, 0, 0],[240, 240, 112, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r168_denies (order : StrictOrder 11 r168.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r168.denies (by decide +kernel) order

def r169 : Route := ⟨[1408, 1920, 1920, 2016, 2016, 1280, 1536, 0, 0, 0, 0],[176, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r169_denies (order : StrictOrder 11 r169.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r169.denies (by decide +kernel) order

def r170 : Route := ⟨[1920, 1920, 1920, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 9],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r170_denies (order : StrictOrder 11 r170.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r170.denies (by decide +kernel) order

def r171 : Route := ⟨[1408, 1408, 1408, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 10],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r171_denies (order : StrictOrder 11 r171.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r171.denies (by decide +kernel) order

def r172 : Route := ⟨[1920, 1408, 1408, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 10],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r172_denies (order : StrictOrder 11 r172.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r172.denies (by decide +kernel) order

def r173 : Route := ⟨[1920, 1920, 1408, 2016, 2016, 1536, 1536, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 7, 8, 10],[0, 1, 2, 3, 4, 7, 7, 5, 6, 7, 7]⟩

theorem r173_denies (order : StrictOrder 11 r173.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r173.denies (by decide +kernel) order

def r174 : Route := ⟨[1792, 1920, 1920, 2016, 2016, 1792, 1792, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r174_denies (order : StrictOrder 11 r174.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r174.denies (by decide +kernel) order

def r175 : Route := ⟨[1792, 1920, 1920, 2016, 2016, 1536, 1792, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 3, 4, 5, 6, 7]⟩

theorem r175_denies (order : StrictOrder 11 r175.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r175.denies (by decide +kernel) order

def models : List (Nat × Rows) := [
  (3008, r168.source),
  (3009, r169.source),
  (3045, r170.source),
  (3046, r171.source),
  (3050, r172.source),
  (3055, r173.source),
  (3058, r174.source),
  (3085, r175.source)]

theorem indexed_dispositions : DispositionBank.{u} models := by
  intro index row listed
  simp only [models, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with eq | eq | eq | eq | eq | eq | eq | eq
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r168_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r169_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r170_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r171_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r172_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r173_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r174_denies
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact .mixedDenied r175_denies

#print axioms indexed_dispositions

end FiniteTopology.R865OriginalElevenRoofFour.DenseRetractions.At168To176
