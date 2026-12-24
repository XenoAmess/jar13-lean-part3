module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes112To120

def r112 : Route := ⟨[1408, 1856, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0],[448, 416, 480, 448, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r112_checked : r112.check = true := by decide +kernel
theorem r112_denies (order : StrictOrder 11 r112.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r112.denies r112_checked order

def r113 : Route := ⟨[1920, 1856, 1856, 1952, 2016, 1792, 0, 0, 0, 0, 0],[480, 464, 464, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r113_checked : r113.check = true := by decide +kernel
theorem r113_denies (order : StrictOrder 11 r113.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r113.denies r113_checked order

def r114 : Route := ⟨[1920, 960, 1472, 1824, 2016, 1536, 0, 0, 0, 0, 0],[480, 240, 368, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r114_checked : r114.check = true := by decide +kernel
theorem r114_denies (order : StrictOrder 11 r114.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r114.denies r114_checked order

def r115 : Route := ⟨[384, 1984, 1984, 1824, 2016, 1536, 0, 0, 0, 0, 0],[96, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r115_checked : r115.check = true := by decide +kernel
theorem r115_denies (order : StrictOrder 11 r115.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r115.denies r115_checked order

def r116 : Route := ⟨[1280, 1984, 1984, 1824, 2016, 1536, 0, 0, 0, 0, 0],[320, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r116_checked : r116.check = true := by decide +kernel
theorem r116_denies (order : StrictOrder 11 r116.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r116.denies r116_checked order

def r117 : Route := ⟨[1920, 1920, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0],[480, 480, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r117_checked : r117.check = true := by decide +kernel
theorem r117_denies (order : StrictOrder 11 r117.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r117.denies r117_checked order

def r118 : Route := ⟨[1920, 1920, 1728, 1952, 2016, 1792, 0, 0, 0, 0, 0],[480, 480, 432, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r118_checked : r118.check = true := by decide +kernel
theorem r118_denies (order : StrictOrder 11 r118.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r118.denies r118_checked order

def r119 : Route := ⟨[1920, 1920, 1856, 1952, 2016, 1792, 0, 0, 0, 0, 0],[480, 480, 464, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r119_checked : r119.check = true := by decide +kernel
theorem r119_denies (order : StrictOrder 11 r119.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r119.denies r119_checked order

#print axioms r112_denies
#print axioms r113_denies
#print axioms r114_denies
#print axioms r115_denies
#print axioms r116_denies
#print axioms r117_denies
#print axioms r118_denies
#print axioms r119_denies

end DenseRoutes112To120
end FiniteTopology.R865ElevenRoofFiveDense
