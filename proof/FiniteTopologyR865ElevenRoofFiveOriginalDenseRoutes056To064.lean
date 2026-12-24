module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes056To064

def r056 : Route := ⟨[1536, 1984, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0],[256, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r056_checked : r056.check = true := by decide +kernel
theorem r056_denies (order : StrictOrder 11 r056.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r056.denies r056_checked order

def r057 : Route := ⟨[1536, 1472, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0],[256, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r057_checked : r057.check = true := by decide +kernel
theorem r057_denies (order : StrictOrder 11 r057.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r057.denies r057_checked order

def r058 : Route := ⟨[1536, 1984, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0],[256, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r058_checked : r058.check = true := by decide +kernel
theorem r058_denies (order : StrictOrder 11 r058.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r058.denies r058_checked order

def r059 : Route := ⟨[1856, 1920, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[464, 480, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r059_checked : r059.check = true := by decide +kernel
theorem r059_denies (order : StrictOrder 11 r059.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r059.denies r059_checked order

def r060 : Route := ⟨[1856, 1920, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0],[464, 480, 432, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r060_checked : r060.check = true := by decide +kernel
theorem r060_denies (order : StrictOrder 11 r060.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r060.denies r060_checked order

def r061 : Route := ⟨[1856, 1920, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0],[416, 448, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r061_checked : r061.check = true := by decide +kernel
theorem r061_denies (order : StrictOrder 11 r061.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r061.denies r061_checked order

def r062 : Route := ⟨[1856, 1920, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0],[416, 448, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r062_checked : r062.check = true := by decide +kernel
theorem r062_denies (order : StrictOrder 11 r062.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r062.denies r062_checked order

def r063 : Route := ⟨[1856, 1920, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0],[416, 448, 224, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r063_checked : r063.check = true := by decide +kernel
theorem r063_denies (order : StrictOrder 11 r063.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r063.denies r063_checked order

#print axioms r056_denies
#print axioms r057_denies
#print axioms r058_denies
#print axioms r059_denies
#print axioms r060_denies
#print axioms r061_denies
#print axioms r062_denies
#print axioms r063_denies

end DenseRoutes056To064
end FiniteTopology.R865ElevenRoofFiveDense
