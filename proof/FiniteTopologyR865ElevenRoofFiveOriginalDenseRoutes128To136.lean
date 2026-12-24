module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes128To136

def r128 : Route := ⟨[1792, 1984, 1984, 1888, 1952, 1792, 0, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 6, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 4, 5, 6, 7]⟩
theorem r128_checked : r128.check = true := by decide +kernel
theorem r128_denies (order : StrictOrder 11 r128.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r128.denies r128_checked order

def r129 : Route := ⟨[1920, 1856, 1984, 1888, 1952, 1792, 0, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 6, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 5, 6, 7]⟩
theorem r129_checked : r129.check = true := by decide +kernel
theorem r129_denies (order : StrictOrder 11 r129.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r129.denies r129_checked order

def r130 : Route := ⟨[1920, 1856, 1856, 1888, 1952, 1792, 0, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 6, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 5, 6, 7]⟩
theorem r130_checked : r130.check = true := by decide +kernel
theorem r130_denies (order : StrictOrder 11 r130.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r130.denies r130_checked order

def r131 : Route := ⟨[1984, 1984, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0],[496, 496, 496, 480, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r131_checked : r131.check = true := by decide +kernel
theorem r131_denies (order : StrictOrder 11 r131.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r131.denies r131_checked order

def r132 : Route := ⟨[1728, 1984, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0],[432, 496, 496, 480, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r132_checked : r132.check = true := by decide +kernel
theorem r132_denies (order : StrictOrder 11 r132.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r132.denies r132_checked order

def r133 : Route := ⟨[1216, 1984, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0],[304, 496, 496, 480, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r133_checked : r133.check = true := by decide +kernel
theorem r133_denies (order : StrictOrder 11 r133.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r133.denies r133_checked order

def r134 : Route := ⟨[1472, 1728, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0],[368, 432, 496, 480, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r134_checked : r134.check = true := by decide +kernel
theorem r134_denies (order : StrictOrder 11 r134.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r134.denies r134_checked order

def r135 : Route := ⟨[1728, 1728, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0],[432, 432, 496, 480, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r135_checked : r135.check = true := by decide +kernel
theorem r135_denies (order : StrictOrder 11 r135.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r135.denies r135_checked order

#print axioms r128_denies
#print axioms r129_denies
#print axioms r130_denies
#print axioms r131_denies
#print axioms r132_denies
#print axioms r133_denies
#print axioms r134_denies
#print axioms r135_denies

end DenseRoutes128To136
end FiniteTopology.R865ElevenRoofFiveDense
