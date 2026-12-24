module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes096To104

def r096 : Route := ⟨[1856, 1856, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0],[464, 464, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r096_checked : r096.check = true := by decide +kernel
theorem r096_denies (order : StrictOrder 11 r096.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r096.denies r096_checked order

def r097 : Route := ⟨[1856, 1856, 1856, 1952, 2016, 1792, 0, 0, 0, 0, 0],[464, 464, 464, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r097_checked : r097.check = true := by decide +kernel
theorem r097_denies (order : StrictOrder 11 r097.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r097.denies r097_checked order

def r098 : Route := ⟨[1984, 1472, 1472, 1824, 2016, 1536, 0, 0, 0, 0, 0],[480, 480, 480, 384, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r098_checked : r098.check = true := by decide +kernel
theorem r098_denies (order : StrictOrder 11 r098.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r098.denies r098_checked order

def r099 : Route := ⟨[1984, 1984, 448, 1824, 2016, 1536, 0, 0, 0, 0, 0],[480, 480, 224, 384, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r099_checked : r099.check = true := by decide +kernel
theorem r099_denies (order : StrictOrder 11 r099.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r099.denies r099_checked order

def r100 : Route := ⟨[1984, 960, 1472, 1824, 2016, 1536, 0, 0, 0, 0, 0],[496, 240, 368, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r100_checked : r100.check = true := by decide +kernel
theorem r100_denies (order : StrictOrder 11 r100.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r100.denies r100_checked order

def r101 : Route := ⟨[1728, 1472, 1472, 1824, 2016, 1536, 0, 0, 0, 0, 0],[352, 480, 480, 384, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r101_checked : r101.check = true := by decide +kernel
theorem r101_denies (order : StrictOrder 11 r101.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r101.denies r101_checked order

def r102 : Route := ⟨[1728, 960, 1472, 1824, 2016, 1536, 0, 0, 0, 0, 0],[432, 240, 368, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r102_checked : r102.check = true := by decide +kernel
theorem r102_denies (order : StrictOrder 11 r102.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r102.denies r102_checked order

def r103 : Route := ⟨[192, 1984, 1984, 1824, 2016, 1536, 0, 0, 0, 0, 0],[48, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r103_checked : r103.check = true := by decide +kernel
theorem r103_denies (order : StrictOrder 11 r103.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r103.denies r103_checked order

#print axioms r096_denies
#print axioms r097_denies
#print axioms r098_denies
#print axioms r099_denies
#print axioms r100_denies
#print axioms r101_denies
#print axioms r102_denies
#print axioms r103_denies

end DenseRoutes096To104
end FiniteTopology.R865ElevenRoofFiveDense
