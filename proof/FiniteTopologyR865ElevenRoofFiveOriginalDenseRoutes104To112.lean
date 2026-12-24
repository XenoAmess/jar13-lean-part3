module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes104To112

def r104 : Route := ⟨[1920, 1984, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0],[480, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r104_checked : r104.check = true := by decide +kernel
theorem r104_denies (order : StrictOrder 11 r104.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r104.denies r104_checked order

def r105 : Route := ⟨[896, 1472, 1472, 1952, 2016, 1536, 0, 0, 0, 0, 0],[240, 240, 224, 240, 0, 0, 0, 0],[1, 2, 3, 4, 6, 7, 8, 10],[0, 0, 1, 2, 3, 7, 4, 5, 6, 7, 7]⟩
theorem r105_checked : r105.check = true := by decide +kernel
theorem r105_denies (order : StrictOrder 11 r105.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r105.denies r105_checked order

def r106 : Route := ⟨[1920, 960, 1472, 1952, 2016, 1536, 0, 0, 0, 0, 0],[480, 240, 368, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r106_checked : r106.check = true := by decide +kernel
theorem r106_denies (order : StrictOrder 11 r106.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r106.denies r106_checked order

def r107 : Route := ⟨[1408, 1984, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0],[448, 480, 480, 448, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r107_checked : r107.check = true := by decide +kernel
theorem r107_denies (order : StrictOrder 11 r107.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r107.denies r107_checked order

def r108 : Route := ⟨[384, 1984, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0],[192, 480, 480, 448, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r108_checked : r108.check = true := by decide +kernel
theorem r108_denies (order : StrictOrder 11 r108.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r108.denies r108_checked order

def r109 : Route := ⟨[1792, 1984, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0],[448, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r109_checked : r109.check = true := by decide +kernel
theorem r109_denies (order : StrictOrder 11 r109.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r109.denies r109_checked order

def r110 : Route := ⟨[1536, 1984, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0],[384, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r110_checked : r110.check = true := by decide +kernel
theorem r110_denies (order : StrictOrder 11 r110.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r110.denies r110_checked order

def r111 : Route := ⟨[1920, 1344, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0],[448, 416, 480, 448, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r111_checked : r111.check = true := by decide +kernel
theorem r111_denies (order : StrictOrder 11 r111.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r111.denies r111_checked order

#print axioms r104_denies
#print axioms r105_denies
#print axioms r106_denies
#print axioms r107_denies
#print axioms r108_denies
#print axioms r109_denies
#print axioms r110_denies
#print axioms r111_denies

end DenseRoutes104To112
end FiniteTopology.R865ElevenRoofFiveDense
