module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes088To096

def r088 : Route := ⟨[192, 1984, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0],[48, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r088_checked : r088.check = true := by decide +kernel
theorem r088_denies (order : StrictOrder 11 r088.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r088.denies r088_checked order

def r089 : Route := ⟨[960, 1472, 1728, 1952, 2016, 1792, 0, 0, 0, 0, 0],[240, 368, 432, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r089_checked : r089.check = true := by decide +kernel
theorem r089_denies (order : StrictOrder 11 r089.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r089.denies r089_checked order

def r090 : Route := ⟨[1984, 448, 448, 1952, 2016, 1536, 0, 0, 0, 0, 0],[480, 224, 224, 448, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r090_checked : r090.check = true := by decide +kernel
theorem r090_denies (order : StrictOrder 11 r090.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r090.denies r090_checked order

def r091 : Route := ⟨[1984, 1984, 1472, 1952, 2016, 1536, 0, 0, 0, 0, 0],[480, 480, 480, 448, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r091_checked : r091.check = true := by decide +kernel
theorem r091_denies (order : StrictOrder 11 r091.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r091.denies r091_checked order

def r092 : Route := ⟨[1984, 1984, 448, 1952, 2016, 1536, 0, 0, 0, 0, 0],[480, 480, 224, 448, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r092_checked : r092.check = true := by decide +kernel
theorem r092_denies (order : StrictOrder 11 r092.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r092.denies r092_checked order

def r093 : Route := ⟨[1984, 960, 1472, 1952, 2016, 1536, 0, 0, 0, 0, 0],[496, 240, 368, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r093_checked : r093.check = true := by decide +kernel
theorem r093_denies (order : StrictOrder 11 r093.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r093.denies r093_checked order

def r094 : Route := ⟨[1856, 1984, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0],[464, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r094_checked : r094.check = true := by decide +kernel
theorem r094_denies (order : StrictOrder 11 r094.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r094.denies r094_checked order

def r095 : Route := ⟨[1728, 1856, 1472, 1952, 2016, 1536, 0, 0, 0, 0, 0],[352, 416, 480, 448, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r095_checked : r095.check = true := by decide +kernel
theorem r095_denies (order : StrictOrder 11 r095.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r095.denies r095_checked order

#print axioms r088_denies
#print axioms r089_denies
#print axioms r090_denies
#print axioms r091_denies
#print axioms r092_denies
#print axioms r093_denies
#print axioms r094_denies
#print axioms r095_denies

end DenseRoutes088To096
end FiniteTopology.R865ElevenRoofFiveDense
