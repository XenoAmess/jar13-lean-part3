module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes120To128

def r120 : Route := ⟨[1984, 1984, 1984, 1888, 1952, 1792, 0, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 6, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 4, 5, 6, 7]⟩
theorem r120_checked : r120.check = true := by decide +kernel
theorem r120_denies (order : StrictOrder 11 r120.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r120.denies r120_checked order

def r121 : Route := ⟨[1728, 1984, 1984, 1888, 1952, 1792, 0, 0, 0, 0, 0],[208, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 6, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 4, 5, 6, 7]⟩
theorem r121_checked : r121.check = true := by decide +kernel
theorem r121_denies (order : StrictOrder 11 r121.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r121.denies r121_checked order

def r122 : Route := ⟨[1984, 1472, 448, 1888, 1952, 1536, 0, 0, 0, 0, 0],[480, 480, 224, 416, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r122_checked : r122.check = true := by decide +kernel
theorem r122_denies (order : StrictOrder 11 r122.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r122.denies r122_checked order

def r123 : Route := ⟨[1984, 1984, 448, 1888, 1952, 1536, 0, 0, 0, 0, 0],[480, 480, 224, 416, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r123_checked : r123.check = true := by decide +kernel
theorem r123_denies (order : StrictOrder 11 r123.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r123.denies r123_checked order

def r124 : Route := ⟨[1856, 1984, 1984, 1888, 1952, 1792, 0, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 6, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 4, 5, 6, 7]⟩
theorem r124_checked : r124.check = true := by decide +kernel
theorem r124_denies (order : StrictOrder 11 r124.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r124.denies r124_checked order

def r125 : Route := ⟨[1600, 1984, 1984, 1888, 1952, 1792, 0, 0, 0, 0, 0],[208, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 6, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 4, 5, 6, 7]⟩
theorem r125_checked : r125.check = true := by decide +kernel
theorem r125_denies (order : StrictOrder 11 r125.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r125.denies r125_checked order

def r126 : Route := ⟨[1856, 1856, 1984, 1888, 1952, 1792, 0, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[0, 1, 2, 3, 6, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 4, 5, 6, 7]⟩
theorem r126_checked : r126.check = true := by decide +kernel
theorem r126_denies (order : StrictOrder 11 r126.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r126.denies r126_checked order

def r127 : Route := ⟨[1856, 1856, 1728, 1888, 1952, 1792, 0, 0, 0, 0, 0],[240, 240, 208, 240, 0, 0, 0, 0],[0, 1, 2, 3, 6, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 4, 5, 6, 7]⟩
theorem r127_checked : r127.check = true := by decide +kernel
theorem r127_denies (order : StrictOrder 11 r127.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r127.denies r127_checked order

#print axioms r120_denies
#print axioms r121_denies
#print axioms r122_denies
#print axioms r123_denies
#print axioms r124_denies
#print axioms r125_denies
#print axioms r126_denies
#print axioms r127_denies

end DenseRoutes120To128
end FiniteTopology.R865ElevenRoofFiveDense
