module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes040To048

def r040 : Route := ⟨[1920, 1472, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0],[448, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r040_checked : r040.check = true := by decide +kernel
theorem r040_denies (order : StrictOrder 11 r040.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r040.denies r040_checked order

def r041 : Route := ⟨[1920, 448, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0],[448, 224, 224, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r041_checked : r041.check = true := by decide +kernel
theorem r041_denies (order : StrictOrder 11 r041.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r041.denies r041_checked order

def r042 : Route := ⟨[896, 1472, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[1, 2, 3, 4, 6, 7, 8, 10],[0, 0, 1, 2, 3, 7, 4, 5, 6, 7, 7]⟩
theorem r042_checked : r042.check = true := by decide +kernel
theorem r042_denies (order : StrictOrder 11 r042.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r042.denies r042_checked order

def r043 : Route := ⟨[384, 1984, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0],[192, 480, 224, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r043_checked : r043.check = true := by decide +kernel
theorem r043_denies (order : StrictOrder 11 r043.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r043.denies r043_checked order

def r044 : Route := ⟨[1920, 1984, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0],[448, 480, 224, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r044_checked : r044.check = true := by decide +kernel
theorem r044_denies (order : StrictOrder 11 r044.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r044.denies r044_checked order

def r045 : Route := ⟨[1920, 960, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0],[480, 240, 368, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r045_checked : r045.check = true := by decide +kernel
theorem r045_denies (order : StrictOrder 11 r045.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r045.denies r045_checked order

def r046 : Route := ⟨[1408, 1984, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0],[448, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r046_checked : r046.check = true := by decide +kernel
theorem r046_denies (order : StrictOrder 11 r046.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r046.denies r046_checked order

def r047 : Route := ⟨[384, 1984, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0],[192, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r047_checked : r047.check = true := by decide +kernel
theorem r047_denies (order : StrictOrder 11 r047.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r047.denies r047_checked order

#print axioms r040_denies
#print axioms r041_denies
#print axioms r042_denies
#print axioms r043_denies
#print axioms r044_denies
#print axioms r045_denies
#print axioms r046_denies
#print axioms r047_denies

end DenseRoutes040To048
end FiniteTopology.R865ElevenRoofFiveDense
