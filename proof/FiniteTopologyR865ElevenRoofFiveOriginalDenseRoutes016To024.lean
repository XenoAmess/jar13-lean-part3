module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes016To024

def r016 : Route := ⟨[1472, 1472, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0],[368, 368, 432, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r016_checked : r016.check = true := by decide +kernel
theorem r016_denies (order : StrictOrder 11 r016.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r016.denies r016_checked order

def r017 : Route := ⟨[1216, 1472, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 10],[0, 1, 2, 3, 4, 7, 5, 6, 7, 7, 7]⟩
theorem r017_checked : r017.check = true := by decide +kernel
theorem r017_denies (order : StrictOrder 11 r017.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r017.denies r017_checked order

def r018 : Route := ⟨[1984, 1984, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0],[480, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r018_checked : r018.check = true := by decide +kernel
theorem r018_denies (order : StrictOrder 11 r018.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r018.denies r018_checked order

def r019 : Route := ⟨[1984, 1472, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0],[480, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r019_checked : r019.check = true := by decide +kernel
theorem r019_denies (order : StrictOrder 11 r019.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r019.denies r019_checked order

def r020 : Route := ⟨[1984, 448, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0],[480, 224, 224, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r020_checked : r020.check = true := by decide +kernel
theorem r020_denies (order : StrictOrder 11 r020.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r020.denies r020_checked order

def r021 : Route := ⟨[960, 1472, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8],[0, 1, 2, 3, 4, 5, 5, 6, 7, 5, 5]⟩
theorem r021_checked : r021.check = true := by decide +kernel
theorem r021_denies (order : StrictOrder 11 r021.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r021.denies r021_checked order

def r022 : Route := ⟨[1984, 1472, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0],[480, 480, 224, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r022_checked : r022.check = true := by decide +kernel
theorem r022_denies (order : StrictOrder 11 r022.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r022.denies r022_checked order

def r023 : Route := ⟨[960, 1472, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0],[240, 368, 368, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r023_checked : r023.check = true := by decide +kernel
theorem r023_denies (order : StrictOrder 11 r023.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r023.denies r023_checked order

#print axioms r016_denies
#print axioms r017_denies
#print axioms r018_denies
#print axioms r019_denies
#print axioms r020_denies
#print axioms r021_denies
#print axioms r022_denies
#print axioms r023_denies

end DenseRoutes016To024
end FiniteTopology.R865ElevenRoofFiveDense
