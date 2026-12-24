module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes072To080

def r072 : Route := ⟨[1920, 1920, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0],[448, 448, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r072_checked : r072.check = true := by decide +kernel
theorem r072_denies (order : StrictOrder 11 r072.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r072.denies r072_checked order

def r073 : Route := ⟨[1920, 1920, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0],[448, 448, 224, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r073_checked : r073.check = true := by decide +kernel
theorem r073_denies (order : StrictOrder 11 r073.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r073.denies r073_checked order

def r074 : Route := ⟨[1408, 1408, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0],[448, 448, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r074_checked : r074.check = true := by decide +kernel
theorem r074_denies (order : StrictOrder 11 r074.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r074.denies r074_checked order

def r075 : Route := ⟨[1920, 384, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0],[448, 192, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r075_checked : r075.check = true := by decide +kernel
theorem r075_denies (order : StrictOrder 11 r075.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r075.denies r075_checked order

def r076 : Route := ⟨[896, 1408, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0],[224, 240, 240, 240, 0, 0, 0, 0],[0, 2, 3, 4, 6, 7, 8, 9],[0, 0, 1, 2, 3, 7, 4, 5, 6, 7, 7]⟩
theorem r076_checked : r076.check = true := by decide +kernel
theorem r076_denies (order : StrictOrder 11 r076.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r076.denies r076_checked order

def r077 : Route := ⟨[1792, 1920, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[448, 480, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r077_checked : r077.check = true := by decide +kernel
theorem r077_denies (order : StrictOrder 11 r077.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r077.denies r077_checked order

def r078 : Route := ⟨[1792, 1920, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0],[384, 448, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r078_checked : r078.check = true := by decide +kernel
theorem r078_denies (order : StrictOrder 11 r078.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r078.denies r078_checked order

def r079 : Route := ⟨[1728, 1856, 1920, 2016, 2016, 1536, 0, 0, 0, 0, 0],[352, 416, 448, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r079_checked : r079.check = true := by decide +kernel
theorem r079_denies (order : StrictOrder 11 r079.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r079.denies r079_checked order

#print axioms r072_denies
#print axioms r073_denies
#print axioms r074_denies
#print axioms r075_denies
#print axioms r076_denies
#print axioms r077_denies
#print axioms r078_denies
#print axioms r079_denies

end DenseRoutes072To080
end FiniteTopology.R865ElevenRoofFiveDense
