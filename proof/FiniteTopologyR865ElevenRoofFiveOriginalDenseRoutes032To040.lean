module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes032To040

def r032 : Route := ⟨[1920, 1728, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0],[480, 432, 464, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r032_checked : r032.check = true := by decide +kernel
theorem r032_denies (order : StrictOrder 11 r032.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r032.denies r032_checked order

def r033 : Route := ⟨[1920, 1856, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0],[480, 464, 464, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r033_checked : r033.check = true := by decide +kernel
theorem r033_denies (order : StrictOrder 11 r033.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r033.denies r033_checked order

def r034 : Route := ⟨[1920, 1984, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[480, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r034_checked : r034.check = true := by decide +kernel
theorem r034_denies (order : StrictOrder 11 r034.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r034.denies r034_checked order

def r035 : Route := ⟨[1664, 1984, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[416, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r035_checked : r035.check = true := by decide +kernel
theorem r035_denies (order : StrictOrder 11 r035.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r035.denies r035_checked order

def r036 : Route := ⟨[1152, 1984, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[288, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r036_checked : r036.check = true := by decide +kernel
theorem r036_denies (order : StrictOrder 11 r036.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r036.denies r036_checked order

def r037 : Route := ⟨[1920, 1472, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0],[480, 368, 432, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r037_checked : r037.check = true := by decide +kernel
theorem r037_denies (order : StrictOrder 11 r037.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r037.denies r037_checked order

def r038 : Route := ⟨[1920, 1728, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0],[480, 432, 432, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r038_checked : r038.check = true := by decide +kernel
theorem r038_denies (order : StrictOrder 11 r038.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r038.denies r038_checked order

def r039 : Route := ⟨[1920, 1984, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0],[448, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r039_checked : r039.check = true := by decide +kernel
theorem r039_denies (order : StrictOrder 11 r039.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r039.denies r039_checked order

#print axioms r032_denies
#print axioms r033_denies
#print axioms r034_denies
#print axioms r035_denies
#print axioms r036_denies
#print axioms r037_denies
#print axioms r038_denies
#print axioms r039_denies

end DenseRoutes032To040
end FiniteTopology.R865ElevenRoofFiveDense
