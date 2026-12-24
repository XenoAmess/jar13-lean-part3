module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes024To032

def r024 : Route := ⟨[1984, 1984, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0],[480, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r024_checked : r024.check = true := by decide +kernel
theorem r024_denies (order : StrictOrder 11 r024.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r024.denies r024_checked order

def r025 : Route := ⟨[1984, 1984, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0],[480, 480, 224, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r025_checked : r025.check = true := by decide +kernel
theorem r025_denies (order : StrictOrder 11 r025.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r025.denies r025_checked order

def r026 : Route := ⟨[1984, 960, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0],[496, 240, 368, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r026_checked : r026.check = true := by decide +kernel
theorem r026_denies (order : StrictOrder 11 r026.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r026.denies r026_checked order

def r027 : Route := ⟨[1920, 1984, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0],[480, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r027_checked : r027.check = true := by decide +kernel
theorem r027_denies (order : StrictOrder 11 r027.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r027.denies r027_checked order

def r028 : Route := ⟨[1792, 1984, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0],[448, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r028_checked : r028.check = true := by decide +kernel
theorem r028_denies (order : StrictOrder 11 r028.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r028.denies r028_checked order

def r029 : Route := ⟨[1536, 1984, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0],[384, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r029_checked : r029.check = true := by decide +kernel
theorem r029_denies (order : StrictOrder 11 r029.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r029.denies r029_checked order

def r030 : Route := ⟨[1920, 1856, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0],[480, 464, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r030_checked : r030.check = true := by decide +kernel
theorem r030_denies (order : StrictOrder 11 r030.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r030.denies r030_checked order

def r031 : Route := ⟨[1792, 1856, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0],[448, 464, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r031_checked : r031.check = true := by decide +kernel
theorem r031_denies (order : StrictOrder 11 r031.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r031.denies r031_checked order

#print axioms r024_denies
#print axioms r025_denies
#print axioms r026_denies
#print axioms r027_denies
#print axioms r028_denies
#print axioms r029_denies
#print axioms r030_denies
#print axioms r031_denies

end DenseRoutes024To032
end FiniteTopology.R865ElevenRoofFiveDense
