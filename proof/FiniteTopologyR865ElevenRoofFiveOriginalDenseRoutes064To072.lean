module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes064To072

def r064 : Route := ⟨[1344, 1408, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0],[416, 448, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r064_checked : r064.check = true := by decide +kernel
theorem r064_denies (order : StrictOrder 11 r064.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r064.denies r064_checked order

def r065 : Route := ⟨[832, 1408, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0],[208, 240, 240, 240, 0, 0, 0, 0],[0, 2, 3, 4, 6, 7, 8, 9],[0, 1, 1, 2, 3, 7, 4, 5, 6, 7, 7]⟩
theorem r065_checked : r065.check = true := by decide +kernel
theorem r065_denies (order : StrictOrder 11 r065.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r065.denies r065_checked order

def r066 : Route := ⟨[1600, 1920, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0],[288, 448, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r066_checked : r066.check = true := by decide +kernel
theorem r066_denies (order : StrictOrder 11 r066.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r066.denies r066_checked order

def r067 : Route := ⟨[1920, 1920, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0],[480, 480, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r067_checked : r067.check = true := by decide +kernel
theorem r067_denies (order : StrictOrder 11 r067.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r067.denies r067_checked order

def r068 : Route := ⟨[1792, 1920, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0],[448, 480, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r068_checked : r068.check = true := by decide +kernel
theorem r068_denies (order : StrictOrder 11 r068.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r068.denies r068_checked order

def r069 : Route := ⟨[1920, 1920, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0],[480, 480, 464, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r069_checked : r069.check = true := by decide +kernel
theorem r069_denies (order : StrictOrder 11 r069.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r069.denies r069_checked order

def r070 : Route := ⟨[1920, 1920, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[480, 480, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r070_checked : r070.check = true := by decide +kernel
theorem r070_denies (order : StrictOrder 11 r070.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r070.denies r070_checked order

def r071 : Route := ⟨[1920, 1920, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0],[480, 480, 432, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r071_checked : r071.check = true := by decide +kernel
theorem r071_denies (order : StrictOrder 11 r071.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r071.denies r071_checked order

#print axioms r064_denies
#print axioms r065_denies
#print axioms r066_denies
#print axioms r067_denies
#print axioms r068_denies
#print axioms r069_denies
#print axioms r070_denies
#print axioms r071_denies

end DenseRoutes064To072
end FiniteTopology.R865ElevenRoofFiveDense
