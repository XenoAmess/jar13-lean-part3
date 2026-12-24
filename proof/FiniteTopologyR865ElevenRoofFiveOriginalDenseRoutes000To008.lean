module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes000To008

def r000 : Route := ⟨[1984, 1984, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0],[496, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r000_checked : r000.check = true := by decide +kernel
theorem r000_denies (order : StrictOrder 11 r000.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r000.denies r000_checked order

def r001 : Route := ⟨[1856, 1984, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0],[464, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r001_checked : r001.check = true := by decide +kernel
theorem r001_denies (order : StrictOrder 11 r001.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r001.denies r001_checked order

def r002 : Route := ⟨[1600, 1984, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0],[400, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r002_checked : r002.check = true := by decide +kernel
theorem r002_denies (order : StrictOrder 11 r002.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r002.denies r002_checked order

def r003 : Route := ⟨[1088, 1984, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0],[272, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r003_checked : r003.check = true := by decide +kernel
theorem r003_denies (order : StrictOrder 11 r003.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r003.denies r003_checked order

def r004 : Route := ⟨[1728, 1856, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0],[432, 464, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r004_checked : r004.check = true := by decide +kernel
theorem r004_denies (order : StrictOrder 11 r004.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r004.denies r004_checked order

def r005 : Route := ⟨[1856, 1856, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0],[464, 464, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r005_checked : r005.check = true := by decide +kernel
theorem r005_denies (order : StrictOrder 11 r005.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r005.denies r005_checked order

def r006 : Route := ⟨[1472, 1728, 1856, 2016, 2016, 1920, 0, 0, 0, 0, 0],[368, 432, 464, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r006_checked : r006.check = true := by decide +kernel
theorem r006_denies (order : StrictOrder 11 r006.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r006.denies r006_checked order

def r007 : Route := ⟨[1984, 1984, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[496, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r007_checked : r007.check = true := by decide +kernel
theorem r007_denies (order : StrictOrder 11 r007.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r007.denies r007_checked order

#print axioms r000_denies
#print axioms r001_denies
#print axioms r002_denies
#print axioms r003_denies
#print axioms r004_denies
#print axioms r005_denies
#print axioms r006_denies
#print axioms r007_denies

end DenseRoutes000To008
end FiniteTopology.R865ElevenRoofFiveDense
