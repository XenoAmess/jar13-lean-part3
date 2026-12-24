module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes008To016

def r008 : Route := ⟨[1728, 1984, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[432, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r008_checked : r008.check = true := by decide +kernel
theorem r008_denies (order : StrictOrder 11 r008.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r008.denies r008_checked order

def r009 : Route := ⟨[1216, 1984, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[304, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r009_checked : r009.check = true := by decide +kernel
theorem r009_denies (order : StrictOrder 11 r009.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r009.denies r009_checked order

def r010 : Route := ⟨[192, 1984, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[48, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r010_checked : r010.check = true := by decide +kernel
theorem r010_denies (order : StrictOrder 11 r010.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r010.denies r010_checked order

def r011 : Route := ⟨[1472, 1728, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[368, 432, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r011_checked : r011.check = true := by decide +kernel
theorem r011_denies (order : StrictOrder 11 r011.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r011.denies r011_checked order

def r012 : Route := ⟨[448, 1728, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[112, 432, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r012_checked : r012.check = true := by decide +kernel
theorem r012_denies (order : StrictOrder 11 r012.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r012.denies r012_checked order

def r013 : Route := ⟨[1728, 1728, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[432, 432, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r013_checked : r013.check = true := by decide +kernel
theorem r013_denies (order : StrictOrder 11 r013.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r013.denies r013_checked order

def r014 : Route := ⟨[1216, 1216, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 10],[0, 1, 2, 3, 4, 7, 5, 6, 7, 7, 7]⟩
theorem r014_checked : r014.check = true := by decide +kernel
theorem r014_denies (order : StrictOrder 11 r014.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r014.denies r014_checked order

def r015 : Route := ⟨[960, 1472, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0],[240, 368, 432, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r015_checked : r015.check = true := by decide +kernel
theorem r015_denies (order : StrictOrder 11 r015.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r015.denies r015_checked order

#print axioms r008_denies
#print axioms r009_denies
#print axioms r010_denies
#print axioms r011_denies
#print axioms r012_denies
#print axioms r013_denies
#print axioms r014_denies
#print axioms r015_denies

end DenseRoutes008To016
end FiniteTopology.R865ElevenRoofFiveDense
