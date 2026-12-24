module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes048To056

def r048 : Route := ⟨[1792, 1984, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[448, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r048_checked : r048.check = true := by decide +kernel
theorem r048_denies (order : StrictOrder 11 r048.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r048.denies r048_checked order

def r049 : Route := ⟨[1536, 1984, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[384, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r049_checked : r049.check = true := by decide +kernel
theorem r049_denies (order : StrictOrder 11 r049.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r049.denies r049_checked order

def r050 : Route := ⟨[1792, 1728, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0],[448, 432, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r050_checked : r050.check = true := by decide +kernel
theorem r050_denies (order : StrictOrder 11 r050.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r050.denies r050_checked order

def r051 : Route := ⟨[1792, 1984, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0],[384, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r051_checked : r051.check = true := by decide +kernel
theorem r051_denies (order : StrictOrder 11 r051.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r051.denies r051_checked order

def r052 : Route := ⟨[1792, 1472, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0],[384, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r052_checked : r052.check = true := by decide +kernel
theorem r052_denies (order : StrictOrder 11 r052.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r052.denies r052_checked order

def r053 : Route := ⟨[768, 1472, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0],[240, 240, 240, 240, 0, 0, 0, 0],[1, 2, 3, 4, 6, 7, 8, 10],[0, 0, 1, 2, 3, 7, 4, 5, 6, 7, 7]⟩
theorem r053_checked : r053.check = true := by decide +kernel
theorem r053_denies (order : StrictOrder 11 r053.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r053.denies r053_checked order

def r054 : Route := ⟨[1792, 1984, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0],[384, 480, 224, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r054_checked : r054.check = true := by decide +kernel
theorem r054_denies (order : StrictOrder 11 r054.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r054.denies r054_checked order

def r055 : Route := ⟨[1280, 1984, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0],[384, 480, 480, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r055_checked : r055.check = true := by decide +kernel
theorem r055_denies (order : StrictOrder 11 r055.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r055.denies r055_checked order

#print axioms r048_denies
#print axioms r049_denies
#print axioms r050_denies
#print axioms r051_denies
#print axioms r052_denies
#print axioms r053_denies
#print axioms r054_denies
#print axioms r055_denies

end DenseRoutes048To056
end FiniteTopology.R865ElevenRoofFiveDense
