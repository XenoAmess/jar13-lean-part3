module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes144To152

def r144 : Route := ⟨[1920, 1728, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0],[480, 432, 496, 480, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r144_checked : r144.check = true := by decide +kernel
theorem r144_denies (order : StrictOrder 11 r144.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r144.denies r144_checked order

def r145 : Route := ⟨[1792, 1984, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0],[448, 496, 496, 480, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r145_checked : r145.check = true := by decide +kernel
theorem r145_denies (order : StrictOrder 11 r145.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r145.denies r145_checked order

def r146 : Route := ⟨[1920, 1856, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0],[480, 464, 496, 480, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r146_checked : r146.check = true := by decide +kernel
theorem r146_denies (order : StrictOrder 11 r146.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r146.denies r146_checked order

def r147 : Route := ⟨[1984, 1984, 2016, 2016, 2016, 1920, 0, 0, 0, 0, 0],[248, 248, 248, 0, 0, 0, 0, 0],[0, 1, 2, 6, 7, 8, 9, 10],[0, 1, 2, 2, 2, 2, 3, 4, 5, 6, 7]⟩
theorem r147_checked : r147.check = true := by decide +kernel
theorem r147_denies (order : StrictOrder 11 r147.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r147.denies r147_checked order

def r148 : Route := ⟨[1984, 1984, 2016, 2016, 2016, 1792, 0, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8],[0, 1, 2, 3, 4, 7, 5, 6, 7, 7, 7]⟩
theorem r148_checked : r148.check = true := by decide +kernel
theorem r148_denies (order : StrictOrder 11 r148.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r148.denies r148_checked order

def r149 : Route := ⟨[1728, 1984, 2016, 2016, 2016, 1792, 0, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 9],[0, 1, 2, 3, 4, 7, 5, 6, 7, 7, 7]⟩
theorem r149_checked : r149.check = true := by decide +kernel
theorem r149_denies (order : StrictOrder 11 r149.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r149.denies r149_checked order

def r150 : Route := ⟨[1216, 1984, 2016, 2016, 2016, 1792, 0, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 10],[0, 1, 2, 3, 4, 7, 5, 6, 7, 7, 7]⟩
theorem r150_checked : r150.check = true := by decide +kernel
theorem r150_denies (order : StrictOrder 11 r150.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r150.denies r150_checked order

def r151 : Route := ⟨[1472, 1728, 2016, 2016, 2016, 1792, 0, 0, 0, 0, 0],[224, 224, 224, 224, 224, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 10],[0, 1, 2, 3, 4, 7, 5, 6, 7, 7, 7]⟩
theorem r151_checked : r151.check = true := by decide +kernel
theorem r151_denies (order : StrictOrder 11 r151.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r151.denies r151_checked order

#print axioms r144_denies
#print axioms r145_denies
#print axioms r146_denies
#print axioms r147_denies
#print axioms r148_denies
#print axioms r149_denies
#print axioms r150_denies
#print axioms r151_denies

end DenseRoutes144To152
end FiniteTopology.R865ElevenRoofFiveDense
