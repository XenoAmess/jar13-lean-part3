module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes136To144

def r136 : Route := ⟨[1984, 1472, 448, 1952, 1952, 1536, 0, 0, 0, 0, 0],[480, 480, 224, 448, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r136_checked : r136.check = true := by decide +kernel
theorem r136_denies (order : StrictOrder 11 r136.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r136.denies r136_checked order

def r137 : Route := ⟨[1984, 1984, 448, 1952, 1952, 1536, 0, 0, 0, 0, 0],[480, 480, 224, 448, 448, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 9],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r137_checked : r137.check = true := by decide +kernel
theorem r137_denies (order : StrictOrder 11 r137.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r137.denies r137_checked order

def r138 : Route := ⟨[1856, 1984, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0],[464, 496, 496, 480, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r138_checked : r138.check = true := by decide +kernel
theorem r138_denies (order : StrictOrder 11 r138.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r138.denies r138_checked order

def r139 : Route := ⟨[1600, 1984, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0],[400, 496, 496, 480, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r139_checked : r139.check = true := by decide +kernel
theorem r139_denies (order : StrictOrder 11 r139.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r139.denies r139_checked order

def r140 : Route := ⟨[1856, 1728, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0],[464, 432, 496, 480, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r140_checked : r140.check = true := by decide +kernel
theorem r140_denies (order : StrictOrder 11 r140.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r140.denies r140_checked order

def r141 : Route := ⟨[1856, 1856, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0],[464, 464, 496, 480, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r141_checked : r141.check = true := by decide +kernel
theorem r141_denies (order : StrictOrder 11 r141.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r141.denies r141_checked order

def r142 : Route := ⟨[1920, 1984, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0],[480, 496, 496, 480, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r142_checked : r142.check = true := by decide +kernel
theorem r142_denies (order : StrictOrder 11 r142.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r142.denies r142_checked order

def r143 : Route := ⟨[1664, 1984, 1984, 1952, 1952, 1792, 0, 0, 0, 0, 0],[416, 496, 496, 480, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r143_checked : r143.check = true := by decide +kernel
theorem r143_denies (order : StrictOrder 11 r143.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r143.denies r143_checked order

#print axioms r136_denies
#print axioms r137_denies
#print axioms r138_denies
#print axioms r139_denies
#print axioms r140_denies
#print axioms r141_denies
#print axioms r142_denies
#print axioms r143_denies

end DenseRoutes136To144
end FiniteTopology.R865ElevenRoofFiveDense
