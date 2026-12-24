module

public import FiniteTopologyR865ElevenDenseMixedRetraction

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveDense

open Topology R865ElevenDenseMixedRetraction.DenseOrderMixedRetraction

set_option maxHeartbeats 0
set_option maxRecDepth 36000

namespace DenseRoutes080To088

def r080 : Route := ⟨[1728, 1344, 1408, 2016, 2016, 1536, 0, 0, 0, 0, 0],[352, 416, 448, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r080_checked : r080.check = true := by decide +kernel
theorem r080_denies (order : StrictOrder 11 r080.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r080.denies r080_checked order

def r081 : Route := ⟨[1728, 1856, 1408, 2016, 2016, 1536, 0, 0, 0, 0, 0],[352, 416, 448, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r081_checked : r081.check = true := by decide +kernel
theorem r081_denies (order : StrictOrder 11 r081.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r081.denies r081_checked order

def r082 : Route := ⟨[1856, 1856, 1920, 2016, 2016, 1792, 0, 0, 0, 0, 0],[464, 464, 480, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r082_checked : r082.check = true := by decide +kernel
theorem r082_denies (order : StrictOrder 11 r082.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r082.denies r082_checked order

def r083 : Route := ⟨[1920, 1920, 1920, 2016, 2016, 1920, 0, 0, 0, 0, 0],[480, 480, 480, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r083_checked : r083.check = true := by decide +kernel
theorem r083_denies (order : StrictOrder 11 r083.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r083.denies r083_checked order

def r084 : Route := ⟨[1920, 1920, 1920, 2016, 2016, 1792, 0, 0, 0, 0, 0],[480, 480, 480, 496, 0, 0, 0, 0, 0],[0, 1, 2, 3, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r084_checked : r084.check = true := by decide +kernel
theorem r084_denies (order : StrictOrder 11 r084.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r084.denies r084_checked order

def r085 : Route := ⟨[1920, 1408, 1408, 2016, 2016, 1536, 0, 0, 0, 0, 0],[448, 448, 448, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r085_checked : r085.check = true := by decide +kernel
theorem r085_denies (order : StrictOrder 11 r085.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r085.denies r085_checked order

def r086 : Route := ⟨[1920, 1920, 1408, 2016, 2016, 1536, 0, 0, 0, 0, 0],[448, 448, 448, 480, 480, 0, 0, 0, 0],[0, 1, 2, 3, 4, 6, 7, 8, 10],[0, 1, 2, 3, 4, 8, 5, 6, 7, 8, 8]⟩
theorem r086_checked : r086.check = true := by decide +kernel
theorem r086_denies (order : StrictOrder 11 r086.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r086.denies r086_checked order

def r087 : Route := ⟨[1984, 1984, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0],[496, 496, 496, 496, 0, 0, 0, 0, 0],[0, 1, 2, 4, 6, 7, 8, 9, 10],[0, 1, 2, 3, 3, 3, 4, 5, 6, 7, 8]⟩
theorem r087_checked : r087.check = true := by decide +kernel
theorem r087_denies (order : StrictOrder 11 r087.source) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder order) :=
  r087.denies r087_checked order

#print axioms r080_denies
#print axioms r081_denies
#print axioms r082_denies
#print axioms r083_denies
#print axioms r084_denies
#print axioms r085_denies
#print axioms r086_denies
#print axioms r087_denies

end DenseRoutes080To088
end FiniteTopology.R865ElevenRoofFiveDense
