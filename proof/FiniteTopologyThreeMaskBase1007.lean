module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base1007

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [240, 248, 248, 192, 128, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(4, 7)]
def candidates : List Rows :=
  [[2032, 2040, 2040, 1728, 1920, 1984, 1536, 1536, 0, 0, 0],
   [2032, 2040, 2040, 1984, 1920, 1728, 1536, 1536, 0, 0, 0],
   [2032, 2040, 2040, 1984, 1920, 1984, 1536, 1536, 0, 0, 0],
   [2032, 2040, 2040, 1984, 1920, 1984, 1792, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base1007
