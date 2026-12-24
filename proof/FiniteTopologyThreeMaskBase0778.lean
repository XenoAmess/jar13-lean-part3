module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0778

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [192, 248, 248, 128, 192, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(3, 7)]
def candidates : List Rows :=
  [[1728, 2040, 2040, 1920, 1728, 1984, 1536, 1536, 0, 0, 0],
   [1728, 2040, 2040, 1920, 1984, 1728, 1536, 1536, 0, 0, 0],
   [1728, 2040, 2040, 1920, 1984, 1984, 1536, 1536, 0, 0, 0],
   [1984, 2040, 2040, 1920, 1728, 1728, 1536, 1536, 0, 0, 0],
   [1984, 2040, 2040, 1920, 1728, 1984, 1536, 1536, 0, 0, 0],
   [1984, 2040, 2040, 1920, 1984, 1728, 1536, 1536, 0, 0, 0],
   [1984, 2040, 2040, 1920, 1984, 1984, 1536, 1536, 0, 0, 0],
   [1984, 2040, 2040, 1920, 1984, 1984, 1792, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0778
