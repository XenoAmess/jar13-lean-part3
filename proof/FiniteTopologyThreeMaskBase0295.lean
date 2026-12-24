module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0295

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [64, 128, 128, 192, 192, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(0, 6), (1, 7), (2, 7)]
def candidates : List Rows :=
  [[1856, 1920, 1920, 1728, 1728, 1728, 1536, 1536, 0, 0, 0],
   [1856, 1920, 1920, 1728, 1728, 1984, 1536, 1536, 0, 0, 0],
   [1856, 1920, 1920, 1728, 1984, 1728, 1536, 1536, 0, 0, 0],
   [1856, 1920, 1920, 1728, 1984, 1984, 1536, 1536, 0, 0, 0],
   [1856, 1920, 1920, 1984, 1728, 1728, 1536, 1536, 0, 0, 0],
   [1856, 1920, 1920, 1984, 1728, 1984, 1536, 1536, 0, 0, 0],
   [1856, 1920, 1920, 1984, 1984, 1728, 1536, 1536, 0, 0, 0],
   [1856, 1920, 1920, 1984, 1984, 1984, 1280, 1536, 0, 0, 0],
   [1856, 1920, 1920, 1984, 1984, 1984, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0295
