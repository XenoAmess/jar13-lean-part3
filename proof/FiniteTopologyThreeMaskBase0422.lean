module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0422

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [128, 128, 192, 224, 224, 64, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(0, 7), (1, 7), (5, 6)]
def candidates : List Rows :=
  [[1920, 1920, 1728, 2016, 2016, 1856, 1536, 1536, 0, 0, 0],
   [1920, 1920, 1984, 2016, 2016, 1856, 1280, 1536, 0, 0, 0],
   [1920, 1920, 1984, 2016, 2016, 1856, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0422
