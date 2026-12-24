module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0218

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [16, 208, 224, 224, 0, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(0, 4), (2, 5), (3, 5)]
def candidates : List Rows :=
  [[1808, 1744, 2016, 2016, 1536, 1728, 1536, 1536, 0, 0, 0],
   [1808, 2000, 2016, 2016, 1280, 1728, 1536, 1536, 0, 0, 0],
   [1808, 2000, 2016, 2016, 1536, 1728, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0218
