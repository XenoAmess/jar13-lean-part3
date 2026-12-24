module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0135

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [0, 192, 192, 224, 224, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(3, 5), (4, 5)]
def candidates : List Rows :=
  [[1280, 1728, 1728, 2016, 2016, 1728, 1536, 1536, 0, 0, 0],
   [1280, 1728, 1984, 2016, 2016, 1728, 1536, 1536, 0, 0, 0],
   [1280, 1984, 1728, 2016, 2016, 1728, 1536, 1536, 0, 0, 0],
   [1280, 1984, 1984, 2016, 2016, 1728, 1536, 1536, 0, 0, 0],
   [1536, 1728, 1728, 2016, 2016, 1728, 1536, 1536, 0, 0, 0],
   [1536, 1728, 1984, 2016, 2016, 1728, 1536, 1536, 0, 0, 0],
   [1536, 1984, 1728, 2016, 2016, 1728, 1536, 1536, 0, 0, 0],
   [1536, 1984, 1984, 2016, 2016, 1728, 1536, 1536, 0, 0, 0],
   [1792, 1728, 1728, 2016, 2016, 1728, 1536, 1536, 0, 0, 0],
   [1792, 1728, 1984, 2016, 2016, 1728, 1536, 1536, 0, 0, 0],
   [1792, 1984, 1728, 2016, 2016, 1728, 1536, 1536, 0, 0, 0],
   [1792, 1984, 1984, 2016, 2016, 1728, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0135
