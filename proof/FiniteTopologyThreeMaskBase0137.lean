module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0137

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [0, 192, 224, 224, 224, 128, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(5, 7)]
def candidates : List Rows :=
  [[768, 1984, 2016, 2016, 2016, 1920, 1280, 1536, 0, 0, 0],
   [1280, 1728, 2016, 2016, 2016, 1920, 1536, 1536, 0, 0, 0],
   [1280, 1984, 2016, 2016, 2016, 1920, 1536, 1536, 0, 0, 0],
   [1280, 1984, 2016, 2016, 2016, 1920, 1792, 1536, 0, 0, 0],
   [1536, 1984, 2016, 2016, 2016, 1920, 1280, 1536, 0, 0, 0],
   [1536, 1984, 2016, 2016, 2016, 1920, 1536, 1536, 0, 0, 0],
   [1536, 1984, 2016, 2016, 2016, 1920, 1792, 1536, 0, 0, 0],
   [1792, 1728, 2016, 2016, 2016, 1920, 1536, 1536, 0, 0, 0],
   [1792, 1984, 2016, 2016, 2016, 1920, 1280, 1536, 0, 0, 0],
   [1792, 1984, 2016, 2016, 2016, 1920, 1536, 1536, 0, 0, 0],
   [1792, 1984, 2016, 2016, 2016, 1920, 1792, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0137
