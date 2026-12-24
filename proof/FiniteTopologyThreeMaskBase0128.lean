module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0128

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [0, 176, 208, 224, 0, 128, 128, 0]
def pairs : List (Fin 8 × Fin 8) := [(5, 7), (6, 7)]
def candidates : List Rows :=
  [[768, 1968, 2000, 2016, 1280, 1920, 1920, 1536, 0, 0, 0],
   [1280, 1968, 2000, 2016, 1536, 1920, 1920, 1536, 0, 0, 0],
   [1280, 1968, 2000, 2016, 1792, 1920, 1920, 1536, 0, 0, 0],
   [1536, 1968, 2000, 2016, 1280, 1920, 1920, 1536, 0, 0, 0],
   [1536, 1968, 2000, 2016, 1536, 1920, 1920, 1536, 0, 0, 0],
   [1536, 1968, 2000, 2016, 1792, 1920, 1920, 1536, 0, 0, 0],
   [1792, 1968, 2000, 2016, 1280, 1920, 1920, 1536, 0, 0, 0],
   [1792, 1968, 2000, 2016, 1536, 1920, 1920, 1536, 0, 0, 0],
   [1792, 1968, 2000, 2016, 1792, 1920, 1920, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0128
