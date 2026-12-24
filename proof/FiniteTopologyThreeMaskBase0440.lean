module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0440

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [128, 144, 224, 240, 0, 128, 128, 0]
def pairs : List (Fin 8 × Fin 8) := [(0, 7), (5, 7), (6, 7)]
def candidates : List Rows :=
  [[1920, 1680, 2016, 2032, 1536, 1920, 1920, 1536, 0, 0, 0],
   [1920, 1936, 2016, 2032, 1536, 1920, 1920, 1536, 0, 0, 0],
   [1920, 1936, 2016, 2032, 1792, 1920, 1920, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0440
