module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0316

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [64, 144, 224, 240, 0, 128, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(0, 6), (5, 7)]
def candidates : List Rows :=
  [[1856, 1680, 2016, 2032, 1536, 1920, 1280, 1536, 0, 0, 0],
   [1856, 1680, 2016, 2032, 1536, 1920, 1536, 1536, 0, 0, 0],
   [1856, 1936, 2016, 2032, 768, 1920, 1280, 1536, 0, 0, 0],
   [1856, 1936, 2016, 2032, 1280, 1920, 1280, 1536, 0, 0, 0],
   [1856, 1936, 2016, 2032, 1280, 1920, 1536, 1536, 0, 0, 0],
   [1856, 1936, 2016, 2032, 1536, 1920, 1280, 1536, 0, 0, 0],
   [1856, 1936, 2016, 2032, 1536, 1920, 1536, 1536, 0, 0, 0],
   [1856, 1936, 2016, 2032, 1792, 1920, 1280, 1536, 0, 0, 0],
   [1856, 1936, 2016, 2032, 1792, 1920, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0316
