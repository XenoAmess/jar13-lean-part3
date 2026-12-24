module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0767

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [192, 248, 248, 0, 128, 128, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(4, 7), (5, 7)]
def candidates : List Rows :=
  [[1728, 2040, 2040, 1280, 1920, 1920, 1536, 1536, 0, 0, 0],
   [1728, 2040, 2040, 1536, 1920, 1920, 1536, 1536, 0, 0, 0],
   [1728, 2040, 2040, 1792, 1920, 1920, 1536, 1536, 0, 0, 0],
   [1984, 2040, 2040, 768, 1920, 1920, 1280, 1536, 0, 0, 0],
   [1984, 2040, 2040, 1280, 1920, 1920, 1536, 1536, 0, 0, 0],
   [1984, 2040, 2040, 1280, 1920, 1920, 1792, 1536, 0, 0, 0],
   [1984, 2040, 2040, 1536, 1920, 1920, 1280, 1536, 0, 0, 0],
   [1984, 2040, 2040, 1536, 1920, 1920, 1536, 1536, 0, 0, 0],
   [1984, 2040, 2040, 1536, 1920, 1920, 1792, 1536, 0, 0, 0],
   [1984, 2040, 2040, 1792, 1920, 1920, 1280, 1536, 0, 0, 0],
   [1984, 2040, 2040, 1792, 1920, 1920, 1536, 1536, 0, 0, 0],
   [1984, 2040, 2040, 1792, 1920, 1920, 1792, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0767
