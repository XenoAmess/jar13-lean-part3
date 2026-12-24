module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0076

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [0, 64, 240, 240, 128, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(1, 6), (4, 7)]
def candidates : List Rows :=
  [[768, 1856, 2032, 2032, 1920, 1984, 1280, 1536, 0, 0, 0],
   [1280, 1856, 2032, 2032, 1920, 1728, 1536, 1536, 0, 0, 0],
   [1280, 1856, 2032, 2032, 1920, 1984, 1280, 1536, 0, 0, 0],
   [1280, 1856, 2032, 2032, 1920, 1984, 1536, 1536, 0, 0, 0],
   [1536, 1856, 2032, 2032, 1920, 1728, 1536, 1536, 0, 0, 0],
   [1536, 1856, 2032, 2032, 1920, 1984, 1280, 1536, 0, 0, 0],
   [1536, 1856, 2032, 2032, 1920, 1984, 1536, 1536, 0, 0, 0],
   [1792, 1856, 2032, 2032, 1920, 1728, 1536, 1536, 0, 0, 0],
   [1792, 1856, 2032, 2032, 1920, 1984, 1280, 1536, 0, 0, 0],
   [1792, 1856, 2032, 2032, 1920, 1984, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0076
