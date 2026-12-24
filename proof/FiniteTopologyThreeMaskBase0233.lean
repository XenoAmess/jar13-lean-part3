module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0233

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [32, 64, 128, 160, 192, 0, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(0, 5), (1, 6), (2, 7)]
def candidates : List Rows :=
  [[1824, 1856, 1920, 1696, 1728, 1536, 1536, 1536, 0, 0, 0],
   [1824, 1856, 1920, 1696, 1984, 1536, 1280, 1536, 0, 0, 0],
   [1824, 1856, 1920, 1696, 1984, 1536, 1536, 1536, 0, 0, 0],
   [1824, 1856, 1920, 1952, 1728, 1280, 1536, 1536, 0, 0, 0],
   [1824, 1856, 1920, 1952, 1728, 1536, 1536, 1536, 0, 0, 0],
   [1824, 1856, 1920, 1952, 1984, 768, 1280, 1536, 0, 0, 0],
   [1824, 1856, 1920, 1952, 1984, 1280, 1280, 1536, 0, 0, 0],
   [1824, 1856, 1920, 1952, 1984, 1280, 1536, 1536, 0, 0, 0],
   [1824, 1856, 1920, 1952, 1984, 1536, 1280, 1536, 0, 0, 0],
   [1824, 1856, 1920, 1952, 1984, 1536, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0233
