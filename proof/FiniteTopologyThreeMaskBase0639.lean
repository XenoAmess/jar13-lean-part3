module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0639

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [160, 192, 240, 240, 224, 0, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(2, 4), (3, 4)]
def candidates : List Rows :=
  [[1696, 1728, 2032, 2032, 1760, 1536, 1536, 1536, 0, 0, 0],
   [1696, 1984, 2032, 2032, 1760, 1536, 1536, 1536, 0, 0, 0],
   [1952, 1728, 2032, 2032, 1760, 1536, 1536, 1536, 0, 0, 0],
   [1952, 1984, 2032, 2032, 1760, 1536, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0639
