module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0978

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [232, 240, 248, 192, 224, 0, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(1, 4)]
def candidates : List Rows :=
  [[1768, 2032, 2040, 1728, 1760, 1536, 1536, 1536, 0, 0, 0],
   [2024, 2032, 1784, 1728, 1760, 1536, 1536, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1728, 1760, 1536, 1536, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1984, 1760, 1536, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0978
