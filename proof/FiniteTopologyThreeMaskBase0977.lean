module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0977

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [232, 240, 248, 192, 192, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := []
def candidates : List Rows :=
  [[1768, 2032, 2040, 1728, 1728, 1728, 1536, 1536, 0, 0, 0],
   [2024, 1776, 2040, 1728, 1728, 1728, 1536, 1536, 0, 0, 0],
   [2024, 2032, 1784, 1728, 1728, 1728, 1536, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1728, 1728, 1728, 1536, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1728, 1984, 1728, 1536, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1728, 1984, 1984, 1536, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1984, 1728, 1728, 1536, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1984, 1728, 1984, 1536, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1984, 1984, 1728, 1536, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1984, 1984, 1984, 1536, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1984, 1984, 1984, 1792, 1792, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0977
