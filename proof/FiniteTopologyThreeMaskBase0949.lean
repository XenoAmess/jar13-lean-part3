module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0949

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [232, 240, 248, 0, 192, 128, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(5, 7)]
def candidates : List Rows :=
  [[2024, 2032, 2040, 768, 1984, 1920, 1280, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1280, 1728, 1920, 1536, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1280, 1984, 1920, 1536, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1280, 1984, 1920, 1792, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1536, 1984, 1920, 1280, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1536, 1984, 1920, 1536, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1536, 1984, 1920, 1792, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1792, 1728, 1920, 1536, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1792, 1984, 1920, 1280, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1792, 1984, 1920, 1536, 1536, 0, 0, 0],
   [2024, 2032, 2040, 1792, 1984, 1920, 1792, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0949
