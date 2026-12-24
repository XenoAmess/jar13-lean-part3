module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base1001

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [240, 248, 248, 192, 0, 128, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(5, 7)]
def candidates : List Rows :=
  [[2032, 2040, 2040, 1728, 1280, 1920, 1536, 1536, 0, 0, 0],
   [2032, 2040, 2040, 1728, 1792, 1920, 1536, 1536, 0, 0, 0],
   [2032, 2040, 2040, 1984, 768, 1920, 1280, 1536, 0, 0, 0],
   [2032, 2040, 2040, 1984, 1280, 1920, 1536, 1536, 0, 0, 0],
   [2032, 2040, 2040, 1984, 1280, 1920, 1792, 1536, 0, 0, 0],
   [2032, 2040, 2040, 1984, 1536, 1920, 1280, 1536, 0, 0, 0],
   [2032, 2040, 2040, 1984, 1536, 1920, 1536, 1536, 0, 0, 0],
   [2032, 2040, 2040, 1984, 1536, 1920, 1792, 1536, 0, 0, 0],
   [2032, 2040, 2040, 1984, 1792, 1920, 1280, 1536, 0, 0, 0],
   [2032, 2040, 2040, 1984, 1792, 1920, 1536, 1536, 0, 0, 0],
   [2032, 2040, 2040, 1984, 1792, 1920, 1792, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base1001
