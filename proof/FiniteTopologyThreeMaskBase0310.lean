module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0310

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [64, 128, 240, 240, 0, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(0, 6), (1, 7)]
def candidates : List Rows :=
  [[1856, 1920, 1776, 1776, 1536, 1728, 1536, 1536, 0, 0, 0],
   [1856, 1920, 1776, 2032, 1536, 1728, 1536, 1536, 0, 0, 0],
   [1856, 1920, 2032, 1776, 1536, 1728, 1536, 1536, 0, 0, 0],
   [1856, 1920, 2032, 2032, 768, 1984, 1280, 1536, 0, 0, 0],
   [1856, 1920, 2032, 2032, 1280, 1728, 1536, 1536, 0, 0, 0],
   [1856, 1920, 2032, 2032, 1280, 1984, 1280, 1536, 0, 0, 0],
   [1856, 1920, 2032, 2032, 1280, 1984, 1536, 1536, 0, 0, 0],
   [1856, 1920, 2032, 2032, 1536, 1728, 1536, 1536, 0, 0, 0],
   [1856, 1920, 2032, 2032, 1536, 1984, 1280, 1536, 0, 0, 0],
   [1856, 1920, 2032, 2032, 1536, 1984, 1536, 1536, 0, 0, 0],
   [1856, 1920, 2032, 2032, 1792, 1728, 1536, 1536, 0, 0, 0],
   [1856, 1920, 2032, 2032, 1792, 1984, 1280, 1536, 0, 0, 0],
   [1856, 1920, 2032, 2032, 1792, 1984, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0310
