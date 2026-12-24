module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0379

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [96, 160, 208, 240, 192, 0, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(2, 4)]
def candidates : List Rows :=
  [[1632, 1696, 2000, 2032, 1728, 1536, 1536, 1536, 0, 0, 0],
   [1632, 1952, 2000, 1776, 1728, 1536, 1536, 1536, 0, 0, 0],
   [1632, 1952, 2000, 2032, 1728, 1536, 1536, 1536, 0, 0, 0],
   [1888, 1696, 2000, 1776, 1728, 1536, 1536, 1536, 0, 0, 0],
   [1888, 1696, 2000, 2032, 1728, 1536, 1536, 1536, 0, 0, 0],
   [1888, 1952, 2000, 1776, 1728, 1536, 1536, 1536, 0, 0, 0],
   [1888, 1952, 2000, 2032, 1728, 1280, 1536, 1536, 0, 0, 0],
   [1888, 1952, 2000, 2032, 1728, 1536, 1536, 1536, 0, 0, 0],
   [1888, 1952, 2000, 2032, 1728, 1792, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0379
