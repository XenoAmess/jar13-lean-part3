module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0567

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [144, 192, 224, 240, 0, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(2, 5)]
def candidates : List Rows :=
  [[1680, 1728, 2016, 2032, 1536, 1728, 1536, 1536, 0, 0, 0],
   [1680, 1984, 2016, 1776, 1536, 1728, 1536, 1536, 0, 0, 0],
   [1680, 1984, 2016, 2032, 1536, 1728, 1536, 1536, 0, 0, 0],
   [1936, 1728, 2016, 1776, 1536, 1728, 1536, 1536, 0, 0, 0],
   [1936, 1728, 2016, 2032, 1280, 1728, 1536, 1536, 0, 0, 0],
   [1936, 1728, 2016, 2032, 1536, 1728, 1536, 1536, 0, 0, 0],
   [1936, 1728, 2016, 2032, 1792, 1728, 1536, 1536, 0, 0, 0],
   [1936, 1984, 2016, 1776, 1536, 1728, 1536, 1536, 0, 0, 0],
   [1936, 1984, 2016, 2032, 1280, 1728, 1536, 1536, 0, 0, 0],
   [1936, 1984, 2016, 2032, 1536, 1728, 1536, 1536, 0, 0, 0],
   [1936, 1984, 2016, 2032, 1792, 1728, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0567
