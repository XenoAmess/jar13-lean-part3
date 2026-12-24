module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0159

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [0, 208, 224, 240, 192, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(1, 4), (2, 5)]
def candidates : List Rows :=
  [[1280, 2000, 2016, 1776, 1728, 1728, 1536, 1536, 0, 0, 0],
   [1280, 2000, 2016, 2032, 1728, 1728, 1536, 1536, 0, 0, 0],
   [1536, 2000, 2016, 1776, 1728, 1728, 1536, 1536, 0, 0, 0],
   [1536, 2000, 2016, 2032, 1728, 1728, 1536, 1536, 0, 0, 0],
   [1792, 2000, 2016, 1776, 1728, 1728, 1536, 1536, 0, 0, 0],
   [1792, 2000, 2016, 2032, 1728, 1728, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0159
