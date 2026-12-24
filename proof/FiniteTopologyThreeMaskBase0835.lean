module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0835

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [208, 224, 240, 240, 0, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(1, 5)]
def candidates : List Rows :=
  [[1744, 2016, 1776, 2032, 1536, 1728, 1536, 1536, 0, 0, 0],
   [1744, 2016, 2032, 1776, 1536, 1728, 1536, 1536, 0, 0, 0],
   [1744, 2016, 2032, 2032, 1536, 1728, 1536, 1536, 0, 0, 0],
   [2000, 2016, 1776, 1776, 1536, 1728, 1536, 1536, 0, 0, 0],
   [2000, 2016, 1776, 2032, 1536, 1728, 1536, 1536, 0, 0, 0],
   [2000, 2016, 2032, 1776, 1536, 1728, 1536, 1536, 0, 0, 0],
   [2000, 2016, 2032, 2032, 1280, 1728, 1536, 1536, 0, 0, 0],
   [2000, 2016, 2032, 2032, 1536, 1728, 1536, 1536, 0, 0, 0],
   [2000, 2016, 2032, 2032, 1792, 1728, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0835
