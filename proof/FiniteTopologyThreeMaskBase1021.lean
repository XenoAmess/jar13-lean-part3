module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base1021

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [240, 248, 248, 240, 0, 0, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(1, 3), (2, 3)]
def candidates : List Rows :=
  [[1776, 2040, 2040, 1776, 1536, 1536, 1536, 1536, 0, 0, 0],
   [2032, 2040, 2040, 1776, 1536, 1536, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base1021
