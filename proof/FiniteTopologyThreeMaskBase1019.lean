module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base1019

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [240, 248, 248, 224, 224, 0, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(0, 4)]
def candidates : List Rows :=
  [[2032, 1784, 2040, 1760, 1760, 1536, 1536, 1536, 0, 0, 0],
   [2032, 2040, 1784, 1760, 1760, 1536, 1536, 1536, 0, 0, 0],
   [2032, 2040, 2040, 1760, 1760, 1536, 1536, 1536, 0, 0, 0],
   [2032, 2040, 2040, 2016, 1760, 1536, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base1019
