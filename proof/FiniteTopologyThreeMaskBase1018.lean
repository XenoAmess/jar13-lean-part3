module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base1018

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [240, 248, 248, 224, 192, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(3, 5)]
def candidates : List Rows :=
  [[2032, 2040, 2040, 2016, 1728, 1728, 1536, 1536, 0, 0, 0],
   [2032, 2040, 2040, 2016, 1984, 1728, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base1018
