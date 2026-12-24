module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0876

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [224, 216, 248, 128, 128, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(0, 5), (3, 7), (4, 7)]
def candidates : List Rows :=
  [[2016, 2008, 2040, 1920, 1920, 1728, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0876
