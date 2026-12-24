module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0811

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [208, 208, 224, 224, 64, 128, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(4, 6), (5, 7)]
def candidates : List Rows :=
  [[2000, 2000, 2016, 2016, 1856, 1920, 1280, 1536, 0, 0, 0],
   [2000, 2000, 2016, 2016, 1856, 1920, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0811
