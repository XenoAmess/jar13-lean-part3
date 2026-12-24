module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0157

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [0, 208, 224, 240, 128, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(2, 5), (4, 7)]
def candidates : List Rows :=
  [[1280, 2000, 2016, 2032, 1920, 1728, 1536, 1536, 0, 0, 0],
   [1536, 2000, 2016, 2032, 1920, 1728, 1536, 1536, 0, 0, 0],
   [1792, 2000, 2016, 2032, 1920, 1728, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0157
