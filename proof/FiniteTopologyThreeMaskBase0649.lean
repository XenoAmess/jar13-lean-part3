module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0649

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [160, 208, 224, 240, 128, 0, 128, 0]
def pairs : List (Fin 8 × Fin 8) := [(4, 7), (6, 7)]
def candidates : List Rows :=
  [[1696, 2000, 2016, 2032, 1920, 1536, 1920, 1536, 0, 0, 0],
   [1952, 2000, 2016, 2032, 1920, 1536, 1920, 1536, 0, 0, 0],
   [1952, 2000, 2016, 2032, 1920, 1792, 1920, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0649
