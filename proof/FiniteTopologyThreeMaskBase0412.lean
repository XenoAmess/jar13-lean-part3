module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0412

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [128, 128, 128, 224, 224, 0, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(0, 7), (1, 7), (2, 7)]
def candidates : List Rows :=
  [[1920, 1920, 1920, 1760, 1760, 1536, 1536, 1536, 0, 0, 0],
   [1920, 1920, 1920, 1760, 2016, 1536, 1536, 1536, 0, 0, 0],
   [1920, 1920, 1920, 2016, 1760, 1536, 1536, 1536, 0, 0, 0],
   [1920, 1920, 1920, 2016, 2016, 768, 1280, 1536, 0, 0, 0],
   [1920, 1920, 1920, 2016, 2016, 1280, 1536, 1536, 0, 0, 0],
   [1920, 1920, 1920, 2016, 2016, 1280, 1792, 1536, 0, 0, 0],
   [1920, 1920, 1920, 2016, 2016, 1536, 1280, 1536, 0, 0, 0],
   [1920, 1920, 1920, 2016, 2016, 1536, 1536, 1536, 0, 0, 0],
   [1920, 1920, 1920, 2016, 2016, 1536, 1792, 1536, 0, 0, 0],
   [1920, 1920, 1920, 2016, 2016, 1792, 1280, 1536, 0, 0, 0],
   [1920, 1920, 1920, 2016, 2016, 1792, 1536, 1536, 0, 0, 0],
   [1920, 1920, 1920, 2016, 2016, 1792, 1792, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0412
