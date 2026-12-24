module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0398

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [128, 96, 240, 240, 128, 0, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(0, 7), (4, 7)]
def candidates : List Rows :=
  [[1920, 1632, 2032, 2032, 1920, 1536, 1536, 1536, 0, 0, 0],
   [1920, 1888, 2032, 2032, 1920, 768, 1280, 1536, 0, 0, 0],
   [1920, 1888, 2032, 2032, 1920, 1280, 1280, 1536, 0, 0, 0],
   [1920, 1888, 2032, 2032, 1920, 1280, 1536, 1536, 0, 0, 0],
   [1920, 1888, 2032, 2032, 1920, 1280, 1792, 1536, 0, 0, 0],
   [1920, 1888, 2032, 2032, 1920, 1536, 1280, 1536, 0, 0, 0],
   [1920, 1888, 2032, 2032, 1920, 1536, 1536, 1536, 0, 0, 0],
   [1920, 1888, 2032, 2032, 1920, 1536, 1792, 1536, 0, 0, 0],
   [1920, 1888, 2032, 2032, 1920, 1792, 1280, 1536, 0, 0, 0],
   [1920, 1888, 2032, 2032, 1920, 1792, 1536, 1536, 0, 0, 0],
   [1920, 1888, 2032, 2032, 1920, 1792, 1792, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0398
