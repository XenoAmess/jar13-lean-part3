module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0155

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [0, 208, 224, 240, 128, 128, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(4, 7), (5, 7)]
def candidates : List Rows :=
  [[768, 2000, 2016, 2032, 1920, 1920, 1280, 1536, 0, 0, 0],
   [1280, 2000, 2016, 2032, 1920, 1920, 1536, 1536, 0, 0, 0],
   [1280, 2000, 2016, 2032, 1920, 1920, 1792, 1536, 0, 0, 0],
   [1536, 2000, 2016, 2032, 1920, 1920, 1280, 1536, 0, 0, 0],
   [1536, 2000, 2016, 2032, 1920, 1920, 1536, 1536, 0, 0, 0],
   [1536, 2000, 2016, 2032, 1920, 1920, 1792, 1536, 0, 0, 0],
   [1792, 2000, 2016, 2032, 1920, 1920, 1280, 1536, 0, 0, 0],
   [1792, 2000, 2016, 2032, 1920, 1920, 1536, 1536, 0, 0, 0],
   [1792, 2000, 2016, 2032, 1920, 1920, 1792, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0155
