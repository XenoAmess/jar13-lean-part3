module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0168

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [0, 224, 240, 240, 192, 128, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(5, 7)]
def candidates : List Rows :=
  [[768, 2016, 2032, 2032, 1984, 1920, 1280, 1536, 0, 0, 0],
   [1280, 2016, 2032, 2032, 1728, 1920, 1536, 1536, 0, 0, 0],
   [1280, 2016, 2032, 2032, 1984, 1920, 1536, 1536, 0, 0, 0],
   [1280, 2016, 2032, 2032, 1984, 1920, 1792, 1536, 0, 0, 0],
   [1536, 2016, 2032, 2032, 1984, 1920, 1280, 1536, 0, 0, 0],
   [1536, 2016, 2032, 2032, 1984, 1920, 1536, 1536, 0, 0, 0],
   [1536, 2016, 2032, 2032, 1984, 1920, 1792, 1536, 0, 0, 0],
   [1792, 2016, 2032, 2032, 1728, 1920, 1536, 1536, 0, 0, 0],
   [1792, 2016, 2032, 2032, 1984, 1920, 1280, 1536, 0, 0, 0],
   [1792, 2016, 2032, 2032, 1984, 1920, 1536, 1536, 0, 0, 0],
   [1792, 2016, 2032, 2032, 1984, 1920, 1792, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0168
