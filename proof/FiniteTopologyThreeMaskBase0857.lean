module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0857

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [216, 232, 240, 0, 128, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(4, 7)]
def candidates : List Rows :=
  [[2008, 2024, 2032, 768, 1920, 1984, 1280, 1536, 0, 0, 0],
   [2008, 2024, 2032, 1280, 1920, 1728, 1536, 1536, 0, 0, 0],
   [2008, 2024, 2032, 1280, 1920, 1984, 1536, 1536, 0, 0, 0],
   [2008, 2024, 2032, 1280, 1920, 1984, 1792, 1536, 0, 0, 0],
   [2008, 2024, 2032, 1536, 1920, 1728, 1536, 1536, 0, 0, 0],
   [2008, 2024, 2032, 1536, 1920, 1984, 1280, 1536, 0, 0, 0],
   [2008, 2024, 2032, 1536, 1920, 1984, 1536, 1536, 0, 0, 0],
   [2008, 2024, 2032, 1536, 1920, 1984, 1792, 1536, 0, 0, 0],
   [2008, 2024, 2032, 1792, 1920, 1728, 1536, 1536, 0, 0, 0],
   [2008, 2024, 2032, 1792, 1920, 1984, 1280, 1536, 0, 0, 0],
   [2008, 2024, 2032, 1792, 1920, 1984, 1536, 1536, 0, 0, 0],
   [2008, 2024, 2032, 1792, 1920, 1984, 1792, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0857
