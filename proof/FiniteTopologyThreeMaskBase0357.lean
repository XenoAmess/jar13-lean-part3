module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0357

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [72, 240, 248, 0, 128, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(4, 7)]
def candidates : List Rows :=
  [[1608, 2032, 2040, 1536, 1920, 1984, 1536, 1536, 0, 0, 0],
   [1864, 2032, 2040, 768, 1920, 1984, 1280, 1536, 0, 0, 0],
   [1864, 2032, 2040, 1280, 1920, 1728, 1536, 1536, 0, 0, 0],
   [1864, 2032, 2040, 1280, 1920, 1984, 1280, 1536, 0, 0, 0],
   [1864, 2032, 2040, 1280, 1920, 1984, 1536, 1536, 0, 0, 0],
   [1864, 2032, 2040, 1280, 1920, 1984, 1792, 1536, 0, 0, 0],
   [1864, 2032, 2040, 1536, 1920, 1728, 1536, 1536, 0, 0, 0],
   [1864, 2032, 2040, 1536, 1920, 1984, 1280, 1536, 0, 0, 0],
   [1864, 2032, 2040, 1536, 1920, 1984, 1536, 1536, 0, 0, 0],
   [1864, 2032, 2040, 1536, 1920, 1984, 1792, 1536, 0, 0, 0],
   [1864, 2032, 2040, 1792, 1920, 1728, 1536, 1536, 0, 0, 0],
   [1864, 2032, 2040, 1792, 1920, 1984, 1280, 1536, 0, 0, 0],
   [1864, 2032, 2040, 1792, 1920, 1984, 1536, 1536, 0, 0, 0],
   [1864, 2032, 2040, 1792, 1920, 1984, 1792, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0357
