module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0540

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [136, 240, 248, 0, 0, 128, 128, 0]
def pairs : List (Fin 8 × Fin 8) := [(5, 7), (6, 7)]
def candidates : List Rows :=
  [[1672, 2032, 2040, 1536, 1280, 1920, 1920, 1536, 0, 0, 0],
   [1672, 2032, 2040, 1536, 1536, 1920, 1920, 1536, 0, 0, 0],
   [1672, 2032, 2040, 1536, 1792, 1920, 1920, 1536, 0, 0, 0],
   [1928, 2032, 2040, 768, 1280, 1920, 1920, 1536, 0, 0, 0],
   [1928, 2032, 2040, 1280, 1536, 1920, 1920, 1536, 0, 0, 0],
   [1928, 2032, 2040, 1280, 1792, 1920, 1920, 1536, 0, 0, 0],
   [1928, 2032, 2040, 1536, 1280, 1920, 1920, 1536, 0, 0, 0],
   [1928, 2032, 2040, 1536, 1536, 1920, 1920, 1536, 0, 0, 0],
   [1928, 2032, 2040, 1536, 1792, 1920, 1920, 1536, 0, 0, 0],
   [1928, 2032, 2040, 1792, 1280, 1920, 1920, 1536, 0, 0, 0],
   [1928, 2032, 2040, 1792, 1536, 1920, 1920, 1536, 0, 0, 0],
   [1928, 2032, 2040, 1792, 1792, 1920, 1920, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0540
