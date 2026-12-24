module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0266

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [32, 248, 248, 192, 224, 0, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(0, 5)]
def candidates : List Rows :=
  [[1824, 1784, 2040, 1728, 1760, 1536, 1536, 1536, 0, 0, 0],
   [1824, 2040, 1784, 1728, 1760, 1536, 1536, 1536, 0, 0, 0],
   [1824, 2040, 2040, 1728, 1760, 1536, 1536, 1536, 0, 0, 0],
   [1824, 2040, 2040, 1728, 2016, 1536, 1536, 1536, 0, 0, 0],
   [1824, 2040, 2040, 1984, 1760, 1536, 1536, 1536, 0, 0, 0],
   [1824, 2040, 2040, 1984, 2016, 768, 1280, 1536, 0, 0, 0],
   [1824, 2040, 2040, 1984, 2016, 1280, 1280, 1536, 0, 0, 0],
   [1824, 2040, 2040, 1984, 2016, 1280, 1536, 1536, 0, 0, 0],
   [1824, 2040, 2040, 1984, 2016, 1280, 1536, 1792, 0, 0, 0],
   [1824, 2040, 2040, 1984, 2016, 1280, 1792, 1536, 0, 0, 0],
   [1824, 2040, 2040, 1984, 2016, 1536, 1280, 1536, 0, 0, 0],
   [1824, 2040, 2040, 1984, 2016, 1536, 1536, 1536, 0, 0, 0],
   [1824, 2040, 2040, 1984, 2016, 1536, 1536, 1792, 0, 0, 0],
   [1824, 2040, 2040, 1984, 2016, 1536, 1792, 1536, 0, 0, 0],
   [1824, 2040, 2040, 1984, 2016, 1536, 1792, 1792, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0266
