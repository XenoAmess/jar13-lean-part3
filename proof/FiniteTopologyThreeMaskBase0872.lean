module

public import FiniteTopologyThreeMaximalSliceCoverage

@[expose] public section

namespace FiniteTopology.ExposedUpBeats.Base0872

open MaximalCensusReferee

set_option maxHeartbeats 0
set_option maxRecDepth 90000

def baseRows : Rows := [224, 216, 248, 0, 0, 192, 0, 0]
def pairs : List (Fin 8 × Fin 8) := [(0, 5)]
def candidates : List Rows :=
  [[2016, 1752, 2040, 1536, 1536, 1728, 1536, 1536, 0, 0, 0],
   [2016, 2008, 1784, 1536, 1536, 1728, 1536, 1536, 0, 0, 0],
   [2016, 2008, 2040, 768, 1280, 1728, 1536, 1536, 0, 0, 0],
   [2016, 2008, 2040, 1280, 1280, 1728, 1536, 1536, 0, 0, 0],
   [2016, 2008, 2040, 1280, 1536, 1728, 1536, 1536, 0, 0, 0],
   [2016, 2008, 2040, 1280, 1792, 1728, 1536, 1536, 0, 0, 0],
   [2016, 2008, 2040, 1536, 1280, 1728, 1536, 1536, 0, 0, 0],
   [2016, 2008, 2040, 1536, 1536, 1728, 1536, 1536, 0, 0, 0],
   [2016, 2008, 2040, 1536, 1792, 1728, 1536, 1536, 0, 0, 0],
   [2016, 2008, 2040, 1792, 1280, 1728, 1536, 1536, 0, 0, 0],
   [2016, 2008, 2040, 1792, 1536, 1728, 1536, 1536, 0, 0, 0],
   [2016, 2008, 2040, 1792, 1792, 1728, 1536, 1536, 0, 0, 0]]

theorem checked : listScreen baseRows pairs candidates = true := by
  decide +kernel

#print axioms checked
end FiniteTopology.ExposedUpBeats.Base0872
