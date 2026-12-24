module

public import FiniteTopologyTwelveSevenThreeArchivedRouteFramework

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def Slice26ParentChunk00 : List Rows := [
  [2036, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2044, 2032, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def Slice26ParentChunk01 : List Rows := [
  [2044, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2044, 2044, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

def Slice26Parents : List Rows := Slice26ParentChunk00 ++ Slice26ParentChunk01

theorem Slice26_parents_match_original : Slice26Parents = [[2036, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2044, 2032, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2044, 2040, 0, 0, 0, 0, 0, 0, 0, 0, 0], [2044, 2044, 0, 0, 0, 0, 0, 0, 0, 0, 0]] := rfl

#print axioms Slice26_parents_match_original

def Slice26Routes : List IndexedRoute := []

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
