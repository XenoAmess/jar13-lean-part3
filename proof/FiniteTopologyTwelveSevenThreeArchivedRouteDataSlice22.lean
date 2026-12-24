module

public import FiniteTopologyTwelveSevenThreeArchivedRouteFramework

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def Slice22ParentChunk00 : List Rows := [
  [2032, 2032, 2016, 1792, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 2016, 1920, 0, 0, 0, 0, 0, 0, 0]
]

def Slice22ParentChunk01 : List Rows := [
  [2032, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 2016, 2016, 0, 0, 0, 0, 0, 0, 0]
]

def Slice22ParentChunk02 : List Rows := [
  [2032, 2032, 2016, 2033, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 2032, 1024, 0, 0, 0, 0, 0, 0, 0]
]

def Slice22ParentChunk03 : List Rows := [
  [2032, 2032, 2032, 1536, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 2032, 1792, 0, 0, 0, 0, 0, 0, 0]
]

def Slice22ParentChunk04 : List Rows := [
  [2032, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0]
]

def Slice22ParentChunk05 : List Rows := [
  [2032, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0]
]

def Slice22ParentChunk06 : List Rows := [
  [2032, 2032, 2032, 2033, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 2032, 2035, 0, 0, 0, 0, 0, 0, 0]
]

def Slice22ParentChunk07 : List Rows := [
  [2032, 2032, 2033, 2033, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 2033, 2034, 0, 0, 0, 0, 0, 0, 0]
]

def Slice22ParentChunk08 : List Rows := [
  [2032, 2032, 2033, 2037, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 2035, 2035, 0, 0, 0, 0, 0, 0, 0]
]

def Slice22ParentChunk09 : List Rows := [
  [8, 2032, 2041, 0, 0, 0, 0, 0, 0, 0, 0],
  [1024, 2032, 2041, 0, 0, 0, 0, 0, 0, 0, 0]
]

def Slice22Parents : List Rows := Slice22ParentChunk00 ++ Slice22ParentChunk01 ++ Slice22ParentChunk02 ++ Slice22ParentChunk03 ++ Slice22ParentChunk04 ++ Slice22ParentChunk05 ++ Slice22ParentChunk06 ++ Slice22ParentChunk07 ++ Slice22ParentChunk08 ++ Slice22ParentChunk09

theorem Slice22_parents_match_original : Slice22Parents = [[2032, 2032, 2016, 1792, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2016, 1920, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2016, 1984, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2016, 2016, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2016, 2033, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2032, 1024, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2032, 1536, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2032, 1792, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2032, 1920, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2032, 1984, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2032, 2016, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2032, 2032, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2032, 2033, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2032, 2035, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2033, 2033, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2033, 2034, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2033, 2037, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2035, 2035, 0, 0, 0, 0, 0, 0, 0], [8, 2032, 2041, 0, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 2041, 0, 0, 0, 0, 0, 0, 0, 0]] := rfl

#print axioms Slice22_parents_match_original

def Slice22Routes : List IndexedRoute := []

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
