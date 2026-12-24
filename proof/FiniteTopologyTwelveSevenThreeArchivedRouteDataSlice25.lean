module

public import FiniteTopologyTwelveSevenThreeArchivedRouteFramework

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def Slice25ParentChunk00 : List Rows := [
  [2040, 1976, 1984, 0, 0, 0, 0, 0, 0, 0, 0],
  [2040, 2008, 2016, 0, 0, 0, 0, 0, 0, 0, 0]
]

def Slice25ParentChunk01 : List Rows := [
  [2040, 2024, 2032, 0, 0, 0, 0, 0, 0, 0, 0],
  [2040, 2032, 1024, 0, 0, 0, 0, 0, 0, 0, 0]
]

def Slice25ParentChunk02 : List Rows := [
  [2040, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 0],
  [2040, 2032, 1792, 0, 0, 0, 0, 0, 0, 0, 0]
]

def Slice25ParentChunk03 : List Rows := [
  [2040, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 0],
  [2040, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 0]
]

def Slice25ParentChunk04 : List Rows := [
  [2040, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 0],
  [2040, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 0]
]

def Slice25ParentChunk05 : List Rows := [
  [2040, 2032, 2041, 0, 0, 0, 0, 0, 0, 0, 0],
  [2040, 2040, 1024, 0, 0, 0, 0, 0, 0, 0, 0]
]

def Slice25ParentChunk06 : List Rows := [
  [2040, 2040, 1536, 0, 0, 0, 0, 0, 0, 0, 0],
  [2040, 2040, 1792, 0, 0, 0, 0, 0, 0, 0, 0]
]

def Slice25ParentChunk07 : List Rows := [
  [2040, 2040, 1920, 0, 0, 0, 0, 0, 0, 0, 0],
  [2040, 2040, 1984, 0, 0, 0, 0, 0, 0, 0, 0]
]

def Slice25ParentChunk08 : List Rows := [
  [2040, 2040, 2016, 0, 0, 0, 0, 0, 0, 0, 0],
  [2040, 2040, 2032, 0, 0, 0, 0, 0, 0, 0, 0]
]

def Slice25ParentChunk09 : List Rows := [
  [2040, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 0],
  [2040, 2040, 2041, 0, 0, 0, 0, 0, 0, 0, 0]
]

def Slice25Parents : List Rows := Slice25ParentChunk00 ++ Slice25ParentChunk01 ++ Slice25ParentChunk02 ++ Slice25ParentChunk03 ++ Slice25ParentChunk04 ++ Slice25ParentChunk05 ++ Slice25ParentChunk06 ++ Slice25ParentChunk07 ++ Slice25ParentChunk08 ++ Slice25ParentChunk09

theorem Slice25_parents_match_original : Slice25Parents = [[2040, 1976, 1984, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2008, 2016, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2024, 2032, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2032, 1024, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2032, 1536, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2032, 1792, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2032, 1920, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2032, 1984, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2032, 2016, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2032, 2032, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2032, 2041, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2040, 1024, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2040, 1536, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2040, 1792, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2040, 1920, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2040, 1984, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2040, 2016, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2040, 2032, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2040, 2040, 0, 0, 0, 0, 0, 0, 0, 0], [2040, 2040, 2041, 0, 0, 0, 0, 0, 0, 0, 0]] := rfl

#print axioms Slice25_parents_match_original

def Slice25Routes : List IndexedRoute := []

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
