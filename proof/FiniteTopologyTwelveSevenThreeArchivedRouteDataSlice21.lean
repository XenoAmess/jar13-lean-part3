module

public import FiniteTopologyTwelveSevenThreeArchivedRouteFramework

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def Slice21ParentChunk00 : List Rows := [
  [2032, 2032, 1840, 1984, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0]
]

def Slice21ParentChunk01 : List Rows := [
  [2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0]
]

def Slice21ParentChunk02 : List Rows := [
  [2032, 2032, 1920, 1024, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1920, 1536, 0, 0, 0, 0, 0, 0, 0]
]

def Slice21ParentChunk03 : List Rows := [
  [2032, 2032, 1920, 1792, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0]
]

def Slice21ParentChunk04 : List Rows := [
  [2032, 2032, 1920, 2033, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0]
]

def Slice21ParentChunk05 : List Rows := [
  [2032, 2032, 1968, 1984, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1984, 1024, 0, 0, 0, 0, 0, 0, 0]
]

def Slice21ParentChunk06 : List Rows := [
  [2032, 2032, 1984, 1536, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0]
]

def Slice21ParentChunk07 : List Rows := [
  [2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0]
]

def Slice21ParentChunk08 : List Rows := [
  [2032, 2032, 1984, 2033, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 2000, 2016, 0, 0, 0, 0, 0, 0, 0]
]

def Slice21ParentChunk09 : List Rows := [
  [2032, 2032, 2016, 1024, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 2016, 1536, 0, 0, 0, 0, 0, 0, 0]
]

def Slice21Parents : List Rows := Slice21ParentChunk00 ++ Slice21ParentChunk01 ++ Slice21ParentChunk02 ++ Slice21ParentChunk03 ++ Slice21ParentChunk04 ++ Slice21ParentChunk05 ++ Slice21ParentChunk06 ++ Slice21ParentChunk07 ++ Slice21ParentChunk08 ++ Slice21ParentChunk09

theorem Slice21_parents_match_original : Slice21Parents = [[2032, 2032, 1840, 1984, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1856, 1920, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1888, 1920, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1904, 1920, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1920, 1024, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1920, 1536, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1920, 1792, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1920, 1920, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1920, 2033, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1952, 1984, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1968, 1984, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1984, 1024, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1984, 1536, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1984, 1792, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1984, 1920, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1984, 1984, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1984, 2033, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2000, 2016, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2016, 1024, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 2016, 1536, 0, 0, 0, 0, 0, 0, 0]] := rfl

#print axioms Slice21_parents_match_original

def Slice21Routes : List IndexedRoute := []

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
