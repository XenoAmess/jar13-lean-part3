module

public import FiniteTopologyTwelveSevenThreeArchivedRouteFramework

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def Slice20ParentChunk00 : List Rows := [
  [2032, 2032, 1248, 1792, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1264, 1792, 0, 0, 0, 0, 0, 0, 0]
]

def Slice20ParentChunk01 : List Rows := [
  [2032, 2032, 1280, 1536, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1408, 1536, 0, 0, 0, 0, 0, 0, 0]
]

def Slice20ParentChunk02 : List Rows := [
  [2032, 2032, 1472, 1536, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1504, 1536, 0, 0, 0, 0, 0, 0, 0]
]

def Slice20ParentChunk03 : List Rows := [
  [2032, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1536, 1024, 0, 0, 0, 0, 0, 0, 0]
]

def Slice20ParentChunk04 : List Rows := [
  [2032, 2032, 1536, 1536, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1536, 2033, 0, 0, 0, 0, 0, 0, 0]
]

def Slice20ParentChunk05 : List Rows := [
  [2032, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1648, 1920, 0, 0, 0, 0, 0, 0, 0]
]

def Slice20ParentChunk06 : List Rows := [
  [2032, 2032, 1664, 1792, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1728, 1792, 0, 0, 0, 0, 0, 0, 0]
]

def Slice20ParentChunk07 : List Rows := [
  [2032, 2032, 1760, 1792, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1776, 1792, 0, 0, 0, 0, 0, 0, 0]
]

def Slice20ParentChunk08 : List Rows := [
  [2032, 2032, 1792, 1024, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1792, 1536, 0, 0, 0, 0, 0, 0, 0]
]

def Slice20ParentChunk09 : List Rows := [
  [2032, 2032, 1792, 1792, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1792, 2033, 0, 0, 0, 0, 0, 0, 0]
]

def Slice20Parents : List Rows := Slice20ParentChunk00 ++ Slice20ParentChunk01 ++ Slice20ParentChunk02 ++ Slice20ParentChunk03 ++ Slice20ParentChunk04 ++ Slice20ParentChunk05 ++ Slice20ParentChunk06 ++ Slice20ParentChunk07 ++ Slice20ParentChunk08 ++ Slice20ParentChunk09

theorem Slice20_parents_match_original : Slice20Parents = [[2032, 2032, 1248, 1792, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1264, 1792, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1280, 1536, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1408, 1536, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1472, 1536, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1504, 1536, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1520, 1536, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1536, 1024, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1536, 1536, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1536, 2033, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1632, 1920, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1648, 1920, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1664, 1792, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1728, 1792, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1760, 1792, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1776, 1792, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1792, 1024, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1792, 1536, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1792, 1792, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1792, 2033, 0, 0, 0, 0, 0, 0, 0]] := rfl

#print axioms Slice20_parents_match_original

def Slice20Routes : List IndexedRoute := []

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
