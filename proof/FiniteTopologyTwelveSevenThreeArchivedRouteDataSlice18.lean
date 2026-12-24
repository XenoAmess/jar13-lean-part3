module

public import FiniteTopologyTwelveSevenThreeArchivedRouteFramework

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def Slice18ParentChunk00 : List Rows := [
  [2016, 2032, 2033, 2037, 0, 0, 0, 0, 0, 0, 0],
  [2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0]
]

def Slice18ParentChunk01 : List Rows := [
  [2032, 1008, 1136, 1920, 0, 0, 0, 0, 0, 0, 0],
  [2032, 1008, 1264, 1792, 0, 0, 0, 0, 0, 0, 0]
]

def Slice18ParentChunk02 : List Rows := [
  [2032, 1008, 1520, 1536, 0, 0, 0, 0, 0, 0, 0],
  [2032, 1024, 2032, 2035, 0, 0, 0, 0, 0, 0, 0]
]

def Slice18ParentChunk03 : List Rows := [
  [2032, 1024, 2033, 2034, 0, 0, 0, 0, 0, 0, 0],
  [2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0]
]

def Slice18ParentChunk04 : List Rows := [
  [2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0],
  [2032, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0]
]

def Slice18ParentChunk05 : List Rows := [
  [2032, 1536, 2032, 2035, 0, 0, 0, 0, 0, 0, 0],
  [2032, 1536, 2033, 2034, 0, 0, 0, 0, 0, 0, 0]
]

def Slice18ParentChunk06 : List Rows := [
  [2032, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0],
  [2032, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0]
]

def Slice18ParentChunk07 : List Rows := [
  [2032, 1792, 2032, 2035, 0, 0, 0, 0, 0, 0, 0],
  [2032, 1792, 2033, 2034, 0, 0, 0, 0, 0, 0, 0]
]

def Slice18ParentChunk08 : List Rows := [
  [2032, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0],
  [2032, 1920, 2032, 2035, 0, 0, 0, 0, 0, 0, 0]
]

def Slice18ParentChunk09 : List Rows := [
  [2032, 1920, 2033, 2034, 0, 0, 0, 0, 0, 0, 0],
  [2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0]
]

def Slice18Parents : List Rows := Slice18ParentChunk00 ++ Slice18ParentChunk01 ++ Slice18ParentChunk02 ++ Slice18ParentChunk03 ++ Slice18ParentChunk04 ++ Slice18ParentChunk05 ++ Slice18ParentChunk06 ++ Slice18ParentChunk07 ++ Slice18ParentChunk08 ++ Slice18ParentChunk09

theorem Slice18_parents_match_original : Slice18Parents = [[2016, 2032, 2033, 2037, 0, 0, 0, 0, 0, 0, 0], [2032, 496, 1648, 1920, 0, 0, 0, 0, 0, 0, 0], [2032, 1008, 1136, 1920, 0, 0, 0, 0, 0, 0, 0], [2032, 1008, 1264, 1792, 0, 0, 0, 0, 0, 0, 0], [2032, 1008, 1520, 1536, 0, 0, 0, 0, 0, 0, 0], [2032, 1024, 2032, 2035, 0, 0, 0, 0, 0, 0, 0], [2032, 1024, 2033, 2034, 0, 0, 0, 0, 0, 0, 0], [2032, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0], [2032, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0], [2032, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0], [2032, 1536, 2032, 2035, 0, 0, 0, 0, 0, 0, 0], [2032, 1536, 2033, 2034, 0, 0, 0, 0, 0, 0, 0], [2032, 1776, 1840, 1984, 0, 0, 0, 0, 0, 0, 0], [2032, 1776, 1904, 1920, 0, 0, 0, 0, 0, 0, 0], [2032, 1792, 2032, 2035, 0, 0, 0, 0, 0, 0, 0], [2032, 1792, 2033, 2034, 0, 0, 0, 0, 0, 0, 0], [2032, 1904, 1968, 1984, 0, 0, 0, 0, 0, 0, 0], [2032, 1920, 2032, 2035, 0, 0, 0, 0, 0, 0, 0], [2032, 1920, 2033, 2034, 0, 0, 0, 0, 0, 0, 0], [2032, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0]] := rfl

#print axioms Slice18_parents_match_original

def Slice18Routes : List IndexedRoute := []

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
