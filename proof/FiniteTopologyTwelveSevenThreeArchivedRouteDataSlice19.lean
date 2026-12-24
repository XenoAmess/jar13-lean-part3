module

public import FiniteTopologyTwelveSevenThreeArchivedRouteFramework

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def Slice19ParentChunk00 : List Rows := [
  [2032, 1984, 2032, 2035, 0, 0, 0, 0, 0, 0, 0],
  [2032, 1984, 2033, 2034, 0, 0, 0, 0, 0, 0, 0]
]

def Slice19ParentChunk01 : List Rows := [
  [2032, 2016, 2032, 2035, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2016, 2033, 2034, 0, 0, 0, 0, 0, 0, 0]
]

def Slice19ParentChunk02 : List Rows := [
  [2032, 2032, 224, 1792, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 240, 1792, 0, 0, 0, 0, 0, 0, 0]
]

def Slice19ParentChunk03 : List Rows := [
  [2032, 2032, 384, 1536, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 448, 1536, 0, 0, 0, 0, 0, 0, 0]
]

def Slice19ParentChunk04 : List Rows := [
  [2032, 2032, 480, 1536, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 496, 1536, 0, 0, 0, 0, 0, 0, 0]
]

def Slice19ParentChunk05 : List Rows := [
  [2032, 2032, 512, 1024, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 768, 1024, 0, 0, 0, 0, 0, 0, 0]
]

def Slice19ParentChunk06 : List Rows := [
  [2032, 2032, 896, 1024, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 960, 1024, 0, 0, 0, 0, 0, 0, 0]
]

def Slice19ParentChunk07 : List Rows := [
  [2032, 2032, 992, 1024, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1008, 1024, 0, 0, 0, 0, 0, 0, 0]
]

def Slice19ParentChunk08 : List Rows := [
  [2032, 2032, 1024, 1024, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0]
]

def Slice19ParentChunk09 : List Rows := [
  [2032, 2032, 1136, 1920, 0, 0, 0, 0, 0, 0, 0],
  [2032, 2032, 1216, 1792, 0, 0, 0, 0, 0, 0, 0]
]

def Slice19Parents : List Rows := Slice19ParentChunk00 ++ Slice19ParentChunk01 ++ Slice19ParentChunk02 ++ Slice19ParentChunk03 ++ Slice19ParentChunk04 ++ Slice19ParentChunk05 ++ Slice19ParentChunk06 ++ Slice19ParentChunk07 ++ Slice19ParentChunk08 ++ Slice19ParentChunk09

theorem Slice19_parents_match_original : Slice19Parents = [[2032, 1984, 2032, 2035, 0, 0, 0, 0, 0, 0, 0], [2032, 1984, 2033, 2034, 0, 0, 0, 0, 0, 0, 0], [2032, 2016, 2032, 2035, 0, 0, 0, 0, 0, 0, 0], [2032, 2016, 2033, 2034, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 224, 1792, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 240, 1792, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 384, 1536, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 448, 1536, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 480, 1536, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 496, 1536, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 512, 1024, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 768, 1024, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 896, 1024, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 960, 1024, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 992, 1024, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1008, 1024, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1024, 1024, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1136, 1920, 0, 0, 0, 0, 0, 0, 0], [2032, 2032, 1216, 1792, 0, 0, 0, 0, 0, 0, 0]] := rfl

#print axioms Slice19_parents_match_original

def Slice19Routes : List IndexedRoute := []

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
