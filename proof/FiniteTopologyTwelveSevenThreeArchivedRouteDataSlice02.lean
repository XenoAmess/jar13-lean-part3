module

public import FiniteTopologyTwelveSevenThreeArchivedRouteFramework

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def Slice02ParentChunk00 : List Rows := [
  [512, 1024, 2033, 2035, 0, 0, 0, 0, 0, 0, 0],
  [512, 1024, 2035, 2035, 0, 0, 0, 0, 0, 0, 0]
]

def Slice02ParentChunk01 : List Rows := [
  [512, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0],
  [768, 1024, 2032, 2035, 0, 0, 0, 0, 0, 0, 0]
]

def Slice02ParentChunk02 : List Rows := [
  [768, 1024, 2033, 2034, 0, 0, 0, 0, 0, 0, 0],
  [768, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0]
]

def Slice02ParentChunk03 : List Rows := [
  [896, 1024, 2032, 2035, 0, 0, 0, 0, 0, 0, 0],
  [896, 1024, 2033, 2034, 0, 0, 0, 0, 0, 0, 0]
]

def Slice02ParentChunk04 : List Rows := [
  [896, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0],
  [960, 1024, 2032, 2035, 0, 0, 0, 0, 0, 0, 0]
]

def Slice02ParentChunk05 : List Rows := [
  [960, 1024, 2033, 2034, 0, 0, 0, 0, 0, 0, 0],
  [960, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0]
]

def Slice02ParentChunk06 : List Rows := [
  [992, 1024, 2032, 2035, 0, 0, 0, 0, 0, 0, 0],
  [992, 1024, 2033, 2034, 0, 0, 0, 0, 0, 0, 0]
]

def Slice02ParentChunk07 : List Rows := [
  [992, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0],
  [1008, 1024, 2032, 2035, 0, 0, 0, 0, 0, 0, 0]
]

def Slice02ParentChunk08 : List Rows := [
  [1008, 1024, 2033, 2034, 0, 0, 0, 0, 0, 0, 0],
  [1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0]
]

def Slice02ParentChunk09 : List Rows := [
  [1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0],
  [1008, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0]
]

def Slice02Parents : List Rows := Slice02ParentChunk00 ++ Slice02ParentChunk01 ++ Slice02ParentChunk02 ++ Slice02ParentChunk03 ++ Slice02ParentChunk04 ++ Slice02ParentChunk05 ++ Slice02ParentChunk06 ++ Slice02ParentChunk07 ++ Slice02ParentChunk08 ++ Slice02ParentChunk09

theorem Slice02_parents_match_original : Slice02Parents = [[512, 1024, 2033, 2035, 0, 0, 0, 0, 0, 0, 0], [512, 1024, 2035, 2035, 0, 0, 0, 0, 0, 0, 0], [512, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0], [768, 1024, 2032, 2035, 0, 0, 0, 0, 0, 0, 0], [768, 1024, 2033, 2034, 0, 0, 0, 0, 0, 0, 0], [768, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0], [896, 1024, 2032, 2035, 0, 0, 0, 0, 0, 0, 0], [896, 1024, 2033, 2034, 0, 0, 0, 0, 0, 0, 0], [896, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0], [960, 1024, 2032, 2035, 0, 0, 0, 0, 0, 0, 0], [960, 1024, 2033, 2034, 0, 0, 0, 0, 0, 0, 0], [960, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0], [992, 1024, 2032, 2035, 0, 0, 0, 0, 0, 0, 0], [992, 1024, 2033, 2034, 0, 0, 0, 0, 0, 0, 0], [992, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0], [1008, 1024, 2032, 2035, 0, 0, 0, 0, 0, 0, 0], [1008, 1024, 2033, 2034, 0, 0, 0, 0, 0, 0, 0], [1008, 1264, 1840, 1984, 0, 0, 0, 0, 0, 0, 0], [1008, 1520, 1648, 1920, 0, 0, 0, 0, 0, 0, 0], [1008, 1520, 1776, 1792, 0, 0, 0, 0, 0, 0, 0]] := rfl

#print axioms Slice02_parents_match_original

def Slice02Routes : List IndexedRoute := []

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
