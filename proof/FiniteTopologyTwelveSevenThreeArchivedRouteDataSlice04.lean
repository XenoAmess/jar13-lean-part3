module

public import FiniteTopologyTwelveSevenThreeArchivedRouteFramework

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def Slice04ParentChunk00 : List Rows := [
  [1024, 2016, 2033, 2033, 0, 0, 0, 0, 0, 0, 0],
  [1024, 2016, 2033, 2035, 0, 0, 0, 0, 0, 0, 0]
]

def Slice04ParentChunk01 : List Rows := [
  [1024, 2017, 2033, 2035, 0, 0, 0, 0, 0, 0, 0],
  [1024, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0]
]

def Slice04ParentChunk02 : List Rows := [
  [1024, 2032, 1025, 2037, 0, 0, 0, 0, 0, 0, 0],
  [1024, 2032, 1536, 2033, 0, 0, 0, 0, 0, 0, 0]
]

def Slice04ParentChunk03 : List Rows := [
  [1024, 2032, 1537, 2037, 0, 0, 0, 0, 0, 0, 0],
  [1024, 2032, 1792, 2033, 0, 0, 0, 0, 0, 0, 0]
]

def Slice04ParentChunk04 : List Rows := [
  [1024, 2032, 1793, 2037, 0, 0, 0, 0, 0, 0, 0],
  [1024, 2032, 1920, 2033, 0, 0, 0, 0, 0, 0, 0]
]

def Slice04ParentChunk05 : List Rows := [
  [1024, 2032, 1921, 2037, 0, 0, 0, 0, 0, 0, 0],
  [1024, 2032, 1984, 2033, 0, 0, 0, 0, 0, 0, 0]
]

def Slice04ParentChunk06 : List Rows := [
  [1024, 2032, 1985, 2037, 0, 0, 0, 0, 0, 0, 0],
  [1024, 2032, 2016, 2033, 0, 0, 0, 0, 0, 0, 0]
]

def Slice04ParentChunk07 : List Rows := [
  [1024, 2032, 2017, 2037, 0, 0, 0, 0, 0, 0, 0],
  [1024, 2032, 2032, 1025, 0, 0, 0, 0, 0, 0, 0]
]

def Slice04ParentChunk08 : List Rows := [
  [1024, 2032, 2032, 1537, 0, 0, 0, 0, 0, 0, 0],
  [1024, 2032, 2032, 1793, 0, 0, 0, 0, 0, 0, 0]
]

def Slice04ParentChunk09 : List Rows := [
  [1024, 2032, 2032, 1921, 0, 0, 0, 0, 0, 0, 0],
  [1024, 2032, 2032, 1985, 0, 0, 0, 0, 0, 0, 0]
]

def Slice04Parents : List Rows := Slice04ParentChunk00 ++ Slice04ParentChunk01 ++ Slice04ParentChunk02 ++ Slice04ParentChunk03 ++ Slice04ParentChunk04 ++ Slice04ParentChunk05 ++ Slice04ParentChunk06 ++ Slice04ParentChunk07 ++ Slice04ParentChunk08 ++ Slice04ParentChunk09

theorem Slice04_parents_match_original : Slice04Parents = [[1024, 2016, 2033, 2033, 0, 0, 0, 0, 0, 0, 0], [1024, 2016, 2033, 2035, 0, 0, 0, 0, 0, 0, 0], [1024, 2017, 2033, 2035, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 1025, 2037, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 1536, 2033, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 1537, 2037, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 1792, 2033, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 1793, 2037, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 1920, 2033, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 1921, 2037, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 1984, 2033, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 1985, 2037, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 2016, 2033, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 2017, 2037, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 2032, 1025, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 2032, 1537, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 2032, 1793, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 2032, 1921, 0, 0, 0, 0, 0, 0, 0], [1024, 2032, 2032, 1985, 0, 0, 0, 0, 0, 0, 0]] := rfl

#print axioms Slice04_parents_match_original

def Slice04EntryChunk00 : List IndexedRoute := [
  (⟨[1024, 2016, 2033, 2033, 0, 0, 0, 0, 0, 0, 0], 10, ⟨10,1024⟩, .denied [0, 2016, 1009, 2033, 0, 0, 0, 0, 0, 0, 0] ⟨1039,0⟩⟩, 78),
  (⟨[1024, 2016, 2033, 2033, 0, 0, 0, 0, 0, 0, 0], 10, ⟨6,1024⟩, .denied [0, 2016, 2033, 1009, 0, 0, 0, 0, 0, 0, 0] ⟨1039,0⟩⟩, 79)
]

def Slice04Routes : List IndexedRoute := Slice04EntryChunk00

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
