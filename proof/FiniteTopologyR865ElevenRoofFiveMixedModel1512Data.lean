module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1512

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1408, 1600, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 132, 136, 144, 257, 260, 264, 272, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [129], [66], [132], [260], [514], [257], [516], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24630, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨462, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨24672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨408, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨25288, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533192, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨680, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨534016, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1286, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨7429, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨1182, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨816, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨280064, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25768, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279720, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨284725, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1360, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨278582, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨282672, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨13056, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨20560, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6147, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20486, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18437, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116808, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202752, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨1224, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨98381, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨11011, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨217093, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨337920, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨328451, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨185056, ⟨[(3,7), (4,7), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98331, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨305179, ⟨[(1,6), (2,6), (0,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨163864, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨307224, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨21760, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨185472, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164224, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨21344, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10907, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨10291, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨328347, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨283392, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨327731, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨447104, ⟨[(3,5), (4,5), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨123525, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295552, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨99461, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨312448, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405504, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨109336, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨108584, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196611, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨11093, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨11573, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨99613, ⟨[(1,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨917584, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨393984, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨329013, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨176768, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨192584, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨184392, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨403459, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨404741, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨197893, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨185896, ⟨[(0,7), (3,7), (3,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10341, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨118312, ⟨[(0,7), (3,7), (3,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1632, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨403541, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨328533, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨327781, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨196693, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨176168, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨446504, ⟨[(3,5), (4,5), (0,7), (3,7), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨378920, ⟨[(3,5), (4,5), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨294952, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨311368, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98691, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨98773, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨279240, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108976, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [132]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨109184, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨819664, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819272, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295704, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨104832, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨344069, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104472, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨409606, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6229, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨295344, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨12336, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨786486, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333872, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨26112, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨190539, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (1,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨174723, ⟨[(1,6), (2,6), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99045, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨182347, ⟨[(1,6), (2,6), (0,7), (4,7), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨183011, ⟨[(1,6), (2,6), (3,7), (4,7), (0,8), (3,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118859, ⟨[(1,6), (2,6), (0,7), (4,7), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨119523, ⟨[(1,6), (2,6), (3,7), (4,7), (0,8), (3,8), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163918, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨189062, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨117472, ⟨[(3,7), (4,7), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164582, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨339971, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨341253, ⟨[(1,6), (4,6), (2,8), (4,8), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨870, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨25350, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189256, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328877, ⟨[(1,6), (4,6), (0,7), (3,7), (0,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨197789, ⟨[(1,6), (4,6), (0,7), (2,7), (0,8), (4,8), (1,10), (2,10)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164648, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨341149, ⟨[(1,6), (4,6), (0,7), (2,7), (0,8), (4,8), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨20936, ⟨[(0,7), (4,7), (0,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215904, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7325, ⟨[(1,6), (4,6), (0,7), (2,7), (0,8), (4,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨306309, ⟨[(1,6), (4,6), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨279376, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215120, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨11437, ⟨[(1,6), (4,6), (0,7), (3,7), (0,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨25424, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558632, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558208, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410880, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655366, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26707, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨312600, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1590, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨307584, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨206896, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨305539, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨345347, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27907, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164528, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨164998, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [68]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165072, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨171141, ⟨[(1,6), (4,6), (0,8), (4,8), (1,9), (2,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨12712, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨283048, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨11859, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨11781, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨198197, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨311686, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨7733, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨13904, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨25006, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12952, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨10667, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨328107, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨208464, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨655440, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189136, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394832, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨119173, ⟨[(1,6), (4,6), (0,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536656, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19715, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394758, ⟨[(2,6), (4,6), (3,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨296478, ⟨[(2,6), (4,6), (0,7), (2,7), (3,8), (4,8), (0,10), (3,10)], [68]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296520, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨22064, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21656, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295758, ⟨[(2,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨165192, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨394592, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨295398, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨296160, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨119477, ⟨[(1,6), (4,6), (2,7), (3,7), (0,8), (3,8), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98995, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨118813, ⟨[(1,6), (4,6), (0,7), (2,7), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393640, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨393318, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨207616, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨208224, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [136]⟩⟩,
  .edge ⟨283288, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,9), (4,9)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨109792, ⟨[(3,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨393880, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨119597, ⟨[(1,6), (4,6), (0,7), (3,7), (2,8), (3,8), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296118, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨110152, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨11619, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨306507, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨99659, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99885, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨328397, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨329221, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨10957, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨565288, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨99115, ⟨[(1,6), (2,6), (0,7), (3,7), (2,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨305229, ⟨[(1,6), (4,6), (0,7), (4,7), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨329059, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27083, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344523, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27803, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨345243, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨305621, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨165422, ⟨[(2,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨344147, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99539, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨306387, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨216624, ⟨[(2,7), (3,7), (3,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340429, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨6605, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (2,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨20019, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25904, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13006, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (3,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨334592, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨221237, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787206, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨307278, ⟨[(2,6), (4,6), (0,7), (4,7), (2,9), (3,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨105800, ⟨[(0,7), (4,7), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨308552, ⟨[(0,7), (4,7), (2,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨537856, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨851973, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨793349, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨224408, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨301901, ⟨[(1,6), (4,6), (0,7), (4,7), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨7013, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨787280, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨224512, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨852051, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨281243, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨313371, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,9), (4,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨346112, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨279198, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311326, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409680, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨411651, ⟨[(3,5), (4,5), (1,6), (2,6), (1,9), (4,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨410056, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨105680, ⟨[(2,7), (4,7), (0,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨105136, ⟨[(2,7), (3,7), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [132]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12390, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨533672, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨123317, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨858192, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (2,9), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨334488, ⟨[(0,7), (2,7), (0,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨221957, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197477, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨19299, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨308358, ⟨[(2,6), (4,6), (0,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨308432, ⟨[(2,7), (4,7), (0,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨221613, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (2,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨335440, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨197069, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (2,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨13830, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨18891, ⟨[(1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170061, ⟨[(1,6), (4,6), (0,7), (4,7), (1,9), (2,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279856, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565888, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨557520, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨608256, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨589829, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨661509, ⟨[(1,6), (4,6), (1,9), (2,9), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨177736, ⟨[(0,7), (4,7), (3,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨170725, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨410776, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨105256, ⟨[(0,7), (3,7), (2,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨177376, ⟨[(3,7), (4,7), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨171565, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (1,9), (2,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨656640, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨664320, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨558360, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557128, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨566040, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨673795, ⟨[(1,6), (2,6), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨664216, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨787624, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329299, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨306461, ⟨[(1,6), (4,6), (0,7), (2,7), (2,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨400901, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [66]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BXMlAk9dAMYNAEZJAAGLAAAeAAIjAAHWABKTAALRAAD8AANVAAAaAATHAAQfAACmAASPAACsAABSABJnAAkhAAXXAAHQAAdBAAaFAAC6AAcDAAGcAAASAAfZAAAsAAjFAAiDAAACAAAuAAAUAAmZAAAsAA4fAApPAABkAAzBAAyXAAtFAAAyAAxDAAwbAAEMAAEkAAASAAA2AA3DAA2FAAACAACKAABwABIXAA_FAA8BAAAyAA-DAAACAABwABHPABGBABFDABEbAAEMAACcAAASAACKAABSAAA2AAIYACcfABNHAACmACbPAB2RABRVAAAkABTnAACyABlFABWDAAACABeBABZhAACqABbXAAAyABdZAAAsAAA2ABgZAAAsABkXABjhAAHQAABwAAAuABnZAAAsAB1DABwBABrhAACoABvXABubAAEMAAAQAAA2AB0XABzhAAHQAAIIAAIKAAEKAB4VAABoACanACJhAB8XAAHQACCBAB_FAAC6ACBDAAGcAAASACEZAAAsACIDACHFAAACAAAUAAAuACLZAAAsACZXACSFACPBAAAyACRDAAACAABwACYDACXBACWbAAEMAAAqAACKAAASAAA2AAIYAAAOADkRACfVAAAkADfnAC6hACjXAAHQACvBACmFAAC6ACoDAAGcACqZAAAsACuHACtPAAAIAAEeAAGaACxZAAAsAC1FAC0DAAACAAAuAC5PAC4HAAAIAAIWAAEiAC8ZAAAsADOPAC_HAAAIADNXADGFADDBAAAyADFDAAACAABwADMDADLBADKbAAEMAACcAAGAAAGaAAA2ADWFADVXADSBAAAyADUDAAACAABwAAA2ADeBADdbADcDADbXAAEMAAA2AAEeAACAAABmADjPADiHAAAIAAEEAAEGAEWbAD_hADoXAABAADwFADrBAAC6ADtZAAAsADvDAAACAAAuAD4VADzZAAAsAD3HAD2PAAA4AABSAADwAD-DAD7BAAGcAD9ZAAAsAAAUAAASAEBZAAAsAEVHAEUPAEFVAAA4AENFAEIDAAACAEMBAELXAAAyAAA2AABwAETBAESDAERXAAEMAAA2AAASAACKAABSAADwAEYZAAAsAAAqAEbLAAAeAHxTAEeVAAAaAF8HAEhfAACmAFLRAEkPAACsAEmZAABcAEojAAB8AE4hAErXAAHQAExBAEuFAAC6AEwDAABCAAEeAE3DAE2FAE1bAADoAADEAAEiAAAuAFCFAFBXAE8BAAAyAFADAE_bAADoAADEAABwAAA2AFKBAFJDAFIXAFHbAAA8AADEAAA2AAEeAABmAFNPAACsAF7jAFkhAFRXAAHQAFbFAFUBAAC6AFWDAAC-AFaZAFZbAABqAABYAAAuAFfBAFeDAABwAAASAFjZAFibAABqAAB0AAAUAFwFAFnDAAC-AFvBAFqXAAAyAFuZAFtbAABqAACuAAC4AACoAF6BAF5DAF0XAAHYAF4ZAF3bAABqAACuAAC4AAASAABmAABSAGsRAF_jAAB8AGBZAABcAGrfAGYhAGFXAAHQAGNBAGIFAAC6AGKDAABCAGMPAABkAAAWAGXDAGUFAGRPAABkAGTbAADoAADEAGWPAABkAAD4AAAuAGqXAGbPAABkAGjFAGibAGfDAADoAGhBAAAyAABwAADEAGpBAGoDAGnbAAA8AADEAAAWAADuAAA2AABKAHwPAGvfAABkAHvjAHMhAGzXAAHQAG9FAG2BAAC6AG4DAAC-AG8bAG7ZAABqAAAuAABYAHFbAHEDAHBBAABwAHDZAABqAAAUAAASAHLBAHKnAHJDAABwAAASAAGIAAB0AHeFAHPDAAC-AHXbAHWBAHTXAAAyAHVZAABqAAC8AABGAHdXAHcnAHbBAAAyAABGAAGIAABuAHuBAHnbAHmDAHjXAACGAHlZAABqAAC8AAASAHtnAHsXAHrDAAHYAAASAABuAAGIAAB2AABKAAAIAJrHAH0fAACmAJqRAIlPAH4VAAA4AIQFAIFBAH8hAAC6AH-DAAAEAIAZAAD0AICXAAAyAIEjAAHaAAA2AIHDAAAEAIJZAAD0AIPXAIMhAAHQAIOjAAHaAABwAAAuAIkDAIbBAIUXAAH8AIWZAAD0AIYhAAGSAIajAAHaAAA2AIdZAAD0AIjXAIghAAHQAIijAAHaAAEsAAEwAAEQAJpjAIoVAAEIAJEhAIrXAAHQAI1FAIuBAAC6AIwDAAC-AI0bAIzZAABqAAAuAABYAI9bAI8DAI5BAABwAI7ZAABqAAEwAAEQAJDnAJCBAJBDAABwAAEQAAEqAAAQAJYbAJPDAJIFAAC-AJOBAJLXAACGAJNZAABqAAHeAABmAJXBAJWFAJTXAAAyAJVZAABqAAHeAAEQAAFiAJonAJhDAJcFAAC-AJgXAJfBAAHYAABmAACwAJnBAJmFAJlXAAAyAACwAAEQAAFiAAAQAAEcAAAYAMXRAJ0VAJvjAAEIAJzfAJyPAABoAAAOAABKAMWPAK_fAKSFAJ5DAAEuAKDhAJ8BAAC6AJ-XAAHQAKCbAKBZAAESAAAuAABYAKFjAABSAKNbAKMBAKJXAAAyAKLZAAESAAA2AABwAKRXAKQBAAAyAABwAAEUAKobAKdXAKWhAABAAKYjAABSAKcBAKbDAAEWAAEQAAEsAKfZAAESAKnBAKmDAKjhAACoAKljAABSAAA2AAEQAAEwAK2XAKrhAAHQAK1DAKyBAKvjAABSAKxZAAAuAADEAK0jAABSAAEsAAEQAK-BAK9DAK6hAACoAK8jAABSAAEUAAEQAAEqALrbALWhALDXAABAALNFALGBAAC6ALMjALJDAAC-ALLZAABqAAAuAABKALVjALUDALRBAABwALTZAABqAAEwAAEQAABKALqjALhDALaFAAC-ALgBALdXAACGALfZAABqAAC8AAGAALpBALoFALlXAAAyALnZAABqAAC8AAEQAABGAABKAMVnAMAFAL3hALwBAAC6ALyXAAHQAL2DAL1jAAC-AABKAABYAL_jAL6DAAC-AL-XAL9BAAAyAABGAABuAABKAMKXAMDhAAHQAMJDAMIBAMHjAAHYAABKAAGAAAEQAMUZAMTBAMSjAMRDAMQhAABwAABuAAEQAABKAAEqAADEAAAQAAAOAAAYAW6VAMbTAAAaAPjRAMejAAEIAN0JAMhLAAIAAMnfAMkHAAEOAMmPAABoAAAOANLFAMqZAABOAM6hAMtBAAC6AMzHAMwXAAHQAMyDAAASAAAuAM5bAM2XAABAAM4DAAASAAAuAACcANCHAM9DAAASANBXANABAAAyAABwAAA2ANKbANFDAAASANJBANIXAAAyAAA2AABwAACcANdHANOPAAAIANcDANVXANSBAAFKANUhAAHQAADQANXZAABOANbBANahAAEYAAA2AAIOAADgANvbANuDANnBANiXAAEaANkZAABOANmhAAEYAAA2ANthANqXAABAANsZAABOAAH-AAA6AADaANzPANyZAABOAACcAAAOAN2ZAABOAOqfAN5PAABoAOPXAN8hAAHQAOEDAN_BAAFKAODnAOCFAAASAACaAAE-AOOFAOJHAOIBAAAyAABwAONbAOMBAAAyAABwAAE2AAACAOdFAOchAOTBAAC6AOXbAOWDAAASAAAuAObHAOaDAAASAAAuAAE2AAA2AOpBAOkbAOjDAOihAAEYAAA2AAACAOoHAOnLAACkAADEAAE2AADAAPiHAO_XAOuhAAHQAO0DAOxBAAFKAOzFAAASAACaAO-FAO7PAO4LAAAgAO6BAAAyAABwAO9BAAAyAABwAAACAPPLAPCPAAAgAPKBAPJhAPGFAAC6APIDAAEYAAACAAA2APOFAPNDAAASAAAuAADAAPZFAPYhAPTBAAC6APXbAPWDAAASAAAuAADEAAA2APhBAPgbAPfDAPehAAEYAAA2AAACAADEAADAAABKATHPARULAPnHAAAgAQRJAPqZAAAoAP6FAPtDAAAmAPzhAPwBAAC6APyXAAHQAAAuAP1jAAB6AP5XAP4BAAAyAABwAAA2AP8jAAB6AP-fAABoAQKXAQBhAAHQAQJnAQIBAQHDAQGbAABYAAAqAADaAAA6AAIeAQQBAQPDAQOhAABeAAA2AADaAAH-AQTfAABoARTjAQwhAQXXAAHQAQhFAQaBAAC6AQcDAAC-AQgbAQfZAABqAAAuAAA8AQpbAQoDAQlBAABwAQnZAABqAADAAAACAQvBAQunAQtDAABwAAACAAIeAAByARCFAQzDAAC-AQ7bAQ6BAQ3XAAAyAQ5ZAABqAAC8AABGARBXARAnAQ_BAAAyAABGAAIeAABsARSBARLbARKDARHXAACGARJZAABqAAC8AAACARRnARQXARPDAAHYAAACAABsAAIeAAA6AABKASOFARXfAABoAR3jARaDAAC-ARkhARdBAAC6ARfXAAHQARjbARiZAABqAAAuAAA8ARoHARnJAAIQAAAYARwbARvBARsXAAAyARuZAABqAAISAAGKAR2XAR1nAR0BAAAyAAGKAAGIAABuASNHASMJASDhAR8BAAC6AR-XAAHQASADAAAWASCZAAFUAAAuASFZAAFUASLXASIBAAAyASKDAAAWAABwAAA2AAAYAADwATGJASRfAABoASpHASUjAAIQASehASXXAAHQASdDASaBAAGWAScZAAFUAAHEAADmASoBAShZAAFUASnbASmDASlXAAGUAAA2AADmAAAqAAHsATFjAS6hAStXAAHQAS1bAS0DASxBAABwASzZAABqAAHEAADmAS5BAS4DAABwAADmAACOATEBATDDAS-XAAHYATCbATBZAABqAAISAABuAADmAAA6AADwAAAYAVrJAT4LATLZAAAoATNjAAB6AT3bATghATRXAABAATXFATUDAAAAATWBAAC6AAAuATbHATafAACkAABSATfBATeDAABeAAAEAAGmATsDATjFAAAAATrfATmHAACkATqBATpXAABYAAA2AAH4AABSAT2fAT1BATwHAACkAT0FATzXAAAyAAA2AAAEAABwAABSAAAqAVqHAUxFAUOhAT9BAAC6AT_XAAHQAUFDAUCjAAC-AUEfAAHUAABSAUNbAUMZAUJfAABMAULjAABqAABSAAAuAAA8AUgjAURDAAC-AUTfAABKAUbbAUaBAUXXAAAyAUZZAABqAAC4AACoAUfXAUeBAAAyAACoAACwAUwfAUjDAAHUAUrbAUqBAUnXAAAyAUpZAABMAAA2AABwAUvXAUuBAAAyAABwAAFqAABSAVRjAU8XAU1hAAHQAU7DAU4BAAHYAU6fAABKAADQAADmAVIbAU_ZAABqAVHBAVGDAVDfAABKAVFhAABwAAC4AADmAAHEAVQBAVLfAABKAVPDAVOhAABwAACwAADmAACOAVpfAVehAVVXAAHQAVdDAVYBAABGAVcZAVbbAABMAACOAAHEAADmAVoBAVnDAViXAAHOAVmbAVlZAABMAAA2AAFqAADmAAHsAABSAAAOAW5HAW0jAWNFAV6hAVxBAAC6AVzXAAHQAV1DAAC-AV5bAV4ZAABqAAAuAAA8AV8DAAC-AWAfAV_LAACkAAAYAWIbAWHBAWEXAAAyAWGZAABqAAC4AACoAWMXAWLBAAAyAACoAACwAWzLAWQfAACkAWihAWTXAAHQAWbbAWaDAWXBAABwAWZZAABqAADAAAACAWhBAWgnAWfDAABwAAACAAICAAByAWyBAWrbAWqDAWnXAACGAWpZAABqAAC4AAACAWxnAWwXAWvDAAHYAAACAACwAAICAACqAAAYAW4fAW3LAACkAAAYAABSAAAIAeGJAZpLAYUHAW_fAACkAXBZAAAoAXDjAAB6AXpRAXYDAXHFAAAmAXJPAAAIAXPhAXMXAAHQAXOBAABeAAEiAXXBAXSTAAAYAXWbAXVXAABYAAA2AACAAABmAXaPAAAIAXoFAXhhAXeBAAC6AXgXAAHQAAAuAXjTAAAYAXnXAXmBAAAyAABwAAA2AAEeAX7FAX6nAXzhAXuBAAC6AXwDAAAmAXyXAAHQAAAuAX1DAAAmAX5XAX4BAAAyAABwAAA2AAIYAYTPAYSnAYJXAYAhAAHQAYIDAYHBAYETAAAOAYGbAABYAAAqAACKAAASAYRBAYMTAAAOAYQDAYPhAABeAAA2AAASAAAUAAIYAABSAY0FAYXDAAAmAYZZAAAoAYfhAYcBAAC6AYeXAAHQAAAuAYhjAAB6AYrRAYqPAYlfAADCAYpXAYoBAAAyAABwAAA2AAA4AYzfAYyXAYxnAYwBAAAyAABwAAIYAAA2AAFYAY2jAAB6AZORAY5ZAAAoAY9fAY8PAADCAAA4AZNDAZEhAZBXAAHQAZDBAABeAAH-AZMBAZHTAAAYAZLbAZKXAABYAAA2AAIMAAA6AADaAZofAZRZAAAoAZnnAZgXAZVhAAHQAZfPAZYTAABkAZeDAZdBAZcbAABYAAAqAACKAAASAAA4AZmBAZlDAZkhAABeAAA2AAASAAAUAAIYAAFYAeFTAbGRAaZPAZufAABkAZwHAAAIAZyjAAB8AZ0ZAABcAaIFAZ_hAZ-nAZ5BAAC6AZ7XAAHQAZ9DAAGyAAAuAAIeAaHbAaCDAADoAaGBAaFXAAAyAAA2AABwAACcAaSXAaLhAAHQAaRDAaQBAaPbAAA8AACcAAA6AADaAaYBAaXDAaWhAABCAAA2AADaAAH-AbFHAacfAAC2AaejAAB8AagZAABcAa0FAarhAakBAAC6AamXAAHQAaqDAapbAADoAAIUAAAuAazXAauBAAAyAayDAaxbAADoAAIUAABwAAA2Aa-XAa3hAAHQAa9DAa8BAa7bAAA8AAIUAABmAAEeAbEBAbDDAbChAABCAAA2AAEeAAEiAAA4AcgPAbvHAbKjAAFyAbchAbNXAAHQAbVFAbQBAAC6AbSDAAHSAbUZAAFuAAAuAbXZAAFuAbbBAbaDAABaAAASAAAUAbmDAbfZAAFuAblXAbiBAAHMAbkFAAHSAACKAAA2AboZAAFuAbuFAbtXAbsBAAAyAABwAAA2AAASAbxfAABkAcfjAcIhAb1XAAHQAb_FAb4BAAC6Ab6DAAC-Ab-bAb9ZAABqAAAuAAF6AcHDAcCBAABwAcGbAcFZAABqAAAUAACOAAASAcUFAcLDAAC-AcTBAcOXAAAyAcSbAcRZAABqAAG2AABuAAF-AceBAcdDAcYXAAHYAccbAcbZAABqAAG2AABuAAASAAA6AAFYAeEHAdVfAc6FAclDAAHUAcvhAcoBAAC6AcqXAAHQAcuZActbAABMAAF6AAAuAcxjAABKAc5BAc0XAAAyAc4ZAc3bAABMAAFsAAA2AABwAdEXAc9hAAHQAdDDAdABAAHOAdCjAABKAACKAAASAdGjAABKAdQBAdPDAdKhAABGAdOZAdNbAABMAAFsAAA2AAASAdUZAdTbAABMAACOAAAUAeDjAdshAdZXAAHQAdjFAdcBAAC6AdeDAAC-AdiZAdhbAABqAAF6AAAuAdrDAdmBAABwAdqZAdpbAABqAACOAAAUAAASAd4FAdvDAAC-Ad3BAdyXAAAyAd2ZAd1bAABqAAFwAAC4AACoAeCBAeBDAd8XAAHYAeAZAd_bAABqAAFwAAC4AAASAABmAABSAAA4AACSAk8RAfrTAeKjAAB8AeMZAABcAe6fAefhAeQXAAHQAeaFAeTBAAC6AeZDAeWPAABkAeYnAAGyAAE-AAAuAeeBAedDAABCAAACAADAAerFAeiPAABkAeqnAelDAAGyAepXAeoBAAAyAABwAAA2AAE-Ae5BAeuPAABkAe4DAezbAeyXAAA8AAA2Ae3LAe2HAACkAAA4AADEAAACAACaAfUFAfFhAfEnAe_BAAC6AfBXAAHQAfDDAAGyAAAuAAE-AfTHAfSPAfNDAfKbAADoAfMnAAGyAAE-AfRXAfQBAAAyAABwAAA2AAEgAABKAfqHAfpPAfiXAfZhAAHQAfhDAfgBAfdbAAA8AffLAAAOAADEAACaAAACAfoBAfnDAfmhAABCAAA2AAACAADAAAEgAABKAjBbAhOjAgdDAgEXAfxBAACGAfzhAABAAf1FAAC-Af9fAf8LAf5HAACkAf7PAABSAAA4AACSAgDHAgCPAgBLAAFmAACSAABmAAA6AgGFAAC-AgIZAABqAgcBAgTPAgMfAABSAgQHAgPLAAFmAACSAgShAABwAAC8AgbHAgaLAgXfAACkAgZhAABwAAHcAACSAAA4AADAAhNLAg2HAghfAACkAgjPAAFmAgthAgmXAABAAgsFAgpBAAC6AgrZAABqAAAuAAACAg1BAg0FAgxXAAAyAgzZAABqAAHcAAACAAGeAhAhAg5XAABAAg_FAg8BAAC6Ag-ZAABqAAAuAAACAhMPAhDfAABSAhLBAhKFAhHXAAAyAhJZAABqAAC8AAACAABGAAA4AACSAiMfAhthAhSXAABAAhgFAhVBAAC6AhfLAhYHAACkAhePAhbDAAEuAhdZAAESAAAuAAA4AACSAhsDAhrLAhkHAACkAhqPAhnBAACoAhpZAAESAADAAAA4AACSAAACAh9FAh8LAhxHAACkAh7PAh0DAAEuAh6BAh3XAAAyAh5ZAAESAAA2AABwAAA4AACSAiLBAiKDAiJLAiCHAACkAiIPAiFXAAEWAiHZAAESAAA2AAA4AACSAAACAACaAjAPAirFAiehAidnAiSBAAC6AiUXAABAAicHAibLAiYZAAEkAiaDAAE0AAAuAACSAABKAAE-AiqHAipLAiiZAAEkAikDAAE0AioBAinXAAAyAAA2AABwAACSAABKAi_HAi-LAivZAAEkAi3XAiyhAABAAi2BAi1DAAE4AAACAACaAi9BAi8DAi7hAAE6AAA2AAACAADAAACSAABKAAEgAkRPAkQZAjjFAjMhAjHBAAC6AjJXAAHQAjLDAAAwAAEoAjajAjPDAAAwAjZLAjSHAAEmAjUfAABSAjYBAjXXAAAyAAF4AABGAACSAjiXAjdDAAAwAjhnAjgBAAAyAABwAAAQAAE8AkPLAjmHAAEmAj8jAjxXAjqhAAA2AjuBAjtDAAAuAAACAjwfAABSAAA6Aj7BAj0fAABSAj6nAj5DAj4hAABwAAF4AAACAAAQAAEqAkOnAkHhAkAXAAHQAkGDAkFBAkEfAACoAABKAAEqAAACAkNBAkMDAkLXAAAuAAE8AAACAACaAAAQAACSAAEyAk7HAkWfAkVLAACkAACSAk6jAk5nAkoFAkhhAkcBAAC6AkeDAAC-AkgXAAHQAAEoAkjDAAC-AknXAkmBAAAyAAGeAACwAkwXAkvDAksBAAHYAkuhAAHQAABmAAACAk4BAk3LAk2DAk1hAABwAACwAAACAACSAAEqAAAQAAEgAAA4AAAkBENNA0-VArhTAlCnAAFAAoYFAlFLAACSAmDJAlQHAlJfAAFQAlLPAAA4AlNRAAAkAlPjAAFEAABSAlSjAAFEAluhAlVBAAGEAlhZAlYbAAEyAlaRAAAkAlgfAldXAAH2AlfDAAACAAIiAAGIAljDAAACAltXAlmbAABAAlsfAlpPAABkAlrRAAAkAAEkAACcAAAuAmCXAl1bAlyBAAEqAl0DAAACAABwAl3DAAACAmBfAmABAl7RAAAkAl9PAABkAl_ZAADAAAEkAABwAAGIAAIGAnNbAmiRAmHZAAAqAmJjAAB8AmbXAmMBAAEqAmUHAmPfAAFQAmRDAAASAmThAABAAABwAmafAmXhAABAAmZDAAASAABwAABKAmhhAmeBAAGEAmgDAAASAAAuAAA2AmofAmlPAABkAmnHAAFQAAAIAm-jAm1XAmsBAAEqAmuDAAFMAmwhAABAAm0HAmzPAAA4AACoAABGAm9hAm4DAAFMAm6BAAGEAm8ZAABqAAAuAAIGAnGhAnBBAAGEAnFHAnEPAAA4AABSAABKAnMXAnLHAnKPAAA4AABSAABKAAIGAn9HAnQfAAFQAnmhAnTBAAGEAnbDAnWRAAASAnYjAAFMAnaPAAA4AABSAnlXAnkZAnfRAAGuAnhPAAA4AnjjAAA2AABSAADEAABYAn8XAnxRAnqDAAASAnwZAntBAAAUAnvjAAB8AABwAADEAnzPAAA4An7jAn2DAAFMAn6BAn5ZAAIsAADEAACoAABSAAIGAoXfAoAPAABkAoWRAoDjAAB8AoNhAoGBAAGEAoIDAAASAoMXAoLZAAGuAADEAABYAoVXAoQDAAASAoUBAoTZAAAUAADEAABwAAEUAAAIAAGIApMjAobJAAFEAodRAAB8AofLAACSAoxbAoiZAABqAoqhAolXAABAAopBAooDAABwAAAwAAAyAowBAovXAouDAACGAAAwAAIGAAIIApHHApGDAo9hAo2BAABwAo4PAAA4Ao8XAo7ZAAA2AADEAAAyAo_PAAA4ApFBApEXApDZAAAuAADEAAIGAAIIAAAAApLPApKfAABkAAGIAAAIAqahApxfApQHAAFQApwDApZBApUJAAIoApWRAABCApYPAABkAAAIApvXApcPAABkApmJApfZAAH2AphLAACSApjRAAAkAplbAABAAAEkApuRAppZAAGuAprLAACSAptbAABAAADEAAAIAAAyAAEKAqZDAp8BAp1JAAIoAp3RAABCAp7HAp6PAAA4AABSAABKAqYXAqLJAqAZAAH2AqCLAACSAqEbAABAAqKHAqHPAAA4AqJRAAAkAABSAACcAqXHAqOPAAA4AqWRAqRZAAGuAqTLAACSAqVbAABAAADEAABSAABKAAAyAAEKArgBArFfAqeLAACSAquZAqpbAqiJAAEyAqkRAAAqAqmHAAFQAqoPAABkAAAIAqtDAqsXAAAuAAIGAAEKArEDArDXAq6bAqzHAAFQAq1JAAEoAq3PAABkAq5RAAA8AAAIAq8HAAFQArCJAq_PAABkArBRAAAkAAEkAADEAAA2AAAwArfXAreDArRbArKJAAEoArMRAAA8ArQHArPPAAA4AABSAABKArTLAACSArdHArWPAAA4ArcRArZJAAAkArbZAAAuAADEAABSAAGIAAEKAAIGAAIIAwDRArkJAAAkAuCfAsZHAroLAACkArqnAAC0AsCFArtDAAASAr3BArwhAAA6Ar2XArzZAAAUAr1bAAGMAADEAAIGAr5jAAFYAsBXAsAhAr9ZAAG2Ar_bAABAAADEAABwAAIiAsEjAAFYAsYDAsPhAsIBAAF-AsOXAsLZAAG2AsNbAABAAADEAAAyAsXBAsWXAsTbAAF8AsVZAAAuAADEAAIGAAIIAAEKAtbPAscjAABSAtAFAsxhAsgBAABmAsiLAAFeAsqZAslbAAESAsnDAAASAspXAAC4AABYAssDAAASAswXAsvbAABAAADEAAAuAszDAAASAs9XAs8BAs3bAAD6As5LAAFeAs7ZAAAUAADEAABwAs_nAAEGAAIGAtCnAAEGAtaDAtPhAtGBAACoAtOXAtJbAABAAtLLAAFeAtNZAAC4AADEAAAyAtZBAtYXAtTbAAEWAtVLAAFeAtXZAAAuAADEAAIGAAIIAAEKAuBLAtejAAFaAtgnAACeAtwFAtvbAtoBAtlXAACOAtnhAACYAAIGAtqDAAASAtuXAtthAABAAABwAAIiAAIkAt6BAt5DAt4bAt1XAAF6At3hAAGOAAIGAAIkAAEKAuAXAt_hAt-bAABAAAIkAAIIAAAyAAAOAvWjAuFLAAFaAu3bAuIZAABqAugFAuRhAuMBAACKAuODAAASAuQXAABAAAAuAuTDAAASAubXAuWBAACIAuaHAuZPAAA4AAFiAABGAufHAuePAAA4AAHeAAC8AuohAunDAukBAABwAumXAABAAAAyAAAwAuyBAutXAusDAACGAAAwAuxHAuwPAAA4AAHeAAC8Au2HAu1PAAA4AAFgAAFkAu_FAu6nAAIYAu-HAu9PAAA4AAICAAGIAvHPAvGDAvDHAAA4AvFnAAIYAAGIAAAAAvNhAvMZAvLnAAIYAAICAADEAvVBAvUXAvTZAvSnAAIYAAICAADEAACwAABiAwCHAvZPAAA4Av9bAv8LAvtFAvkBAvfhAACYAvhXAACOAvjnAACeAAIGAvmDAAASAvonAACeAvsXAvrhAABAAABwAAIiAvvnAACeAv3BAv2DAvzXAAF6Av1hAAGOAAIGAAEKAv7XAv6hAABAAAIIAAAyAAEcAwBLAwAnAACeAAICAAEcAABKAypLAwGnAACeAyQbAxVFAwifAwLPAAFeAwNHAACkAwhJAwYXAwRBAACOAwTjAAB6AwVDAAACAwXhAABAAABwAwaDAAACAwcjAAB6AwgBAwfhAACYAAIGAAIiAAAIAw0JAwljAAB6AwtXAwoBAACOAwqDAAACAwshAABAAABwAwvDAAACAwzhAwyBAACYAAIiAAIGAxEhAw3BAACYAw_jAw6ZAABqAw8DAAFoAw-XAABAAAAuAxDHAxCPAAA4AABSAABKAxUXAxHBAACOAxPDAxKjAAFoAxOHAxNPAAA4AABSAABKAxTHAxSPAAA4AACoAABGAAIGAxpjAxYZAABqAxgXAxbhAABAAxfBAxeDAACGAAAwAAIIAxoBAxjJAAB6AxnhAxmDAABwAAAwAAIGAAAyAx9hAxsXAABAAx8BAx7DAxwJAABeAx2HAxzPAAA4Ax1fAACkAABSAx6PAx5fAAFeAABKAAAIAAEKAAAyAyPBAyOXAyNDAyCJAABYAyIHAyFPAAA4AyHfAACkAABSAyMPAyLfAAFeAABKAAAIAAEKAAIGAAIIAyojAyhfAyaFAyVJAAB6AyXHAACkAyZPAAFeAAAIAycJAAB6AyeHAACkAygPAAFeAAAIAyjJAAB6AynPAymHAAA4AAIgAAICAAIaA09JAzkjAytnAAB4AzZbAywZAABqAzKFAyzDAAACAzFXAy2BAACUAy-HAy5PAAA4Ay7fAABKAy9hAABAAACoAzEPAzBfAAEgAzDhAABAAAGKAAAOAzJhAzIBAACaAAAuAAIGAzShAzRDAzOBAABwAzQXAABAAAAyAAAwAzYBAzXXAzWDAACGAAAwAAIGAAIIAzfPAzcfAAEgAzeHAAA4AAGIAzjHAzifAABKAAICAAAOA0wbA0lfA0GHAzpnAAC0Az3FAzsDAAACAzyXAzvBAAGMAzxhAABAAABwAz2BAz1hAAA6AAIGAAIiAz5ZAABMA0BBA0ADAz9XAABIAz_hAABGAAA2AAAwA0FXA0EhAABAAAA-AAAyA0kPA0JZAAHyA0XBA0QhA0NFAABmA0PDAAGeAAAwA0WXA0TDAAGgA0VFAAD6AAAwAAA2A0fFA0aDAAACA0eXA0dhAABAAABwAAAuA0jXA0ihAABAAAA-AAAyAAAOA0rhA0qHA0pPAAA4AABSAADwA0vHA0uPAAA4AABSAADwA04fA03nA00HAAC0A02PAAEGAAAOAAIaA08PA07HAAA4AADwAABSAAAYA5KnA2VJA1CjAAB4A1kRA1NfA1GHAAC0A1IPAACyA1KTAAHGA1MLAACeAAAOA1PTAAHGA1TZA1SbAAFIAADKA1bFA1WLAACeA1aHA1ZPAAAIAABQAACMA1jPA1iDA1fLAACeA1hHAAAIAACMAAAwAABQA2UZA1nbAAFIA11hA1uBA1rFAAG8A1tDAAHKAAASA1wXAAHmA10DA1zFAAACAAAyAAEaA2DFA2CXA15DAAACA1_fA18HAAC0A1-BAADAAABwA2BBAADAAABwAAHIA2TBA2STA2NfA2IHAAC0A2MDA2LXAAAuAAHIAAASA2RDA2QXAAAuAAHIAAASAADKAACKAABOA2XLAACeA4TTA3IbA25RA2cjAAB8A2kfA2fPAABkA2hHAAC0A2jZAAAqAAFUA2mZAAAqA20FA2vhA2qBAAG8A2uHA2tPAAAMAABQAABKA2zHA2yPAAAMAABQAABKA24PA23HAAAMAABKAABQA2_fA28PAABkA2-HAAC0AAAIA3HZA3CjAABqA3GPA3FHAAAMAABKAABSAABOA4SRA33FA3iHA3NfAAC0A3PDAAGyA3ZBA3ShAAG8A3YZA3VXAAG-A3XjAAB8AAEUAADEA3hXA3gZA3dhAAGuA3fjAAB8AABwAADEAABYA3kjAAB8A3uhA3nBAAG8A3tZA3sPA3rfAABkAABKAAAcAADEA32XA31ZA3yBAAG-A30DAAGyAABwAADEAAEUA4LHA36fAAC0A4KDA39jAAB8A4JZA4EBA4BXAAAuA4DhAABCAAEUA4IhA4HXAAGuAAAyAAGwAADEAAAAA4RPA4OfAABkA4QjAAB8AABKAAAcAAGqA5JbA5IZA4XjAABqA4ffA4aHAAC0A4eRA4dPAAESAAAOAAAYA5HHA4yhA4nBA4kFAAG8A4mDAADiAAEQA4pXAABAA4xDA4wPA4vFA4uRAAAEAAAYAAAyAAEcAAGoA4-BA49PA48RA47XA44DAAAuA46FAAGmAAEQAAGiAAAYAAEcA5GDA5FFA5EPA5DRAAAEAAAYAAEcAAEsAABwAABKAAFSAADKBAobA7dZA5OjAABqA7cRA6VfA5uXA5ThAABAA5pFA5eBA5XHAAGMA5ZLAACOA5bPAAESA5dTAAAqAAAOA5oDA5hHAAG0A5jLAAHgA5lPAAESA5nTAAAqAAAOAABwA5tBA5sDAAAuAAEKAAIIA5-DA55FA5yHAAG0A50LAAHgA52TAAAqA54PAAESAAAOA59hA58BAADiAAAyAAIGA6UBA6BPAAESA6JJA6EHAABMA6GLAADEA6ITAAAqAAAOA6TFA6ShA6NHAAA6A6PLAACYA6RTAAAqAAAOAAIGAAEKAAIiA63DA6YTAAAqA6mLA6fBA6cXAAAuA6ehAADiAAIGA6hFAAHgA6lhA6kXAABAAAAyAAIIA62HA61PA6qFAAAEA6whA6tBAADiA6vXAABAAAAyA60BA6zXAAAuAAIGAAIIAAEGAAEEA7bFA7KXA67TAAAqA7BLA6-BAACOA7AhAABAAABwA7JHA7IPA7FBAAGmA7HhAABAAABwAAEGAAEEA7MTAAAqA7SLA7RBA7QhAACYAAIGAAIiA7aHA7ZBA7YPA7XhAAGkAAIGAAEGAAIiAAEEAAEKAAIYBAnRA86jA7hTAAB8A8ZLA7kJAAB6A8EFA73PA7oDAAFoA7qHAAFmA7yXA7tBAACOA7vfAABSA7xhAABAAABGA72hA71BAACYAAAuAAIGA7_XA76BAACOA7-HA79fAACkAAEGAAFUA8DHA8CfAACkAAEGAAFUA8UPA8NXA8MDA8JBAACGA8LhAABAAAIIAAAwA8TBA8ShA8RDAABwAAAwAAIGAAAyA8YHA8XfAACkAAEGAAFUA85JA8wfA8hFA8eHAABKA8gPAABSAAAOA8pBA8oDA8lHAABKA8nPAABSAAAOAAAwA8vXA8sHAABKA8uPAABSAAAOAAAyA84HA81FA80PAAAIAAEGA83PAAAIAAEGAAEEAAFSA_YFA-bfA92XA9PBA9AHAAGMA9IJA9DLAACOA9FPAAGYA9HTAAByAAAOA9OPA9LTAABkA9NLAACOAAFSAAFUA9fHA9SLAACkA9YTA9VDAAFWA9XhAABAAABwA9eJA9bDAAACA9dhAABAAABwAAFSA9vPA9iTAABkA9oJA9lDAAACA9nhAABAAABwA9uLA9rDAAFcA9thAABAAABwAAFSA91JA9yDAAACA90hAABAAABwAAFUA-ahA-JBA96HAAA6A-CJA99LAACYA9_PAACqA-BTAACWAAAOA-IPA-FLAACYA-HTAABkAAFSAAFUA-ZDA-MJAAACA-SHA-PLAACkA-RTAAFWAAFSA-YPA-VLAAFcA-XTAABkAAFSAAFUAAAuAAA2A_XPA--XA-rHA-mBA-hTAAGGA-jLAACOA-lJAAAIAAFSA-oDAAAEA-qhAABAAABwA-9JA-0LA-vBAACOA-xDAAACA-zhAABAAABwA-8TA-3BAAByA-5DAAACA-7hAABAAABwAACMAABKA_WhA_FDA_CHAAAEA_EJAAACAABKA_VBA_OHA_JTAAGCA_LJAAAIA_NLAACYAAFSA_QLAACYA_UTA_TJAACWAABKAACMAAAuAAA2AABQBAiBBAhDBAAfA_thA_ePAACoA_mHA_hJAABGA_jLAACkA_lTAABCAAFSA_oTAABCA_sJA_rLAABeAAAOAAFUA__XA_wPAAEWA_4JA_zHAABIA_1LAABYA_3TAAA8AAAOA_-HA_7LAACkA_9TAAA8AAFSAAFUAAA2BAgPBAPXBAETAAA8BAKLBAHHAAE4BAJJAABYAABKBAOHBANJAAAIAAFSAACMBAfhBAYHBATJAAAIBAVLAAE6BAXTAABCAAFSBAaTAABCBAeLBAdJAABeAABKAACMAAA2AABQAAAwBAmXBAlhAABAAAA-AAAyAABOBEMTBDfRBCILBAtjAAB8BBTFBBMfBAxHAACkBA_hBA0BAACYBA2DAADmBA-XBA5JAAAYBA7PAABkBA9ZAAGuAAFUAAIiBBBDAADmBBLXBBEJAAAYBBKBBBHPAABkBBJZAAHEAAFUAABwAAIGBBOJAAAYBBSPBBRHAAAOAABKAAEGBBrPBBihBBXJAAAYBBhDBBaBAABCBBgXBBdfAABkBBfHAAAOAABKAAAyAAEKBBqBBBlHAAAOBBnJAAAYBBpfAABkAABKAAIIBCHfBB6hBB5DBBwBAABCBB4XBBzHAACkBB1JAAAYBB3ZAAGuAAFUAAAyAAEKBCGBBB9HAACkBB_JAAAYBCFDBCEXBCDZAAAuAAFUAAHAAAAWAAIIAAEGBC2PBCLfAABkBC1HBCOJAAAIBCkFBCZhBCSBAAGCBCUDAAAEBCYXBCXZAAGuAADEAABYBCjXBCiZBCdBAAGmBCfDAAAEBChjAAB8AABwAADEAAIGBC0DBCthBCoBAABCBCsXBCrZAAGuAADEAAAyBCzBBCyXBCxZAAAuAADEAAIGAAIIAAAAAAGIBDeHBDdfBC6JAAC2BDMFBC9DAAFWBDHXBDGZBDBBAAHCBDDhAAGuBDFjAAB8AABwAADEBDLBBDKhAAA6AAIGAABYBDcDBDVhBDQBAABCBDUXBDTZAAGuAADEAAAyBDbBBDaXBDZZAAAuAADEAAIGAAIIAAAAAAEGAAAcBELZBEKjBD9LBDkJAAB6BD4fBDrFBDoHAACkBDqPAABkAAAIBD3DBDyBBDvHAACkBDxPAABkAAAIBD0HAACkBD2PAABkAAAIAAASBD8HBD7PAAAOAAEGAAIcBEFHBEEJBEBfAABKBEDPAAFyAAEGAAGqBEJPBEIfAABkAAGIAAAcAAIYAABOAAAQBSlJBJmLBGbHBESfAACkBFMPBEVTAAAOBE9bBEYZAADEBEajAAB6BEsBBEhDBEehAABeBEgXAABYAAA2BErFBEoVBElhAADsBEnXAAEAAAA2BEqRAAAIAABOAAAwBE4FBEzDBEwVAAAWBEyRAAAIAABOBE3XBE2hAABAAABwAAAuBE8XBE7hAABAAAA-AAAyBE_RAAAIBFLVBFGFBFDnAAImBFFjAAB6AAIaBFIjAAB6BFKnAAImAAIaAADKBFOjAAB6BGaRBFRTAAAYBFzbBFUZAADEBFmFBFlVBFehBFZBAAB-BFbDAAASBFdXAABAAAAuBFgDAAASBFkXBFjBAAB0AABwAAA2AABQBFuBBFtDBFqXAABYBFshAABeAAA2AAAwBFyXBFxhAABAAAA-AAAyBGZVBGIFBF_hBF4BAAB-BF6DAAASBF-XBF9ZAADIAACAAADOBGHXBGCDAAASBGGBBGFZAAAUAACAAABwAACwBGYDBGRhBGMBAABeBGQXBGPZAADIAACAAAAyBGXBBGWXBGVZAAAuAACAAACwAABiAADcAADKAABSBGdjAAB6BIjfBHQPBGhRAADCBHJVBGkTAABkBHGbBG3FBGoDAAF2BGwhBGrBAABmBGtXAABABGvZAADEAAAuBG2BBGzXAAD6BG1ZAADEAAA2AABwBG5ZAADEBHBBBHADBG9XAABYBG_hAABeAAA2AAAwBHFXBHEhAABAAAA-AAAyBHInAAEGAAIaBHNbBHMZAADEAABOBHPTAABkAADKBH8RBHTTAAAYBH7bBHWZAADEBHqDBHhhBHaBAABeBHeFBHdVAAASAAA4BHgXAABAAAAyBHpXBHkBAABYBHoFBHnVAAASAAA4AAA-AAA2BH6FBHzhBHwBBHvVAAB-AAA4BHyXAABAAAAuBH5XBH4BBH3VAAB0AAA4AABwAAA2AAAwAAAKBIiZBH_bAADEBIhTBIgVBIRDBIEFAAEQBIMBBIHXAAAuBIJhAABeBILnAAFAAAIGBIQhBIPXAADIAAAyAAH4BIbBBIaFBIVhAAGEBIXXAAEwBIZnAAFAAAIGAAAEBIfXBIehAADIAABwAAGQAAA4AAAKAAD0BJlZBImbAADEBI8TBIpRAAAYBI7VBIuDBItnAAFAAAIeBI2BBI1FBIyhAAGEBI0XAAEwAAA0AADaBI6XBI5hAADIAABwAADMAAFYBJkPBJjRBJSXBJJDBJCBAAAuBJInBJFFAADGBJHhAADIAAA6AAIeBJRFBJQVBJNBAAAUBJPhAADIAABwAADKAADaBJcBBJbhBJanBJXFAAG8BJZDAABeAADaAAIeAAA0BJiDBJhFBJgVAAASAADKAAAyAADMAADqAAAKAACEBNmTBNlbBLARBJrjAAB8BKTfBJuHAAC2BJwPAABkBKSVBJznAAAQBKDFBJ8XBJ3BAAEqBJ5DAAASBJ7hAABAAABwBJ-DAAASBKCBBKBhAAGEAAIGAAIiBKLXBKKDBKHBAAA8BKJhAABAAAIIAAEKBKRBBKQDBKPhAABCAAIGAAEKAAAyAAA4BKVZAAAqBK_HBKqDBKnVBKaFAAASBKgBBKdXAAA8BKfhAABCAAA2BKinAAAQBKmXBKlhAABAAAA-AAAyBKpPAAAIAABQBK-FBK1hBKyBBKvVAAGEBKxPAAAIAABQBK0XAABAAAAuBK9XBK6VBK5BAAEqAABwBK8PAAAIAABQAAA2AAAwAACEBNWVBLDnAAAQBMNfBLGPAABkBLuFBLZZBLKDAAH6BLSXBLNhAABABLPjAABqBLRBAAEqAABwBLUjAABqBLYBBLXhAAGEAAIGAAIiBLlXBLkHBLdBAAEqBLfDAAFOBLhhAABABLjjAABKAABwAAD0BLtHBLoDAAFOBLsBBLrhAAGEAAIGAAAuAAD0BL-ZBLxHAABMBL9DBL4BBL1XAAAuBL3hAADiAAIGBL8hBL7XAABAAAAyAAIIAAAEBMMDBMHBBMGHBMDXAABIBMFhAABGAAIGAAD0BMLXBMKhAABAAAIIAAAyAAAwBNVHBMwjBMRZAABqBMhFBMUDAAFMBMcXBMXBAAEqBMZPAAFyBMbhAABAAACoBMghBMfBAAGEAAAuAAIGBMphBMoDBMlBAABwBMnXAABAAAAyAAAwBMvBBMuXBMtDAACGAAAwAAIGAAIIBNEhBM7FBM6PBM1BAAGEBM3DAAAWBM5XAABAAAIiAABSBNDDBNCPBM_BAABaBNBXAABAAAAyAABSAAEKBNUXBNNBBNIFAAEqBNMDBNLPAABWAABSAAEKBNTFBNSDBNRPAAAWAABSAABwAAIIAAIGAAIeBNkZBNZjAABqBNffBNcPAABkBNeHAABMAAA4BNjHBNiPAAE2AABSAAFYAABOAAAGBSkbBQTHBPAZBNrfAABMBNtjAABqBORRBOQVBOBFBN4BBNzhAADkBN1XAAAUBN3PAAAIAADeBN6DAAASBN-XBN9hAABAAABwBOAPAAAIAADUBODPAAAIBOPDBOKhBOHBAADiBOJXAABAAAAyBOOBBONXAAAuAADeAADQAADgAACSBOpDBOehBOVBAADiBOdVBOcPBOZFAAAWBObXAABAAAAyAABSAACSBOoXBOhBAAAuBOnFBOmVBOlPAAAWAABSAACSAAHsAAD2BO_FBO0XBOthAABABOzPBOyVBOxBAAD4AABwAACSAABSBO-BBO9hBO4nAAG8BO8VBO7PAADyAABSAACSAAD2AAHuAADmBQSRBPrjBPqVBPFfAABKBPXFBPIDAAASBPQBBPLhAACKBPNXAACIBPPPAAAIAADeBPWXBPTPAAAIBPVhAABAAADYAAAuBPhXBPgDBPbBAACGBPdhAABABPfPAAAIAADQAAAwBPpBBPoDBPlhAABwBPnPAAAIAADeAAAwAAAyAACSBPtPAAAIBQRfBQAXBP_VBP4FBPzBAAIqBP1DAAASBP3hAABAAABwBP-DBP7BAABIBP9hAABAAAA-AAAwAACSBQKBBQJhBQGFBQFVAAB2AACSBQIDAABGAAAwAAA2BQQFBQPDBQOVAAASAACSAAAuAAAyAABEAABUBRlfBRkPBQ5RBQ4VBQZZAAESBQbjAABSBQrFBQkhBQfBAABmBQhDAAASBQjXAABAAAAuBQqXBQnBAAD6BQpDAAASAABwAAA2BQzBBQyDBQvXAAEWBQxhAACoAAA2AAAwBQ3XBQ2hAABAAAA-AAAyAACSBRjVBROFBRNZBREBBQ_hAABmBRBXAAD6BRDjAABqAAD2BRGDAAHwBRMXBRJhAABABRLjAABqAABwAAHuAABUBRiZBRZXBRYDBRTBAAAuBRVhAABABRXjAABqAAHsAADmBRhBBRgDBRdhAADiBRfjAABqAAD2AADmAAAyAABUAACSAAAOBSDjBR6hBRpZAABqBR5RBR4VBRxFBRuBAACKBRwnAAIYAAIeBR3DBR0BAABwBR2XAABAAAAyAAAwAACSAABUBSCVBR_RBR-nAAIYAAIeBSBZAABqAABUAACSBSjVBSiRBShZBSUFBSNhBSKBAADkBSMnAAG6AAIeBSTXBSQBAAAUBSSDAAASAABwAAA0BSgDBSbhBSYBAADiBSaXAABAAAAyBSfBBSeXAAAuAAA0AAA6AADaAACEAADwAACSAAAGBThbBTgZBSpjAABqBTNRBTMnBStTAAAqBSvVAAG6BS3fBS2LBSzHAACkBS1PAAESAAA4AACSBTFhBTEPBS_BBS8FAAG8BS-DAADiAAACBTDHBTCLAAEkAACSAABKAAEgBTLLBTKHBTJPAAEkAAEgAABKAACSAAE-BTfVBTenBTRTAAAQBTdLBTYHBTVPAAHiBTXfAACkAABSBTcfBTbPAAEGAAAIAABKAAAYAAE-AAAkAAAsBVPTBVOZBULRBTmjAAB8BT6hBT5nBTyFBTrBAAG8BTtVAAFABTvXAAGuBTxDAAGyAAEMBT4DBT1BAABCBT3XAAGuAAAyAAACAAE-BUKXBUFFBUEnBT_VAAFABUBBAAG-BUDDAAGyAABwAAE-BUJBBUIDAAAuAAACAACaAAD-BVNVBUOnAAFABVMjBUzFBUifBUTPAABkBUbXBUWBAAIsBUaHBUZLAACkAAAGAAAIBUdDAAFMBUhBBUghAAGEAAIGAAEMBUyHBUrXBUmBAAIsBUqPBUpLAAAOAAAGAAIEBUxhBUuBAAGEBUwDAAFMAAEMAAIGAAIeBVLDBVABBU3XAAAuBU7fBU6hAABwAAIGBU_HBU-hAABwAAIGAAIeBVGfBVFXBVEhAAA2AAIIAAAyBVKhBVJXAAA2AAAyAAIIAAACAAE-AAAkAAAsBXLVBXKRBWTjBWSZBVxPBVeFBVXfAABSBVZnAAIYBVdHBVcLAAFmAAAGAAIeBVwLBVhfAABSBVjHAAFmBVrhBVqDBVnBAABwBVpXAAA2AAAyAAACBVvBBVunAAIYAAIeAAA6AAAGBVznAAIYBWRHBWEXBV9FBV4BAAAUBV8LBV7fAACkAAICAAAGBWDDBWABAAAuBWChAAA2AAIIAAACBWQhBWLBBWIDAABwBWKFAACKAAACBWPDBWOFAAASAAAyAAEMAAIGAAAKAAAsBWvfBWuZBWtnBWmFBWdBBWahAAG8BWcXAAAUAAD-BWlLBWgPAAEGBWiDAAASBWkHAACkAAAKAAAGBWsLBWpPAAEGBWrHAACkAAAKAAAGAAE-AAAsBXJHBXIPBW3FBW2nBW1LAAImAAAGAAE-BXHDBXGZBW_BBW-LBW9nAAImAAE-AAAGBXFhBXELBXDnAAImAAE-AAAGAACaAAAsAAACAAFCAABKAAECAADKCJcdBqNNBb2JBa7bBZOTBXTVAADKBXVRAAECBYNjBXyfBXZHAABKBXbPAAFCBXtFBXeDAAACBXgZAAAsBXoBBXjhAACaBXlLAAAGBXnnAAE-AAImBXqLAAAGBXsnAAE-AAImBXvnAAE-BXxLAAAGAAImBX0ZAAAsBX2nAAE-BX-FBX5LAAAGBX9PBX8HAAAKAACkAAEGBYIBBYBLAAAGBYHPBYGDBYFHAAAKAACkAAASAAEGBYMhBYLXAAD-AAAUAAG8BYPZAAAsBYxPBYwnBYTHAAAKBYhXBYWhAAIGBYcBBYZDAAEMBYbFAAAyAAASBYgDBYfFAAACAACKAABwBYpFBYkDAAACBYoBBYnhAAIIAAA2AAAuBYvBBYsLAAAGBYufAAICAACkAAAUAAIYBZFFBY0LAAAGBZEfBZDHBY8hBY5BAAA6BY7nAAIeAAIYBY-DAAACBZCBBZBXAAAyAAA2AABwAAFmAABSBZNfBZMnBZJHAAIeBZLLAAAGAAFmAAIYAABSBZQZAAAsBaURBZTVAAAkBaTnBZWjAAE-BZwFBZZDAAACBZlBBZgfBZdhAAIIBZfXAAAyAAA2BZiXAAAyBZkhAAIIAAA2BZvXBZsfBZpHAAIeBZrhAAIGAABwBZuhAAIGAABwAAAuBaCfBZzHAAIeBZ7XBZ2hAAIGBZ6BBZ5DAAEMAAFMAAGEBaBBBZ-PAAIEBaALAAAGAAAOAAIsBaSPBaLXBaKDBaHBAAEMBaJhAAIGAAGEAAFMBaRBBaOHAAAIBaQLAAAGAACkAAIsAABkAAFABa6jBanhBaYXAAD-BaeFBabBAACaBadDAAACAAAuBagnAAE-BamVBalBBakDAABwAAGyAAG-AAFABapnAAE-BaxFBasDAAACBawBBavXAAAyAAGuAABCBa5BBa4VBa3XBa2DAAEMAAGyAAGuAAFAAAG8AAB8Ba9ZAAAsBb1jBbSRBbBVAAAkBbDnAAE-BbRTBbGLAAAYBbMHBbJfAABKBbLPAAAIAAEGBbQPBbPfAABSAACkAAHiAAAQBbUnAAE-Bb0TBbzVBbsfBbfhBbaLAACSBbcHAABKBbePAAEgAAEkBbhPAAEgBbnBBbkHAABKBbmLAACSAAEkBbrFBbqDAAACAADiAAG8BbuLAACSBbyHBbxPAAA4AAESAACkAAG6AAAqAABqBk2LBg3TBb6bAAAGBeMHBc7fBcejBb_VAACSBcBRAADwBcDZAACEBcRFBcGDAADaBcMhBcJBAAA6BcLXAAA0AAAuBcQBBcPXAAAyAABAAADiBcZhBcUXAAA0BcYBBcXDAABwAAASAAAUBcdBBccnAAIeAAG6AADkBcohBchVAACSBclRBckZAABUAABqBcnnAAIeAAIYBc6ZBcrRAABUBctVAACSBc1FBcwDAAAwBc0BBczXAAAyAABAAABwBc5BBc4nAAIeAAIYAACKAABqBc9PAAAOBdpRBdAVAACSBdWFBdDZAABUBdNXBdGBAAAyBdIDAADmBdMhBdLjAAD2AABqAADiBdPDAADmBdVBBdUhBdTjAAHsAABqAABAAAAuBdYZAABUBdiBBdhDBdcXAAHuBdghBdfjAABwAABqAABAAAHwBdohBdnXBdmjAAD2AABqAAD6AABmBdrVAACSBeLZBeKjBd7FBd0BBdxXAAAyBdzhAAA-AABABd2DAAAwBd6XBd5hAAA2AACoAAEWBeDhBd-XAAA2BeCBBeBDAABwAAASAAD6BeJBBeIDBeHXAAAuAABAAAASAABmAABSAAESBfgZBePRAABUBe3jBe2PBeTfAABEBelXBecBBeXFAAAyBeZDAAAuBebVAACSAAASBeehAAA2BeiFBehDAAAwAABGBekVAACSAAB2BenVAACSBevFBeqDAAAwBeuBBethAAA-AABAAABIBe1BBe0DBezhAABwAABAAAASAAIqAAAIBe5VAACSBfffBfOFBfFXBe-BAAAyBfADAAAwBfEhBfDPAADeAAAIAABwBfHDAAAwBfNBBfMhBfLPAADQAAAIAABAAACGBfeDBfXBBfSXAAAuBfWPBfVhAADYAABAAAAIBfdhBfcXBfbPAADeAAAIAACIAACKAAASAABKBg2fBg1jBgSRBf7DBfmFAADmBfyXBfpBAAHuBfrhAAD2BfxnBfuVAACSBfwPAABSAADyAAG8Bf6hBf1PAABSBf3VAACSBf5BAABwAAD4AABABgHhBf-XAAD2BgGBBgBFAAHsBgDVAACSBgFPAABSAAAWAAAuBgRBBgKVAACSBgMPAABSBgQFBgPXAAAyAABAAAAWAADiBgUVAACSBgkFBgjPBgYDAADgBgehBgbBAADQBgdXAADeAAAuBgiBBghXAAAyAABAAADiAAAIBguBBgtDBgqXBgpPAADUAAAIBgshAABwAABAAAASBg0hBgzXBgyPAADeAAAIAAAUAADkAABqAABMBg5bAAAGBjfRBhKVBg9ZAABOBhJjBhEfBhBHAAFYBhDPAABSAAE2BhIPBhHHAAA4AABMAABkAABqBjenBiVfBhOHAAIeBh0jBhhhBhSXAAIGBhaBBhVFAAIIBhXDAABwBhZPAABSAAAWBhgFBhdDAAEKBhfPAABSAABWAAEqBhrFBhkDAAEKBhmPAABSBhqBBhpXAAAyAABAAABaBhtPAABSBhzBBhyDBhxXAAIiAABAAAAWAAGEBiUZBiFFBh-hBh5BAAIIBh7XAAIGBh9DAAAwAACGBiADAAAwBiEBBiDXAAAyAABAAABwBiTDBiMXBiJhAAIGBiLBAAAuAAGEBiSBBiRPBiQhAACoAABAAAFyAAEqAAFMAABqBjdPBi2FBinZBiaDAAAwBigBBidXAAAyBifhAAIIAABABiiHAAD0BimXBilhAAIGAABGAABIBi1HBiqDAAAEBiwBBithAAIIBivXAAAyAABABi0XBizhAAIGAADiAAAuAABMBjMZBjBXBi6HAAD0BjADBi9BAAAuBi_hAAIGAAGEAAFOBjDHAAD0BjLBBjKDBjJhBjIjAABwAABKAABAAAFOAAEqBjcDBjVXBjUjBjRBAAIiBjThAAIGAAGEAABqBjbhBjajBjZBAABwAAEqAABqAABAAAH6AABkAAAQBk1jBkOfBkNZBjkHAACEBj6DBjnFAAAwBjxhBjqXAAA2BjuVBjtPAABQAAAIBjwBAABwAAEqBj1BBj0XAAAuAABABj5VBj4PAABQAAAIAAGEBj-VBj9PAABQAAAIBkMFBkHBBkGnBkDXAAAyBkFhAAA-AABAAAAQBkLXBkKhAAA2AABCAAA8AAASAAAqBk0HBkzPBkSVAAA4BkynBkjFBkcXBkXBAAAyBkZDAAEKBkbhAAIGAABCBkeDAAEKBkiBBkhhAAIIAABAAAA8BkrXBkqDBknBAAIiBkphAAIGAAGEAAASBkxBBkwDBkvhAABwAABAAAASAAEqAAAQAABkAAC2AAB8BoCHBoBjBl8fBk7ZAACEBl7bBlmTBk_PAAAKBlBRAADqBlTXBlKBBlFDAADMBlHFAAAyBlJVAADKAAASBlMhAAA0BlOnAAIeBlSFBlRDAADaAABeAAG8BldDBlWFAADaBlYVAADKBlcBBlbhAABwAADIAAAUBllBBlgnAAIeBlkFBljhAAA6AADIAADGAAAuBl6RBlpVAAFYBl3DBlwBBltXAADMBlvhAABwAADIBlyFAADaBl2hBl1XAAA0AAEwAAGEBl5nAAIeAAFAAAAYAADEBnQPBmlRBmAZAAD0BmkbBmDTAAAKBmFVAAA4BmVDBmMBBmJXAAGQBmLhAABwAADIBmOFAAAEBmUhBmTXBmSnAAIGAAFAAAEwAAGEBmjFBmcBBmZhAAH4BmbXAAAyAADIBmiXBmhhBmgnAAIGAAFAAABeAAAuAAEQAADEBnPTBmobAAAKBnOZBm7DBmsFAAAwBm0hBmvXAAA2BmxBAABwBmzVAAA4AAB0Bm4BBm3XAAAuAABABm6VAAA4AAB-BnFhBm-XAAA2BnEBBnBFAAA-BnDVAAA4AAASAABYBnNBBnKFBnJXAAAyAABABnMVAAA4AAASAABeAADEAAAYBoARBnZVBnWbBnVTAADKAABkBnYZAABOAADEBn_TBnebBndnAAIaAAEGBnuFBntZBnmBBnjXAAAyBnlhAAA-AABABnoDAAAwBnsXBnrhAAA2AABeAABYAADEBn-DBn3hBnyBAABwBn2XBn1ZAAA2AADEAAD6Bn9BBn8XBn7ZAAAuAADEAABAAABmAAF2AABkAADCAAB6BqMfBpTPBpSjBoHRAABSBpRTBowbBoLVAADKBodFBoODAADcBoWhBoRBAABiBoTXAACwBoVZAACAAAAuBocBBoZXAAAyBobZAACAAADIAABeBonhBogXAACwBomDBojBAABwBolZAACAAAAUAAASBovBBouDBorXAADOBotZAACAAADIAAASAAB-BpQZBo_FBo4BBo1XAAAyBo3hAAA-AABABo6DAAAwBo-XBo9hAAA2AABeAABYBpBVAABQBpJhBpIDBpFXAAA2BpHBAABwAAB0AAASBpPBBpODBpNXAAAuAABAAAASAAB-AADEAAAYAAB6BqLTBpkbBpjRBpYVAADKBpeFBpdjBpcnAAIaAAImAAB6BpinBphjAAIaAAB6AAImAAAIBqKZBqJjBp4BBptFBpqXAAAyBpshAAA-AABABpzDBpwXAAAuBpyhAABwAABABp3VBp2RAABOAAAIAAAWBqEDBp7FAAAwBp_VBp-RAABOAAAIBqDhBqCXAAA2AAEAAADsBqIhBqHXAAA2AABYAABeAAB6AADEAAAOAACkB5dVB1SnBt1bBqSTAAAQBrARBqVZAABOBqXjAAIYBqlLBqeHBqbPAAAcBqdfAAGIAABkBqgJAAGqBqkfBqjPAAEGAAFyAABKBq_JBqsfBqpHAAIcBqrPAAEGAAAOBq6FBqvDAAASBq1BBq0HBqzPAAAIAABkAACkBq5HBq4PAAAIAABkAACkBq-HBq9PAAAIAABkAACkAAB6BsYLBrrPBrEHAAAcBrGfAAEGBrqJBrZFBrKDAAAABrShBrNBAAIIBrPXAAIGBrRZAADEAAAuBrYBBrVXAAAyBrXZAADEAAGuAABCBrpDBrgXBrdBAABYBrfhAAIGAAA6BriZAADEBroBBrnhBrmjAABwAAB8AAGuAAHCAAFWAAC2BsXfBruHAAGIBsWJBsBFBryDAAAABr6hBr1BAAIIBr3XAAIGBr5ZAADEAAAuBsABBr9XAAAyBr_ZAADEAAGuAABCBsNhBsEXAAIGBsGZAADEBsMBBsLDBsKjAABwAAB8AAAEAAGmBsVBBsUDBsRXAABYBsTZAADEAAGuAAAEAAGCAAAIAABkBt0jBtPFBs4PBsdfAAEGBsrhBsgBAAIIBsqHBspJBskDAAAWBsmXAAHABsoZAAFUAAAuAAAYAACkBstDAAEKBs3BBswXAAAyBs2HBs1JBs0ZAAFUAAGuAAAYAACkAABCBtChBs7BAAIIBtBHBtAJBs_fAABKAABkAAAYAAAOBtOJBtFDAAEKBtNBBtIXAAAyBtMfBtLHAABKAAAOAABkAABCAAAYBtXfBtWJBtTPAAEGBtVHAABKAAAOAAAYBtzHBtmhBtlDBtcXAAIGBtkJBtfBAABwBtjPBtiZAAFUAAHEAABkAAAYAADmBtyBBtxDBtqXAAIiBtwJBtvPBtuZAAFUAAGuAABkAAAYAADmAACYAACkAAB8BzBZBt4RAABOBxmjBvJFBuABBt9XAAAyBt_hAAA-AABABuCDAAAwBukfBuFPAABQBuXXBuIhAAA2BuQHBuPTBuMLAACMBuOJAABKAABeAABCBuWJBuVLBuUTAAFSAABCAAE6AAAIBujTBueLBubHAACMBudJAAFSAAAIBuiHBuhJAABKAABYAAE4AAA8Bu4hBunXAAA2Bu3PBuwJBurHAAFUBuvLBuuTAAFSAAA8AACkBu2HBu1LBu0TAAAOAAA8AABYAABIAAEWBvIPBvBHBvATBu9JAAFUBu_LAAAOAABeAABCBvHJBvGLBvFTAAFSAABCAACkAABGAACoBwHfBvMPAABQBvmXBvPhAAA2BvhDBvSBAAAuBvaHBvZLBvWTAACMBvYJAABKAACWAACYBvgTBvfJBveLAAFSAACYAAAIAAGCBvlHBvkJAABKAAACAAAEBv6HBvpJAABKBvzLBvsTAACMBvyBBvxDBvwhAABwAABAAAACAAByBv5BBv4DBv3hAABwAABAAAACAACOBwABBv_DBv-hAABwAABAAAAEBwGTBwFLBwEJAAFSAAAIAACOAAGGBwtXBwKhAAA2BwcBBwNDAAAuBwbJBwWHBwRPAAFUBwVLBwUTAAFSAABkAAFcBwaLBwZTAAFSAAFWAACkAAACBwsHBwlJBwgPAAFUBwkLBwjTAAFSAABkAACYBwrLBwqPBwpTAAAOAACWAACqAACYAAA6BxVBBxGHBw3PBwyJAAFUBw2DBw1hAABwAABAAAACBxFTBxAJBw7LAAFSBw_DBw-hAABwAABAAAFcBxEDBxDhAABwAABAAAACAABkBxULBxPTBxKJAAFSBxODBxNhAABwAABAAAACBxTDBxShAABwAABAAAFWAACkBxlHBxeJBxZPAAFUBxdTBxcLAAFSAACOAABkBxkLBxjPBxiTAAAOAAByAAGYAACOAAGMBzATByJLBxqJAAFSBx0fBxtHAAEEBxxFBxwPAAEGAAAIBxzPAAEGAAAIByEFBx9BBx4XAAAyBx8HBx7PAAAOAABSAABKBx_DAAAwByDHByCPAAAOAABSAABKByIHByHPAAAOAABSAABKBy_JBygFByRPByOHAAFUByQfAAEGAACkByZXByUBAAAyByWhAAIGByYDAAAwAABwBybDAAAwByfBByehAAIIAABAAACGByuPBynXBykHAAFUBymfAAEGAACkBytBByqHAAFUBysfAAEGAACkAACOBy-DBy9HBy2XByzhAAIGBy1BAAAuAACYBy8BBy7fBy6hAABGAABAAABSAACOAAFmAAFoAAB6AAB8B1RjBzERAAIYB0MfBzrDBzIFAAEKBzaXBzZTBzULBzNHAAEEBzPBAAIiBzRPAAEGBzThAAIGAAGkBzWBAAIiBzYhAAIGAACYAAAqBzqTBzlLBzeHAAEEBzgPAAEGBzkBBzjhAABwAABAAAGmBzpBBzohAABwAABAAACOAAAqB0LTBz-LBzvHAAEEBzxPAAEGBz9FBz4hBz1BAAIIBz3XAAIGAAAuBz8BBz7XAAAyAABAAADiAAAEB0GBB0FFB0ChAAIIB0EXAAAyAABAAAHgB0KXB0JhAAIGAADiAAAuAAAqB00XB0lDB0QBAAIiB0kPB0dJB0UFAAEKB0WhAAIGB0cHB0bLB0aTAAAOAAAqAACYAAA6B0jHB0iLB0hTAAAOAAAqAADEAABMAAESB0rFB0ohAAIGB0qBAAAyAADiB0zHB0yLB0xTB0wPAAAOAAESAAAqAAHgAAG0B1QhB07FB04BAAIIB06DAAEKAAAuB1HBB0-DAABwB1GHB1FLB1EPB1DTAAAOAAAqAAESAAHgAAG0B1PHB1OLB1NPB1MTAAAOAAAqAAESAACOAAGMAABAAABqB4IJB4HLB2MTB1XbAADKB1ZZAAFSB2LjB2EfB1dHAABKB1zhB1oBB1hDAABwB1jFAAEsB1lPAAEcB1nRAAAYAAAEB1qPAAEcB1sRAAAYB1uXAAGiB1yDB1xFAAEQAAGmAAAuB1_BB1-XB13DAAGoB15PAAEcB17FAAAyB19RAAAYAAAEAABAB2DFB2CDAAEQAADiAAG8B2KHB2HRAAAYB2JPAAAOAAESAAC0AABqB3YbB2PRAAGqB2rFB2YHB2TPAAAcB2XfB2WjAABKAAB8AABkB2qfB2bDAAAAB2pjB2eZAADEB2kBB2hhAAGwB2jXAAAyAAGuB2oXB2nhAAEUAABCAAAuAAB8AAC0B3BHB3AjB23hB2wXAAEUB2yZAADEB22BB21DAABwAAGyAAG-B2_BB26ZAADEB28PAAAcB2-fAABKAABkAAG8AAB8B3XfB3WDB3NBB3GXAABYB3IZAADEB3MhB3LjAABwAAB8AAGuB3VhB3QZAADEB3UXB3TjAAEUAAB8AAG-AAG8AAGyAAC0B3oRB3jfB3cZAABOB3ijB3fPAABSB3hHAABKAAAMAABqB3nPB3mHAAAIAAC0AABkB4GjB3_fB3-ZB3xFB3uPAABQB3wHAABKAAAMB33hB30HAABKB32PAABQAAAMB39BB36HAABKB38PAABQAAAMAAG8AAAqB4FPB4EHB4DZAAFUAAAqAAC0AABkAAB8AACeB5cjB47RB4MZAABOB46bB4thB4gFB4RBAACKB4TTAADKB4ZfB4WDAAASB4YXAAHIAAAuB4fHB4cDAAASB4eXAAHIAAAuAAC0B4iXAAHIB4sDB4nfB4mBAABwAADAB4rHB4qBAABwAADAAAC0AAACB41BB40XB4xDAAEaB4zFAAAyAAACAAHmB45FB44DAAASAAHKAAG8AAFIB5TfB5STB5PZB5IFB5BPAABQB5DDAAAwB5HLB5GHAACMAAAIAACeB5OLB5LHAACMB5NPAABQAAAIAACeB5RbAADKAAFIAAHGB5bHB5aPB5ZTB5YLAAAOAACeAAHGAACyAAC0AAB4CC7TB-aRB71LB5iJAAAYB68jB5xbB5qfB5nPAABSB5pHAADwAAA4B5snAAIaB5wHB5vPAAAOAAEGAAC0B59fB54hB51HAADwB53PAABSAAA4B56HAADwB58PAABSAAA4B6dHB6APAAAOB6cZB6PBB6IFB6FXAAAyB6HhAAA-AABAB6ODB6LXAAAuB6NhAABwAABAAAACB6XhB6SXAAA2B6WDB6VFAAAwAAD6AAGgB6bFB6aDAAAwAAGeAABmAAHyB67nB6uFB6tZB6mBB6jXAAAyB6lhAAA-AABAB6oDAAAwB6sXB6rhAAA2AABGAABIAABMB66DB61XB6yBAAIiB60hAAIGAAA6B65BB64hAABwAABAAAGMAAACAAC0B70nB7JbB7EPB7BHAAAOB7DfAAICAABKB7IfB7HHAAGIAAA4AAEgB7zZB7aFB7ThB7OBAAIIB7QXAAIGB7SDAAAwAACGB7VDAAAwB7ZBB7YXAAAyAABAAABwB7yDB7hXB7ehAAIGB7gBAAAuAACaB7xBB7qHB7lPAAAOB7pfB7ohAAGKAABAAAEgB7wPB7vfB7uhAACoAABAAABKAAA4AACUAAACAABqAAB4B-ZnB8QbB75jAAIaB8BfB8AJB79PAAICB7_HAAIgAAA4AAB6B8JFB8IJB8HHB8GPAAAIAAFeAACkAAB6B8PJB8OHB8NPAAAIAAFeAACkAAB6B9MFB85jB8mhB8VBAAIIB8XXAAIGB8ZDAAEKB8lJB8gHB8dPAAAIB8ffAABKAAFeB8kPB8jfAABSAACkAAA4AABYB84XB8pBAAAyB8rDAAEKB83JB8yHB8vPAAAIB8xfAABKAAFeB82PB81fAABSAACkAAA4AABeAABAB9LZB9EXB89BAAAyB9DJB9AhAAIGB9CDAAAwAABwAAB6B9KhB9HBAAIIB9JDAAAwAACGAABAAABqB-AfB9vJB9ghB9RXAAIGB9fBB9YDB9VHAABGB9XPAACoAAA4B9ejB9bHAABKB9dPAABSAAA4AAFoAACOB9uBB9njB9kHAABKB9mPAABSAAA4B9tZB9sDB9rXAAAuAABAAAFoAABqAACYB9_jB94XB93DB90hAAIGB92BAAIiAACYAAACB9-BB99DB98hAABwAABAAAACAACOAAB6B-YPB-XHB-EJAAAIB-OXB-NDB-MjB-JBAAIiB-LhAAIGAACYAAB6AAACB-WBB-VjB-UDB-ThAABwAABAAAACAAB6AACOAACkAAFeAACeCC6JCAdfB_KjB-fHAABKB_JPB-mbB-jLAAEcB-lnAAICAACeB-oLAAEcB-4FB-3nB-wBB-tXAAAyB-vhAAIIAABAB-yDAAEKB-2XB-1hAAIGAAGOAAF6AACeB_CBB_BDB_AnB-9XAAIiB-_hAABwAABAAACeAAASB_IhB_HXB_GnAAIGAACeAACOAACYAAA4CAcLB_rbB_kFB_dPB_YhB_RBAABiB_TXAACwB_VZAADEB_XnAAICAAIYB_aZAADEB_cnAAICAAIYB_fDAAAAB_jHB_inAAGIAAIYAAA4B_qnB_nHAAGIB_pPAAICAAA4AAIYCAbZCAEFB_9hB_0BB_xHAAFkB_zPAAFgAAA4B_6XB_3HAAC8B_5PAAHeAAA4B_8DAAAwAACGB__DAAAwCADBCACXAAAyAABAAABwCAUhCATDCAMXCAJHAAC8CALPAAHeAAA4CASBCAPHAABGCARPAAFiAAA4AACIAAASCAaBCAZDCAYXAAAuAABAAAASAACKAABqAAFaCCHHCBGPCAhLAAAOCBFjCBEnCA1FCAsBCAnXAAAyCAphAAIICArbAAIkAABACAuDAAEKCAwbAAIkCA0XCAzhAAIGAAGOAAF6CA3bAAIkCA_BCA-DCA7XAAIiCA9hAABwAABAAAASCBDXCBChAAIGAACYAACOAACeAAFaCCGjCBjFCBinCBLDAAEKCBXhCBOBAAIICBQXAAIGCBWbCBVLCBUZAADEAAAuAAFeAAEWCBhBCBaXAAAyCBgbCBfLCBeZAADEAAC4AAFeAABAAACoAAEGCBzhCByDCBpXCBonAAIGAAEGCBrBAABwCBxbCBwLCBvZAADEAAAUAAFeAAD6AAASCCFBCCELCB9ZCB8DCB5XAAAuCB7bAADEAABAAAASCCDbCCCDCCBXAABYAAC4AAASAAESAAFeAABmAABSCC5LCC4nCChFCCgjCCNDAAEKCCXhCCQBAAIICCSXAAIGCCWbCCVZAADEAAAuAAF8CCfBCCaXAAAyCCeZCCdbAADEAABAAAG2AAF-AAFYCC3DCCuBCCtjCCmXAAIiCCohAABwCCsZCCrbAADEAABAAAG2AAFYCC2hCCxXAAIGCC1ZCC0bAADEAAGMAAAUAAA6AAASAAC0AACkAAAkCJbnCGGFCFTjCEGhCDBBAAIICDdfCDEXAAIGCDGDAAEKCDUbCDTLCDKHAAGICDSPCDNRAABSCDRJCDQZAADEAAAuAAAkAAA4AACSCDcJCDbRCDYHAABKCDaPAABSAAA4AAA8AAEoCEFLCD2ZCDhDAAAwCDjXAAA2CDtbCDsHCDnJAADECDrPCDqRAAEkAAAkAABkAAFQCD1HCD0JCDzPCDyRAAAIAAA8AABkAAEoAAFQCD8bCD5DAAEKCD7XAAIGAAAuCEEJCEDRCECHCEBPAAAIAABkAAFQAAAqAAEyAACSCEwfCEJDAAEKCEnBCEMXAAAyCEaJCEPHAABKCEZPCESRAABSCEYZCEXLCEWbAADEAABAAACSAAGuAAA4CEmZCElLCEkbCEfHAACcCEjPCEiRAABSAAAkAAA4AABAAACSAAH2CEvJCEuRCErHAABKCEtPAABSAAA4AABCAAIoCFSHCEzDAAEKCFLBCE2XAAAyCFKPCFBJCE6RAAAICFAZCE_LCE-bAADEAABAAACSAAGuCFJZCFILCFHRCFGbAAEkAABAAAAkAACSAAH2AABkCFRJCFQRCFPPAAAIAABkAABCAAIoAAFQCGFJCGERCGDLCFybCFdHCFaPAAAICFcfAAGIAABkCFfDAAAACFphCFoPCFjBAAIICFlXAAIGCFnZAADEAAAuAAA4CFxBCFwPCFtXAAAyCFvZAADEAAA2AAA4AABwCGCZCF7hCF2BAAIICF4XAAIGCF6DAAAwAACGCGBXCF-BAAAyCGADAAAwAABwAABAAABqAACSAAB8AAFECJaLCIdJCHUbCGlHCGMfAAGICGkPCGPRAAAICGjjCGahCGTXAAEUCGZDCGWBAABwCGYZAADEAAAUAAASCGiBCGhDCGeXAABYCGgZAADEAAGuAAASAAGEAAB8AABkCHTfCG-hCGpXAAIGCG1RCG0PCGtjAABSCGzDCGwBAACoCGyZAADEAAIsAAFMAAA4CG9DCG4ZAADECG8BCG7jAABwAAB8AAAUAAASCHSBCHLDCHCXAABYCHEZAADECHKRCHJPCHIjAABSAAA2AAA4AAGuCHRRCHQjCHPPAABSAAA4AAFMAAASAAGEAAFQCIARCH7fCHmjCHfhCHaXAAIGCHcHAABKCHePAABSAAA4CHlBCHiHAABKCHkPAABSAAA4AAGECHwXCHphAAIGCHvDCHuBCHtZAAAuAABqAAGEAAFMCH6BCH5DCH4hCH1HAABGCH3PAACoAAA4AABAAAFMAAEqCH_PCH-HAAAIAAFQAABkCIcZCIbjCIKXCIFhAAA2CIJBCIIDAAAuAAASAAGECIaBCITHCIOfAABKCIShCIRDAABwAAASAABACIZfCIYDCIXhAABwAABAAAASAAFQAAEqAAB8AAAqCJRHCJQjCI1hCIiXAAIGCIwbCIvDCImfAAGICIoBAABwCIuRCItPCIsZAAEkAADAAABkAAAkAAACCI0BCIzDAABwAAACAAEqCJPBCJEZCJDDCI6XAAAuCJCbCI9fAACcCJBPCJARAAEkAAAkAABkAABAAAACCJObCJNRCJIfAAGICJMXCJLDAAIiAAACAAH2AAAkAAEyAAGEAAFECJZfCJYPCJXRCJWjAABSAAFEAAAkAAA4AAFQAACSAAFACiCNCXhVCQWJCJhRAAAkCOzTCLebCKPPCJmHAAA4CKMfCJpjAAEgCJrnAAAQCJ9FCJ2XCJvBAAEqCJxLAACSCJzDAAACCJ1hAACwAABwCJ4DAAACCJ8BCJ7hAABmAAHQAAHYCKFhCKEDCKBXAACwCKDBAAGeAAAyAAC-CKLBCKKDCKJXAAEoAAHQAAC-AAC6CKOLAACSAACkCKRZAAEyCK_FCKULAACSCK-HCKpjCKYnAAAQCKghCKbBAACaCKdDAAACCKfXAAE8AAAuCKoXCKjDAAACCKlBAAEqCKnfAABKAACoAAHQCK1XCKsBAAEqCK0fCKvnAAAQCKxDAAACCKzhAAF4AABwAABSCK9hCK6BCK5fAAA6AABSCK8DAAACAAAuAAA2AAEmCLXhCLKjCLDXAAE8CLJDCLGnAAAQCLIBAABwAAAyAAAwCLWDCLNLAACSCLVHCLUfCLRBAABGCLTXAAF4AAAyAABSAAEmAAAwCLdBCLcXCLbDAAEoAAAwAAHQAAC6CNSjCMVfCLiPAAEgCL4FCLlHAABKCLnLAACSCL3ZCLwXCLrBAADACLtDAAACCLvhAAA2AAE6CL2hCLzBAACaCL1DAAACAAE4AABAAAEkCMGhCL7HAABKCL9LAACSCMFZCMEDCMBBAABwCMDXAAA2AAAyAAE0AAEkCMInAAE-CMUBCMTXCMMHAABKCMOLAACSCMSZCMRDAAAuAAE0AAEkAABAAAC6CM1hCMmFCMZBAACaCMbDAAACCMdLAACSCMlHCMgPAAA4CMkXCMjZAAA2AAESAAEWAACkCMoLAACSCM0HCMrPAAA4CMzDCMuBAABwCMyXCMxZAAA2AAESAAAyAAEuAACkCNRXCNEFCM5DAAACCM7LAACSCNDHCM-PAAA4CNCBCNBZAADAAAESAACoAACkCNQBCNHLAACSCNPHCNKPAAA4CNODCNNZAAAuAAESAAEuAACkAAC6AABACOEDCNVLAACSCNtHCNkhCNZPAAA4CNjfCNcBAABGCNeFAAACCNiXCNhZAAC8AABqAAAyAABSCNsXCNnFAAACCNrBCNqZAAAuAABqAAC6AABACODfCOCPCN5hCNyBAAGeCN0FAAACCN4XCN3ZAAHcAABqAAAyCOBXCN8FAAACCOABCN_ZAAAuAABqAAC6AABAAAFmAACkCOeXCOdFCOcZCOJBAADACOTPCOMHAAA4COOLAACSCOSfCORhAAHcAABwAACkCObfCOYHCOXhAAC8AABwCOaLAACSAAFmAABSAABqAAC-COyBCOxhCOwFCOpfCOkHAAA6COmPAABmCOoLAACSAAFmCOrLAACSCOvHCOuPAAA4AABSAACkAAC-AABAAACGCQVjCQUZCPnfCPOFCO5HAABKCO7PAAEgCPDXCO-BAADACPADAAACCPChAAA2AABCCPNhCPGDAAACCPIBAACaCPMbCPLLAADEAAAOAAA8AAHQCPehCPRHAABKCPTPAAEgCPZDCPWXAAA2CPYBAABwAAAyCPdbCPcnAAE-AAGyAADoCPgnAAE-CPmBCPlXCPkDAAAuAAGyAAHQAAC6CQDhCP4FCPrBAACaCP3PCPuDAAACCP0bCPxLAADECPzHAAA4AACkCP2XAAA2AAA8AABkCQCPCP7nAAE-CQBDCP-XAAA2CQABAABwAAAyAAGyAABkCQTXCQKFCQHBAADACQJDAAACAABCCQSBCQNDAAAuCQRPCQQnAAE-AAGyAABkAAC6AAHQAABcAAB8CU0LCQZTAACSCTZRCSAPCQdHAAA4CRNfCQgjAABSCQ4hCQtFCQkBAABmCQmDAAASCQsXCQpZAAC4CQrbAAFwAABqAAHYCQ3DCQwBAACoCQ2XCQzZAAC4CQ1bAAFwAABqAAAyAAC-CRMXCRDFCQ8DAAASCRCBCQ_ZAAAUCRBbAACOAABqAABwCRLBCRKDCRHZAAAuCRJbAAF6AABqAAC-AAC6AAHQCRpFCRgXCRfjCRWBCRTZAAAUCRVbAACOAABMCRYDAAASCRehCRbZAAA2CRdbAAFsAABMAABGAABKCRohCRjDAAASCRnBCRmjAACKAABKAAHOAAHQCR_DCR2hCR1jCRuBAABwCR0XCRxZAAA2CRzbAAFsAABMAAAyAABKCR-BCR9XCR6ZAAAuCR8bAAF6AABMAAHQAAC6AAHUCSyHCSxfCSEjAAFYCSchCSRFCSIBAAA6CSKDAAASCSQXCSNbAABuCSPZAAG2AABqAAHYCSbDCSUBAAF-CSaXCSXbAABuCSZZAAG2AABqAAAyAAC-CSwXCSnFCSgDAAASCSmBCSjbAACOCSlZAAAUAABqAABwCSvBCSuDCSrbAAF6CStZAAAuAABqAAC-AAC6AAHQAABkCTYjCTHhCS-DCS9ZCS4FAAASCS6XAAA2CS8BAABwAAAyAAFuCTGZCTBXAAA2CTFBCTEFAACKAAHSAAHMAAFuCTXXCTQFCTPZCTMBAAAUCTODAAASAABaAAFuCTWBCTVDCTUZAAAuAAFuAAHSAAC6AAHQAAFyCUHPCTcHAAA4CUGfCUFjCUEZCTxFCToXCTjBAAEiCTlDAAEeCTnhAAA2AABCCTwhCTrDAAEeCTtBAABmCTvbAAIUAAA8AAHQCT7hCT0XAAA2CT6BCT3DAABwCT5bAAIUAADoAAAyCUDBCUCXCT_DAAAuCUBbAAIUAADoAAHQAAC6AABcAAB8AAC2CUzfCUyHCUxjCUwZCUdFCUUXCUPBAAH-CURDAADaCUThAAA2AABCCUchCUXDAADaCUZBAAA6CUbbAACcAAA8AAHQCUnhCUgbAACcCUmDCUjBAABwCUlXAAA2AAAyAADoCUpnAAIeCUvBCUuXCUtDAAAuAAGyAAHQAAC6AABcAAB8AAAIAABkCWKHCVrFCVqjCVTRCU6fAAFYCVSZCU9nAAIYCVFXCVABAAAUCVCDAAASCVEhAAA2AABeCVRhCVIPAAA4CVQTCVLDAAASCVNBAACKCVPbAAAqAABYAABkAAHQAAAoCVpZCVmfCVXDAADaCVhhCVaBAAA6CVgTCVdbAAIMCVfXAAA2AABYAAAYCVlXCVkBAAH-AABeAAHQCVoPAAA4AADCAAAoAAB6CWJDCWIZCWDhCWCjCV5RCVyfAAFYCV0XAAA2CV2nAAIYCV4BAABwAAAyCV7PAAA4CWBfCV-XAAA2CWABAABwAAAyAADCAAB6CWHBCWGXAAAuAAHQAAC6AAAoAAAmCXgfCXfZCXejCW5RCWoFCWRPAABSCWTnAAIYCWdXCWWBAAAUCWcTCWZDAAASCWbhAAA2AABeAAAOCWnhCWgDAAASCWiBAACKCWmTCWlbAAAqAABYAAAOAAHQCWqnAAIYCWyhCWxDCWuXAAA2CWwBAABwAAAyAAAmCW4BCW3DCW2XAAAuAAHQAAAmAAC6CXLDCXKPCW9FAAEeCXFhCXETCXBXAAA2CXDBAABwAAAyAAAYCXJBCXIXAAAuAAHQAAC6AAAICXdFCXcPCXXhCXQBAABmCXWTCXTbAACACXVXAAA2AABYAAAYCXbXCXaBAAEiAABeAAHQAAAIAAAmAAB6AAAoAACkCiBTCe6RCbXPCY0JCXnHAAAICXtjCXqfAABSCXsLAAAYAACkCYVFCXwLAAAYCYUfCYDhCX0BAACqCX8bCX3nAAICCX5XAACwCX7DAAACAAHYCX-DAAACCYCXCYBZAAC4AABqAACGCYTXCYMbCYHBAAByCYJnAAICCYLDAAACAABwCYODAAACCYSBCYRZAADAAABqAABwAAHQAACkCYphCYoDCYlfCYebCYbXAACwCYdBAACoAAAyCYgBAACoCYkXCYjZAAC4AABqAAAyCYnLAAAYAACkAAC-CYzBCYyXCYxDCYubAAA8CYwZAAAuAABqAAC-AAHQAAC6CaoLCY3HAAAOCZxFCZSjCY7fAABSCZHhCY-BAAHsCZADAADmCZGXCZDbAAFqCZFZAAA2AABMAAHOCZRXCZKDAADmCZQBCZNZAAHECZPbAACOAABMAABGAAHQCZoXCZdbCZWBAACOCZcfCZZDAADmCZbhAACwAABwAABKCZnZCZgBAAHECZiDAADmCZmfCZlhAAC4AABwAABKAABqCZwhCZrDAADmCZvBCZufAADQAABKAAHYAAHQCaVhCaEjCZ1fAABSCaDDCZ8bCZ5XAAFqCZ7BAABwAAAyCZ-BAABwCaCXCaBZAAA2AABMAAAyAAHUCaUDCaTfCaMbCaJXAACwCaLBAACoAAAyCaOBAACoCaSXCaRZAAC4AABqAAAyAABKAAC-CanBCamXCahDCaabAAA8CacZAAAuCagfCafjAABSAABqAABMCaljCakfAABSAAHUAAC-AAHQAAC6CbWZCbVjCasbAAAqCbEhCa5DCawfAABSCayBAABwCa4HCa1FAAAECa3XAAA2AAAyAACkCbDFCa8fAABSCbCHCa_BAAH4CbBXAAA2AABYAACkAAAACbUXCbPFCbMHCbJBAAGmCbLDAAAEAABeCbOfAABSAACkCbTDCbSBAAAuAAC6AAAAAABAAAB6AAAoCdLLCcSFCbbJAAAYCcRfCb6HCbfjAADwCbrhCbiBAAA6CbkDAADmCbqXCbnbAABuCbpZAAISAABqAAHYCb5XCbybCbvBAACOCbxDAADmAABwCb0DAADmCb4BCb3ZAAHEAABqAABwAAHQCcQjCcHhCb-BAAHsCcGZCcBbAAAqCcDDAADmCcFXAAA2AAGUAAFUCcPXCcKDAADmCcOBCcNZAAHEAAFUAAGWAAHQAAIQAABoCdKfCcrjCcWHAADwCcYJAAAYCcihCchZCccXAAA2CcgBCcfDAABwAAAWAAAyAAFUCcqBCcpXCcoDCcnZAAAuAAFUAAAWAAHQAAC6CdJDCdAhCc9HCc2bCcxXAABuCcznAAGICc1BAAGKAAAyCc4BAAGKCc8XCc7ZAAISAABqAAAyCc_JAAAYAAIQCdIBCdHXCdEbAAA8CdGZAAAuAABqAAHQAAC6AAC-AABoCe5HCeQJCePfCdQjAABKCd0hCdjFCdUBAAA6CdcbCdXnAAIeCdZXAABsCdbDAAACAAHYCdeDAAACCdiXCdhZAAC8AABqAACGCdzDCdsbCdnXAABsCdpnAAIeCdrBAABGAAAyCduBAABGCdyXCdxZAAC8AABqAAAyAAC-CeOXCeFFCd-bCd5BAAByCd7nAAIeCd9DAAACAABwCeADAAACCeEBCeDZAADAAABqAABwCeNBCeMDCeJbAAA8CeLZAAAuAABqAAC-AAC6AAHQAABoCe4ZCepFCeojCenfCecXCeXBAAH-CeZDAADaCebhAAA2AABeCemhCefnAAIeCehBAAA6CejDAADaCelbAAAqAABYAAHQAABoAAB6Ce3DCeyhCexjCeuXAAA2CewBAABwAAAyAAB6Ce2BCe1XAAAuAAHQAAC6AAAmAAAoAAAgCiAjCgrJCgqZCf3fCfAHAABKCfkXCfVLCfMFCfFBAADACfHbAADECfJDAAACCfLhAAA2AAEYCfOhAAA2CfUBCfRbAADECfTDAAAuAAASAAC6CfjPCfcBCfZFAADACfbDAAAuAAASCfehAAA2CfiFCfhDAAACAAEYAAC6AAAgCf2hCfxDCfoFAAACCfsPCfrBAABwAAAyCfwLCfvBAABwAAAyAAAgCf1BCf0FAACaAAASAAFKAAHQCgpPCgUXCgHFCf8BAADACgCbCf_HAAE2CgBLAADEAACkCgEDAAACCgGhAAA2AAEYCgJhAAA2CgTBCgQbCgNHAAE2CgPDAAAuAAASCgSDAAAuAAASAAC6CgohCghDCgYFAAACCgeHCgbbAAE2CgdBAABwAAAyCggBAABwAAAyCgnBCgknAAE-CgmFAACaAAASAAFKAAHQAABoAABOCh_LCh6fChXFChGHCg1bCgyPAAAOCg0ZAACcAABOCg3DAADaCg_BCg6hAAA6Cg-XCg9ZAAH-AABOAABAChFXChEZChDhAAA2AAEYAABOAAEaChWPChJDAADgChRXChQZChNBAAIOChPhAAA2AAEYAABOChVBChUhAADQAAHQAAFKAAAICh5ZChqhChjHChcbAACcChiDChfBAABwChhXAAA2AAAyAAASChpDChmXAAA2ChoBAABwAAAyAAASCh4BChzHChubAACcChyXChxDAAAuAAASAABACh3XCh2DAAAuAAASAAHQAAC6AABOCh-HCh9PAAAOAABoAAEOAAIAAAEIAAAaCqCJCqBLCmsTCkzHCiIRAAAYCksVCiLPAAAOCjjfCi4bCiPnAAAQCilFCicXCiTZAADECiVBAAEqCiXjAABKCiZDAAEQCibhAABuAABwCikhCifDAAEQCihBAAGACijjAABKAAHYAAHQCivhCiojAABKCiuDCirXAABuCitBAABGAAAyAAC-Ci3BCi2XCizDAABYCi1jAABKAAC-AAHQAAC6CjOhCi7jAABKCjFDCi-BAABGCjAFAAEQCjEXCjDZAAC8AABqAAAyCjNFCjIBAAGACjMXCjLZAAC8AABqAACGAAC-CjiXCjZFCjSjAABKCjUDAAEQCjYBCjXZAAEwAABqAABwCjhBCjcjAABKCjgDCjfZAAAuAABqAAC-AAC6AABACkRFCj8bCjvXCjoBAAEqCjqDAAEQCjuhCjtjAAEUAABSAACoCj7hCjyDAAEQCj2BCj1jAAEsAABSCj6jCj5ZAADEAAAuAABSAAHQCkIXCkHZCkABAAEwCkCDAAEQCkGhCkFjAAA2AABSAACoAAESCkQhCkPjCkMBAAEsCkODAAEQAAEWAABSAABACkrDCkihCkhjCkabCkXXAAEUCkZBAABwAAAyCkcBAABwCkgXCkfZAAA2AAESAAAyAABSCkqBCkpXCkmbAABYCkoZAAAuAAESAAHQAAC6AAEuCkyjCkvfAABKCkxPAAAOAABoAAEICmrfCk2RAAAYCl8PCk5jAAEcCl7VClghClNbCk-nAAAQClGDClBBAAFiClDFAAEQClFXAACwAAAyClMFClJXAACwClLBAABmAAHYAAC-ClXDClQBAAFiClSFAAEQClWXClVZAAHeAABqAAAyClfFClaBAABmCleXCldZAAHeAABqAACGAAC-Cl6XClxFClqbCllnAAAQClnBAAEqClpDAAEQAABwClsDAAEQClwBClvZAAEwAABqAABwCl5BCl4DCl1bAABYCl3ZAAAuAABqAAC-AAC6AAHQAAEICmqVCmTFCmADAAEQCmKBCmJZCmEXAAEwCmIhCmHjAAEsAAHaAAHQAAD0CmSXCmRZCmQhCmPjAAA2AAHaAAGSAAD0AAH8CmfBCmeDCmdZCmYXAAAuCmchCmbjAABwAAHaAAHQAAD0AAAECmphCmoDCmnZCmmXCmljAAA2AAHaAAAyAAD0AAAEAAC6AAA4AACmCqAVCojHCn0RCmxPAAAICnzfCm0jAABKCnYhCnHFCm4BAAB2CnAbCm7nAAGICm9XAABuCm_DAAASAAHYCnCDAAASCnGXCnFZAAC8AABqAACGCnXDCnQbCnLXAABuCnNnAAGICnPBAABGAAAyCnSBAABGCnWXCnVZAAC8AABqAAAyAAC-CnyXCnpFCnibCndBAAB0CnfnAAGICnhDAAASAABwCnkDAAASCnoBCnnZAAAUAABqAABwCnxBCnwDCntbAABYCnvZAAAuAABqAAC-AAC6AAHQAABkCoijCohZCn4fAABKCoMhCn7XAAA2CoLPCoEFCn_BAADuCoBDAAAWCoDbAADEAAA8CoGbAADECoKDCoJBAABwAAAyAADoAABkCogXCoZBCoQDAAAuCoUFCoTPAAD4AABkCoYPCoXbAADEAADoAABkCofFCoeDCodPAAAWAABkAABCAAC6AAHQAABcAAB8Cp_fCpWRCpVPCoojAABSCpAhCo1FCosBAABmCouDAAASCo0XCoxZAAC4CozbAACuAABqAAHYCo_DCo4BAACoCo-XCo7ZAAC4Co9bAACuAABqAAAyAAC-CpUXCpLFCpIBCpFZAAAUCpHbAAB0AABqCpKDAAASAABwCpTBCpSDCpPZAAAuCpRbAABYAABqAAC-AAC6AAHQAACsCp-PCp9ZCp8jCpthCpkFCpdBAABmCpfDAAEeCphXAAA2CpjbAADEAAA8CpmXAAA2CpsBCppDAABwCprbAADEAADoAAAyCp7XCp2BCpxDAAAuCpzFAAEiCp1bAADEAADoCp6FCp5DAAEeAABCAAC6AAHQAAB8AABcAACsAACmAAAaAAAeCuWLCuVjCtUTCsDfCq8RCqLbCqKZAAAqAAAsCqjhCqiZCqPHAADwCqRPAABSCqhVCqaFCqVBAACKCqXDAAASCqZXAAA2AAEMCqgDCqdBAABwCqfXAAA2AAAyAAACAAA4AAAsCq7XCq0FCqtVCqoDAAASCqsBCqrZAAAUAAAsAAGcCqzZCqwHAADwCqyPAABSAAA4AAAsCq6BCq5ZCq4DAAAuAAACAAAsAAC6AABACsCVCrDnCrAPAAEGCrCHAAEEAAAICrphCroZCrXPCrQFCrJBAABmCrLbAACACrNDAAEeCrPXAAA2AAEMCrSXAAA2CrWBCrVDAABwAAACAAAyCrnHCraXAAA2CriFCrdDAAGaCrfBAAGACrhbAACcAAEMCrmBCrlDAABwAAACAAAyAAAIAAAsCsBXCr2BCr1ZCryFCrvPAAEiCrxHAAIWAAAICr0DAAAuAAACAAAsCsAFCr_DCr-ZCr7HAAGaCr9PAAEeAAAIAAAsAAGcAAC6AAHQAAAkCtTHCsGPAAAOCssRCsrVCsKnAAIYCschCsbZCsOXAAA2CsWFCsRDAAASCsTBAACKCsVbAAAqAAEMCsaBCsZDAABwAAACAAAyAAAsCsqXCslBCskZCshDAAAuCsjFAAAUAAACAAAsCspFCsoDAAASAAGcAAC6AAHQAABoCtSVCtRnCtAFCs_ZCsyDAAEKCs4BCs1XAAIKCs3hAAIIAAHQCs-hCs7XAAA2Cs9bAAAQAAEMAACoAAAsCtQDCtJBCtIZCtFXAAAuCtHhAABwAAHQAAAsCtPhCtOXCtNZAAA2AAAsAAAyAACqAAACAACyAAAkAACmCuURCuTVCuOHCtZnAAIYCt_hCt-ZCttfCteXAAA2CtoFCthPAABSCtjBAACKCtlDAAASCtnbAACcAAEMCtsBCtrDAABwAAACAAAyCt9PCt0BCtxDAABwCtzFAACKAAACCt2XAAA2Ct8FCt5DAAASCt7bAAEkAAEMAAAyAABkAAAsCuNXCuIBCuHZCuEFAAAUCuGDAAAuAAACAAAsCuMFCuLDAAASAAGcAAC6AAHQCuSfCuRPAABSAACsAACmAAAaAAD8AAHWAAAe"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1512
