module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0319

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1856, 1408, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 68, 72, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [65], [130], [136], [132], [257], [72], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98316, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨98496, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114304, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨819, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨921, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨1115029, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨98470, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114278, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1115557, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1283, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨101536, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1117344, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101008, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1116816, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100617, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1116425, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104448, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1120256, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2403, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨4515, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2309, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨29088, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨2614, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨6310, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨24745, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨82080, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2505, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25856, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨5130, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨27653, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨85184, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨30825, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨26976, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨122985, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1138793, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨73737, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42246, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨84329, ⟨[(0,6), (4,6), (2,7), (3,7), (0,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88160, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40965, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨49248, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4361, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨5318, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨49158, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨2136064, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55456, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨3078, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨81930, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6156, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨1381, ⟨[(0,6), (3,6), (2,7), (3,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨42336, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨24579, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨28938, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨2129932, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5228, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨78080, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86275, ⟨[(0,6), (2,6), (0,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4700, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨45324, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨87040, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨853, ⟨[(0,6), (3,6), (1,7), (3,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨102661, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76995, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49324, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨73891, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25392, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨43264, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨78851, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨76224, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨75168, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3274, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨75018, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130112, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45504, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨2134277, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53669, ⟨[(0,6), (3,6), (2,7), (4,7), (0,8), (4,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨4549, ⟨[(0,6), (3,6), (3,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨52224, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6250, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨2131365, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50437, ⟨[(0,6), (3,6), (0,8), (2,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨76138, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3151872, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27082, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨103430, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2133152, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44035, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨29036, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (2,9)], [72]⟩⟩,
  .edge ⟨82028, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76044, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85004, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83209, ⟨[(0,6), (4,6), (0,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47267, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨41059, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4666, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨47113, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨55306, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨75116, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101386, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98410, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27052, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [72]⟩⟩,
  .edge ⟨24677, ⟨[(0,6), (3,6), (2,7), (3,7), (0,9), (2,9)], [65]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨29126, ⟨[(2,6), (3,6), (3,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨1449, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨82118, ⟨[(2,6), (3,6), (3,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44201, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨26886, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨99689, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51459, ⟨[(0,6), (2,6), (0,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨30885, ⟨[(0,6), (3,6), (2,7), (4,7), (3,8), (4,8), (0,9), (2,9)], [65]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1622, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨73925, ⟨[(0,6), (3,6), (3,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨75206, ⟨[(2,6), (3,6), (3,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51625, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨41161, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨102755, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27849, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨29893, ⟨[(0,6), (3,6), (3,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100771, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3244, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨29705, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨54464, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨45478, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨45418, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨76965, ⟨[(0,6), (3,6), (2,7), (4,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49354, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53699, ⟨[(0,6), (2,6), (3,7), (4,7), (0,8), (4,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨46275, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨88070, ⟨[(2,6), (3,6), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨79877, ⟨[(0,6), (3,6), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42442, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨42412, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨1118469, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86373, ⟨[(0,6), (3,6), (2,7), (3,7), (0,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54284, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨83397, ⟨[(0,6), (3,6), (3,7), (4,7), (0,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨79971, ⟨[(0,6), (2,6), (2,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46185, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨84419, ⟨[(0,6), (2,6), (3,7), (4,7), (0,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76198, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1119328, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨78949, ⟨[(0,6), (3,6), (2,7), (3,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50633, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (2,8), (2,9), (3,9)], [65]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AgOXAMDZAEohAAFfAAAmACHFAA2NAAJPAAAsAALHAAByAAhLAAOVAABIAAYRAARBAAAwAATdAABaAAVDAAACAAXbAACAAAB4AAaDAAACAAgBAAdbAAEWAAfdAABaAABAAAAYAA1DAAsBAAlRAAAwAAnVAABsAApbAAEWAArdAAEUAABAAAuVAABsAA0RAAxbAACAAAzdAAEUAAA6AADiAAAIAA4HAAByABgPABNLAA8DAAA2AA-VAACaABGRABBBAAAwABDbAACAABFdAAA8AAB4ABMBABJbAAEWABLdAAA8AABAAAAYABfdABQDAAEUABYBABTRAAAwABVVAACIABXbAAEWAAB2ABaVAACIABeRABdbAACAAADOAAAYAABeAB0BABrDABkRAAAwABmdAAEUABoVAABsABqbAAEWAABAABtRAAAwABzdABwVAACIABybAAEWAAEYAAEOAB-DAB3dAAEUAB9bAB6RAACAAB8VAABsAAEwAAD4ACGbACBRAACAACFVACEdAACIAAEOAAAYAAD4ADbNACKPAAAsAC0HACjDACYBACPRAABgACRLAACwACTVAABCACVbAABUACXdAABuAABAACaLAACwACcVAABCACgRACfbAACAAABcACidAABuAAC0ACzdACsBACnRAABgACpVAACIACrbAABUAABWACuVAACIACyRACxbAACAAABcAAAYAABmADILAC3VAABIAC5dAABaADBRADADAC9BAAAqAC_bAACAAABcAABmADHBADGDADFbAAEkAABAAABmAAC0ADadADLVAACIADTRADSDADPBAACCADRbAACAAABcAAAIADZBADYDADXbAAB4AAEaAAAIAADiAACQAD_dADsHADfDAABuADhVAACIADnRADkBAABgADmbAACAAABcADrBADqbAABUAABWAAAYAD-PADvLAAA8ADxVAACIAD9DAD4BAD1RAACCAD3bAAB4AAB2AD8RAD7bAACAAABcAAB0AAACAABiAEnLAESPAEDVAACaAERDAEMBAEHHAAAIAEJRAAAuAELbAACSAABAAEQRAEPbAACAAABcAAC0AABmAEmHAEdBAEWRAABgAEcDAEZVAABCAEbbAABUAABAAABmAElDAEgVAABCAEkRAEjbAACAAABcAAC0AABmAABiAABeAH4PAGBHAEsNAAAsAFULAEvFAAByAExDAAAIAFDfAE0VAACaAE8RAE3BAABgAE5bAACWAE7dAABqAAB4AFCBAE_bAADSAFBdAABqAABAAAAYAFFVAACaAFNRAFIBAABgAFMbAFLdAAAyAABmAABcAFTBAFSbAFRdAAA6AABmAABWAAAYAFWFAAByAFsfAFrDAFiBAFbRAABgAFdVAABCAFfbAADSAFhdAADUAABAAFkdAADUAFmVAABCAFqRAFpbAACWAADeAAB0AAACAGADAF3BAFwRAABgAFyVAABCAF2bAF1dAAB4AABeAAB2AF5VAABCAF_RAF-bAF9dAAB6AABeAABcAAB0AAACAHLfAGENAAAsAGWLAGHdAABqAGVDAGKVAACaAGQBAGNRAAAuAGPbAADMAABAAGURAGTbAACWAABUAADKAABuAG4FAGnBAGaRAAAwAGcbAABcAGiVAGfdAACuAGhDAABsAABuAGmdAGlDAABmAACiAABAAG3bAGwDAGrVAABsAGtRAACWAGvdAABmAADKAGyRAACWAG2VAG1dAACuAABuAAAYAABUAHKdAG7VAACuAHDRAHCDAG_BAADsAHBbAACWAABUAAACAHJBAHIDAHHbAAB4AADWAAACAAB0AADEAH3FAHONAAAsAHiLAHRDAAA2AHhdAHabAHVRAAAyAHXVAACaAHZBAADuAAAYAHcVAACaAHgBAHfRAAAwAACiAABUAABuAH2DAHtBAHmVAABsAHoRAAAwAHsbAHrdAAB4AABeAAB2AH1bAHwVAABsAH0RAHzdAADoAABeAADqAABUAADaAAAAAJ8HAH7FAAByAJPNAIiLAH_DAACwAIRfAICVAABIAIKRAIFbAACWAIHBAABgAIJdAABeAAB4AIQBAINbAADSAIPdAABeAABAAAAYAIhdAIabAIVRAABOAIXVAABIAIZBAABMAAAYAIcVAABIAIgBAIfRAABgAABWAABcAABmAI6DAI5dAImfAADUAIoVAABCAIuBAIrRAABgAItbAAB4AACeAIyRAIxbAAB6AABcAI4bAI3pAI2rAAC4AACyAAAWAABcAAA8AJOfAJFBAI-bAADSAJARAABgAJEVAJDdAACuAAA8AACeAJNbAJIRAACWAJMVAJLdAACuAAA8AAAYAACSAAASAJ7fAJmDAJbBAJUdAADUAJWRAABgAJYVAABCAJabAADSAABAAJddAADUAJlLAJgVAABCAJkRAJjbAACWAADyAAEiAAA8AJwBAJvdAJqbAADSAJsVAACuAJuRAABgAAD0AADkAJ6LAJ5bAJ0RAACWAJ4VAJ3dAACuAADkAAAYAADyAAACAAAEALWfAKvdAKWbAKBRAACWAKLBAKEDAAB4AKGFAABcAKKNAKJLAABeAAAIAABiAKNVAACuAKVLAKQNAABeAKUFAKTDAABmAAAYAABiAADiAKuBAKjDAKaFAABmAKiNAKdLAABeAKfVAACuAKhRAADsAACeAABiAKtLAKmNAABeAKsFAKpRAAAwAKrVAACuAACiAABiAAAIAABUALVLALANAK_DAK0VAABIAK6BAK3RAAAqAK5bAADOAABAAK-RAK9bAACWAABUAADKAABuALUFALLBALERAAAwALKDALHVAABsALJbAABcAABAAABuALTDALOVAABsALSRALRbAACWAABUAADKAABuAABiAAA8AMCNAMBFALuLALbDAAACALlBALeRAAAwALgVAABIALkbALjdAADeAABuAACiALnVAABIALtRALsbALrdAABOAABuAABUAAAYAMADALxVAABsAL5RAL0BAAAwAL4bAL3dAADoAAA8AABUAL_BAL-bAL9dAAB4AAA8AACeAADiAAAIAAAAAAAEAWTVAQeRANjBAMIFAAAwAM2fAMhNAMWPAMNLAABIAMPHAAA-AMRhAAAEAMTDAAAYAMVdAACuAABuAMYLAABIAMaDAAAYAMgHAMdhAAAiAMfdAACuAAA8AAAIAMjDAAAYAMtHAMmhAAAiAMqPAMpLAADiAAACAMsdAACuAADkAM1PAM0LAMxhAAAaAMzdAACuAABuAAACAABiANMHAM_PAM6NAAA-AM8LAADiAM-DAAAYAAACANFhANCDAAAYANEdAADKAABmANLNANILAABIANKDAAAYAAASAAAEANYNANPDAAAYANRLAABIANXPANWhANVdAABGAABmAAAAAAAIANiPANbDAAAYANhLANghANfdAAA8AABmAAAAAAACAABiAO9bANmfAACWAOONANpLAABIAN7PANshAACcAN0FANvDAABsANxHAABiANzdAABAAABuAN6HAN3DAACgAN5dAABAAABmAAAAAOFFAN-DAABsAOEHAOBdAABAAODhAADGAAA8AAAIAOHdAABAAONHAOMDAOLhAACiAAA8AABmAACQAOmFAOdPAOaLAOThAACeAOVDAABsAOXdAABAAOZHAAECAABuAOcdAABAAABeAOfdAABAAOlhAOiDAABsAOkHAADGAAEOAAAEAO0PAOxLAOqhAACeAOwHAOtdAABAAOvDAAAIAABmAAAAAOzdAABAAABeAO8HAO7hAO4dAABAAO6DAACiAABmAAAEAABiAPzLAPWPAPJhAPCfAAAaAPIFAPFDAABsAPHdAAA8AAB4AABcAPVHAPMFAAECAPUfAPPNAABIAPRDAAAIAPTdAACuAAB4AABcAABUAPYNAABIAPofAPfFAPcDAABsAPedAACuAAB4APnhAPmHAPjDAADYAPldAACuAAB4AABiAADyAPyFAPxhAPsDAABsAPwHAPvdAADIAAB4AAD4AAAEAABcAQJDAP2FAABsAQIfAQFNAP-PAP7hAAAEAP9HAACgAABUAQAdAACuAQEHAQDhAADYAAA8AAA6AQHdAACuAADeAABcAQddAQMfAACuAQcNAQVPAQQhAABGAQUHAQTFAABiAABcAABUAQbhAQaHAQZFAADIAABcAAAIAACSAADOAAB4AT6PAShhARKLAQjfAAAaAQxFAQmNAABIAQoHAAECAQqDAABsAQwBAQtbAAEMAQvdAAA8AAB6AABgAQ_HAQ0NAABIAQ6BAQ3DAAAIAQ5dAAA8AABmAQ8DAAAIAQ-dAAA8AABmARBNAABIARJBARIbARFDAACSARHdAAA8AABmAACGAABgARoNARNfAAAEARZFARQHAABiARSDAABsARYBARVbAADyARXdAABGAAB6AABgARfHARcDAACgARedAABGAABmARnBARmbARjDAACOARldAABGAABmAACGAABgASAFAR1fARsHAAAAARuDAABsAR0BARxbAABcARzdAACuAAB6AABgAR_dAR4HAADIAR6DAABsAR-BAR9bAABEAAEKAABgAABeASMfASLDASEHAADYASKBASHbAADAASJdAACuAADCAABgAAACASYHASTBASSdASRDAABuAAACAABeASXDASWdAABuAABeAAACASgbASfBASeDASddAAB4AABeAAACAABgAACGATnHAS6FASlLAAECASnNAABiASxfASqDAABsASwbAStBAABcASvdAACuAACCAACAASzDAABsAS5BAS4bAS3dAABEAABeAACAAAD6ATUBATTbATENAS_fAAD4ATBDAACgATDdAAD8AABmATMLATHfAADmATJDAAAIATLdAAA6AABmATSDATPdAAB4ATRfAADAAABeAAACAACAATmfATdNATYLAABIATaDAACgATcdAACuAACCATjLATgDAAAIATidAACuAACCATldAACuAAEeAACMAT5BATwfATvbATsDAADAATudAACuAABuAACAAT4FATzDAABsAT3bAT2dAABEAABuAACAAAAAAABgAVCNAT9LAABIAUnDAUSdAUBFAABsAUDfAACuAUNBAUKHAUHbAAB4AUJhAABuAACAAUMbAAB4AACGAURHAUQhAABuAACMAABgAUUFAABsAUefAUdbAUYBAADAAUchAUbHAADYAABgAAA8AAAyAUmBAUlHAUkbAUjhAABUAAA8AAAyAACQAACqAVBBAU6dAUxFAUwHAUtbAABEAUvhAADIAACAAAAIAUzfAACuAU5HAU4hAU3bAABUAAEIAAASAAAIAVAHAU_bAU-hAABUAAA8AAAyAAAIAAAuAVyFAVXfAVGDAABsAVQHAVJhAAAAAVLdAACuAVPBAVObAABcAACAAACCAVWBAVTdAACuAVVbAABcAAB6AABgAVZDAABsAVrLAVqhAVjHAVibAVfBAABUAVhdAADIAAEQAACmAVpBAVobAVndAABEAAEOAACmAABgAAAEAVxBAVwdAVvbAABEAACmAABeAAAuAWKfAWJBAV2dAACuAWADAV5bAADAAV_LAV-hAV9HAADYAABiAACAAAAyAWILAWHhAWGHAWFbAABUAADgAABiAADkAAACAACsAWSBAWRHAWQhAWPbAABUAACmAAAEAABiAACsAb_RAYcNAXbPAW4hAWhHAWaBAAA-AWcfAAAEAWeFAABiAWgbAACcAABcAWjfAAAEAWvFAWuDAWnLAAACAWpBAAAwAWrbAACcAWtdAADkAAEEAABCAW3dAWybAACcAW2DAW1BAAEoAABcAABCAAEgAXKHAW7BAAA-AXJdAXCfAW_DAAEOAXBbAACWAACYAXEFAABiAXIbAXHDAAC6AAC8AABcAACIAXaDAXZdAXSfAXPBAADsAXRbAACWAABUAXYFAXVBAAAwAXXbAADoAABUAAAAAACIAABCAYbLAX2DAXfBAAAqAXndAXiFAAACAXkbAABOAXmfAABeAABcAXpFAAACAXxHAXwhAXtbAAC2AXvfAADaAABcAACIAX1fAX0bAACWAAEEAAEgAYKdAX5bAABOAYJHAYChAX9BAABYAX_FAADEAYBfAABeAABcAYEfAABeAYIBAYHFAAAwAAC8AACYAABCAYaHAYZhAYSBAYPFAAAwAYRfAAAiAABmAYYbAYVFAADGAYXfAACWAABmAAB4AACIAABCAACaAaMFAY9fAYyhAYhHAAAAAYxDAYkBAAAwAYsPAYnLAAASAYpbAACWAYrdAABmAAEEAYubAACWAYwdAABmAAEEAABCAY8dAY1DAABmAY7HAY4BAAAwAY6bAACWAACYAABCAACIAZ1PAZiLAZTDAZKhAZDbAAEqAZFHAAAIAZHBAAAwAZJdAAA8AAEEAZSdAZNbAADoAZPBAAAwAZRHAAAIAABUAACIAZhHAZWBAAAwAZcbAZZdAADcAZbhAADGAACIAZghAZfdAAA8AAB4AACYAABCAZ0hAZlBAAAwAZtbAZoHAADGAZsDAZrdAADoAABeAABCAZzDAZyHAZxdAABuAABeAAEmAADOAABwAaLhAaAHAZ5BAAAwAZ_dAZ8DAABuAZ-bAADGAAESAAEGAaKLAaJDAaEBAAAwAaIbAaHdAADoAAEGAAD4AABCAACaAAAEAbefAbJPAa0LAajHAaahAaTBAAAiAaVDAAAIAaXbAACWAaZdAAA8AAB4AaidAadBAAD2AafDAAAIAahbAACWAACYAACIAazDAashAanBAAEAAapbAACWAardAAA8AAEEAaubAACWAayBAaxdAADsAACIAABUAABCAbIHAa_hAa4BAAAiAa-DAa7bAACWAa9dAABuAADeAAACAbBbAACWAbHBAbGDAbFdAADsAACIAAACAAEuAAB-AbdLAbcDAbTBAbSHAbPhAAAiAbRdAADsAACIAABiAbVbAACWAbbhAbaHAbZdAABuAAD-AABiAADyAABkAACaAb2PAbvHAboLAbjDAAAIAbnhAbmdAAA8AABmAAC8AbuhAbtDAbsdAABuAABeAAACAABwAb1LAb0hAbzdAAA8AAEgAAAAAAB-Ab-hAb9HAb8DAb7dAABuAAEGAABkAABiAAAEAenBAdYbAcxhAcaPAcFHAABUAcPNAcIfAAAEAcKFAADyAcODAcNdAAB4AAEgAABCAcZDAcSLAACSAcYFAcVfAABcAcXdAAB4AABeAAB-AABCAccHAABUAcwDAcnFAcmLAchNAAACAcjfAABcAcldAAB4AAEGAACaAcvNAcuLAcrfAADOActdAAB4AAEgAACaAABiAABCAdXdAc0DAAB4AdILAc_FAc4NAADeAc8PAc7HAAA6AABCAc-fAABcAAAEAdHHAdCPAAA6AdGNAdFfAABeAAC8AABkAABCAdSNAdRPAdQHAdNfAAD4AdPFAABiAAC8AABCAACaAdWFAdVfAABcAABwAAACAACIAemhAeBPAdsNAddfAAAEAdlFAdkdAdhDAADkAdjHAABiAABCAABAAdrHAdqdAdpDAABuAABWAABAAACGAdwLAdvdAAA8AABAAeAfAd5HAd0FAAAAAd4DAd3dAABuAABAAAACAd_DAd-FAd9dAABmAABAAAB-AABCAAB2AelLAeUNAeTdAeMDAeHFAAACAeJHAABuAeLfAABeAACGAeSHAePFAADEAeRfAABeAABWAABCAABAAekfAedFAeYHAAAAAecDAebdAABmAABAAABCAejDAeiHAehdAABuAABAAABiAABkAACmAACaAACAAfbhAfAPAe_HAe-DAe1FAeuLAAAIAewNAABiAeyfAAAAAe0dAABuAABeAe7fAe4NAAAEAe6LAAAIAAB0Ae9dAABuAAC0AAAYAABgAfaHAfNFAfMDAfFfAAAAAfLLAfINAAACAfKdAABuAAEGAACaAAAYAfZNAfYLAfTfAfSDAADaAAAYAfXDAfWdAABuAAC0AAAYAACaAACsAABgAgNbAf2FAf1DAfqLAfpHAfiNAAACAfkPAAAIAfofAfndAABmAACIAAAEAABgAf0PAfzHAfuNAABiAfyfAfxdAABmAACIAABwAABgAACaAAAYAgMfAgDNAgCdAf7LAABeAgBPAgADAf_HAAEOAABgAAAYAACaAACIAgLPAgKLAgJDAgIHAAAIAABgAAAYAAB0AACsAACMAACAA0aZAqLVAkgRAh5BAhGhAgVbAACAAgtFAgYfAACMAgiNAgbPAACsAgdLAAB0AgfDAAAYAghHAABgAAAIAgkdAACIAgsLAgnPAACaAgpDAAAYAgrHAABgAAEOAABeAgvDAAAYAg7LAgyPAACaAg0HAABgAg6NAg3fAABwAg5dAACIAABmAABiAg9HAABgAhFNAhEPAhBfAAAEAhDdAACIAABmAAAIAAACAhiPAhJHAABgAhXFAhMNAACsAhOLAACaAhUfAhRDAAAYAhTdAAC0AABuAhWDAAAYAADaAhZDAAAYAhhfAhcLAACaAhgNAhfdAAEGAABuAAACAAAAAhkHAABgAhmDAAAYAhwFAhrfAhqdAAC0AABuAhvNAhuLAAB0AAAIAAAEAh4LAh3NAh2fAh1dAABeAABuAAAAAABiAAAIAjJbAh8hAACAAiiPAh_LAACaAiRNAiCfAACmAiKFAiFDAABkAiHHAABiAiJdAABAAABuAiQHAiNDAABCAiPdAABAAABmAAAAAiTdAABAAibDAiWHAABCAiaFAiZfAABWAABeAADEAihFAigHAiffAACGAABeAABuAAACAi4NAi1LAimfAAB2AiuHAipDAABCAirFAAB-AitdAABAAABmAi0FAixDAAACAizdAABAAABuAAAAAi3dAABAAAA8AjIfAjBFAi8HAACGAi-dAABAAjADAABWAABuAjDdAABAAjHDAjGHAABCAABiAADkAAAEAjxhAjMdAACIAjwDAjdLAjUNAjRFAAACAjTfAABwAABcAjWPAACaAjYHAABCAjcfAjbFAAC8AABiAAD4AjnFAjgHAABCAjmPAjjNAABkAjlfAAC8AABeAAA6AjvNAjsPAjrfAAAEAABcAjuHAABCAAA6AADeAAB4AkJPAkIHAj1DAABCAj_FAj4NAABiAj6LAACaAj-fAj9dAAEgAAB4AADOAkBLAACaAkHNAkGfAkFdAAEGAAB4AABcAAACAABUAkfHAkWNAkNDAABCAkVLAkQFAAB-AkUfAkTdAABeAAB4AABcAACSAkefAkdFAkaDAABCAkcdAAEgAAB4AADyAAAEAABUAoENAmVFAlEfAktPAkmhAAAEAkoHAABiAkqDAABkAksdAAEGAABuAk1HAkwLAAB-AkyhAAAAAk0dAAEgAAA8Ak9LAk4hAABwAk6DAAACAk8dAABeAABuAlDDAlAhAAC8AlCdAABmAAA8AAAIAlaPAlHLAACaAlJDAABkAlTBAlSbAlNhAADyAlPHAABiAlRdAAD-AABuAACWAlVHAABiAlZhAlYdAACIAADsAAAiAlwLAldHAAB-AlnhAlmbAlhBAAEuAljDAAACAlldAACIAADsAACWAlvBAlqDAAACAlubAltdAADeAABuAACWAAAiAmCHAlzDAABCAl7hAl6bAl3BAABUAl5dAACIAADsAACWAmBBAmAbAl_dAAEEAAA8AACWAAEAAmMhAmFdAACIAmLBAmKDAmJbAACYAACWAAAIAAD2AmUBAmTDAmSbAmRdAAB4AAA8AACWAAAIAAAiAnlfAmuPAmZhAAAEAmlHAmcLAACaAmeDAABCAmkBAmhbAAD4AmjdAAEGAADoAAAwAmtBAmodAAEGAmsDAmrbAAESAADGAABuAAAwAnCLAmxhAABwAnBBAm6bAm1DAADOAm3HAAEmAm5dAABeAABuAnAHAm9DAABCAm_dAABeAADoAADGAAAwAnSDAnFHAABCAnRBAnMbAnJhAACYAnLdAAB4AAA8AnQdAnPhAACIAADGAADcAAAwAnchAnVdAACIAnbbAnaBAnZHAABUAAAIAAAwAADoAnkbAnjHAniBAnhdAAEEAAA8AAAwAAAIAAEqAnxhAnodAACIAnwDAnrHAABCAnvBAnubAACYAACWAAAwAABmAoDHAn0DAABCAoCBAn7PAn6bAn5dAAEEAABmAACWAoBLAoAbAn_dAAEEAABmAACWAAASAAAwAAAAApGPAoHLAACaAotDAoadAoLHAABCAoNhAACIAoVBAoQbAAB4AoUFAoTfAABmAACWAADGAoZFAoYfAABmAAAiAAAwAosbAodHAABCAolhAokfAohBAACYAojFAAC8AAAwAABeAorBAoqFAopfAABcAABeAADEAABYAABOApFBAo-dAo9FAo2HAozfAAEgAo1bAAEEAACWAo4hAACIAo8bAo7fAABcAADaAAC2AAACApEFApDbApCfAABcAABeAABOAAACAAAqApqhApZHApKDAABCApMdAACIApUfApPFAAAAApTBApSbAABUAADoAAAwApYBApXbAABUAACWAADsAppBApcdAACIApkfApjFApgbAABcApiDAAC8AAC6AABiApoDApnbAACYAACWAAEOAAA-AqCHAqBfAp2FApvdAAEgAp1bApyDAABCAp0BAABcAAEoAACcAp4DAABCAqALAp_BAp-bAp9dAAEEAADkAACcAAAwAAACAAAEAqKBAqJfAqIFAqHbAABcAACcAABiAAAEAAA-AwBRAsmPArfNAqwFAqZfAqSBAACsAqUHAABiAqWhAAAEAqYbAACmAABUAqbBAACsAqvdAqmDAqfLAAACAqhhAADkAqjHAABiAqlbAADgAABUAqubAqpLAAAyAqrhAACAAqtHAABiAADYAADAAACuArMfArLDAq6LAq1BAAAuAq3dAABeAq5bAACmAABEAq8hAAAEArEHAq_BAABgArBbAACmArDdAAEOAABEArGbAACmArKBArJdAAEQAADIAABUAABsAreDArVHArQBAABgArUdArTbAAB6AABcAACuArdhArcdArZBAACCArbbAACAAABcAACuAAAAAABsAslLAr8DArjBAAAuArrdArmHAAAIArobAAAyArqhAAA8AABUAr1FAr0fArvHAAAIArxhAAASArzbAAEIAABUAACuAr3HAAAIAr7bAr6hAACAAADIAABEAsSdAsRFAsIfAsBBAACqAsDHAACQAsFbAAAyAsHhAAA8AABUAsKbAAAyAsQBAsNhAAA8AsPHAABgAADYAADAAABsAskFAsjfAsaBAsXHAABgAsZhAACMAABuAseHAsdbAACGAAB4AsibAshhAACAAABuAAB4AACuAABsAABIAuAhAs7HAsqBAABgAs0fAstFAAAAAszDAswbAACAAsydAABuAABEAABsAs2bAACAAs6DAs5dAABuAACuAADAAtpFAtQBAs_fAACMAtJNAtELAtDdAAEeAACuAtIDAtHdAACCAACuAAAIAtPLAtODAtNdAACCAACuAACgAABIAtSbAACAAtiNAtbLAtWDAAACAtadAtZfAABeAADAAAB4AthfAtgDAtfdAABmAAA6AAAIAADmAtofAtnDAtmdAABmAAD8AACgAAD4At_LAt-NAt1fAt0DAtvBAAD6AtxbAACAAtzdAABeAABEAABsAt9DAt4bAACAAt8BAt7dAACCAACuAABcAABsAABiAAECAvYLAu7NAukFAuZfAuOHAuHbAACGAuJBAABgAuLDAAACAuNdAABeAAB4AuUBAuRDAAACAuTdAABeAABuAuWdAABeAuYDAAACAABuAubDAAACAujHAueBAABgAuibAuhdAADCAACuAADAAADYAuwfAundAABeAuvHAuuDAurBAABgAutbAAEKAABEAABsAADIAu6HAu5DAu0BAABgAu4bAu3dAAB6AACuAABcAABsAAAAAvXfAvMFAvHHAvABAABgAvCbAACGAvGDAvFdAABmAABGAACOAvLDAvKdAABmAABGAACgAvWHAvVDAvQBAABgAvUbAvTdAAB6AABGAADyAABsAABiAAAEAwAfAvzFAvmHAvlNAveBAABgAvgbAACGAvkDAvjdAABmAAA8AACSAABIAvyNAvtBAvsDAvrdAABmAAA8AAAIAvxDAvwdAABmAAA8AAAIAABIAv_NAv-HAv9DAv4BAABgAv8bAv7dAAB6AAA8AAEMAABsAAECAABIAAAaAy9BAxkbAwvLAwaDAwHdAAB4AwZfAwKNAADOAwSPAwNhAACSAwPHAAAIAwRFAABcAADIAwYhAwVHAABUAwXFAABcAABiAABGAACuAwuFAwdfAABcAwhNAwgdAADeAACuAwpPAwodAwlHAAA6AwnhAAA8AADYAACuAwthAwsHAABUAACgAAAEAABsAxNPAxMNAw9fAw0FAABcAw2hAAAEAw8DAw5HAAD4Aw7dAAB4AADIAABsAxHFAxAhAADyAxCHAABiAxGDAxFdAAB4AACuAADYAxLDAxKdAAB4AACuAABsAABIAxbhAxQHAABUAxaFAxTfAABcAxZNAxYDAxXdAAB4AACuAAAIAABIAAECAxjfAxeFAABcAxiDAxhdAAB4AAA8AABsAAAaAy8fAyVNAx-FAxxPAxqHAABiAxshAAAEAxwdAxvDAABmAACiAABAAx1LAx0dAABeAABAAx9hAx4HAAAAAx8dAx7DAABmAAAIAABAAACeAyIPAyHdAyChAAAEAyGDAyFHAAEOAADGAABsAABAAyMLAyLdAABeAABAAyUhAyTDAySdAyRHAABuAAECAABAAABsAACeAy7LAyqPAyhFAygdAybHAACQAydDAABmAyfhAAA8AACiAABAAypDAykHAAAIAyodAynhAAA8AADGAABAAABsAy6hAyzFAyuHAAAAAyyDAyxdAABmAABAAACgAy5DAy4HAy3dAABuAABAAABiAABsAACcAABIAACWA0ZFAzsfAzXHAzMNAzDPAABiAzLDAzGLAAACAzIhAAAAAzKdAABmAAA8AAAYAzWDAzVLAzQPAAAIAzShAAAAAzUdAABmAABGAABIAAAYAzlPAzghAzbNAAAEAzfLAzeDAAASAAAYAABIAzkDAzjdAABmAADKAAAYAzrNAzqLAzpDAAACAAAYAADiAAA-A0CNA0BDAz4HAzxPAABiAzzLAAACAz3hAz2dAABuAACuAAAaA0AhAz9PAz8dAADkAACuAz_LAAACAADiAAAiAAAYA0OPA0NLA0MDA0HHAAAIA0LhA0KdAAA8AACuAAAiAAAYAABIA0YLA0XHA0WhA0VDA0UdAABuAACuAAAYAAAEAAA-AABIAAAwA72hA4nPA2kHA1LfA0gNAAAEA0iFAAAAA02LA0lDAAAIA01VA0uRA0pBAADiA0rbAACeA0tdAAA8AAB4A00BA0xbAABUA0zdAAA8AADoAAAwAABsA1KDA1BBA1AVA07RAAAYA09bAABUA0_dAABuAABOAABIA1JRA1IVA1FbAACiA1HdAABuAADeAABIAAAwAAACA1zdA1OLAAA8A1kNA1RFAABiA1bBA1UDAABuA1aVA1XRAADKA1ZbAABUAACWAABsA1jRA1eDAABuA1iVA1hbAABAAABcAABsAAAwA1mDAABuA1yVA1tBA1qRAADKA1sbAABUAACWA1xRA1wbAABAAADOAAAqAABIA2NbA12BAABUA2CDA15LAAAIA2BNA18FAABiA2ARA1_VAACiAACuAAAwAABeA2MFA2FNAABiA2LLA2KVA2JRAACeAADsAACuAABeAABmA2jRA2aBA2ZVA2SLAADiA2YNA2VFAABiA2XDAAAYAABmAABeAACuA2iDA2hFA2eNAABiA2gLAAAIAABeAABcAAB4AACWA4mFA3TNA2ofAAAEA2-DA21BA2sLAAACA2ubAADyA20RA2xVAAAYA2zdAADkAACuAACWA23dAADkA29bA28VA27RAAD0AABgAACuAADSA3KBA3JdA3CLAAA8A3IVA3FRAAEiA3HbAADyAACWAABCAADUA3SdA3RRA3QVA3PbAABAAADSAABCAABgAADUA4BLA3qDA3XfAAASA3hBA3abAACSA3gRA3dVAAAYA3fdAAA8AACuAACWA3pbA3oRA3lVAACeA3ndAAA8AACuAABgAADSA3sdAAA8A4AfA3_VA36BA33RA3ybAABcA30pAAAWA32rAACyAAC4A35bAABcAAB6A3-RA39bAACeAAB4AABgAABCAADUA4lDA4UfA4FdAABmA4NbA4MVA4JBAABcA4LRAABWAABgAABIA4TRA4SVA4RBAAAYAABMAABIAABOA4kVA4dRA4YBAAAYA4cbA4bdAABAAABeAADSA4jbA4iBA4hdAAB4AABeAABgAACWAABIAACwAAByA6fHA5WfA4rFAAAAA5VNA5CLA4vDAADaA45BA4ybAABUA44VA41RAADqA43dAABeAADoAABsA5BVA5ARA49bAAB2A4_dAABeAAB4AAAwAABsA5UDA5FdAABuA5NbA5MVA5JBAABUA5LRAACiAAAwAACaA5TRA5SVA5RBAAAYAADuAACaAAAyAAA2AAAsA6eNA6NLA5sFA5bdAADEA5rVA5kRA5fBAAB0A5hDAAACA5jbAADWAAB4A5mDAAACA5qBA5pbAABUAACWAADsAACuA5-BA5vbAABUA53DA52RA5zVAAAYA51dAABuAACuAACWA59VA58RA57dAADKAABmAACWAABsA6MRA6LbA6GVA6DdAABAA6FDAACiAABmA6KdA6JDAABuAABsAACuAABcAAAwA6ddA6QDAABuA6cVA6XBA6URAADKA6WbAABUAACWA6bRA6abAABAAADMAAAuAACaAABqAAAsA71NA7OLA7NFA64fA6lDAAACA6vBA6uVA6pRAAB0A6rbAABcA6tdAABeAAB6AABCA63RA62VA6zbAAB2A61dAABeAAB4AABCAABgA66DAAACA7EBA7DdA7CVA6_RAAB0A7BbAADeAACWAABCAADUA7MRA7LVA7KbA7JdAABAAADUAADSAABCAABgAAByA70FA7zDA7ifA7hVA7aRA7VBAAAYA7XbAABWA7ZdAABmAAA6A7gBA7dbAABcA7fdAABmAAAyAABgAACaA7yVA7rRA7mBAAAYA7qbA7pdAABAAABqAADSA7xBA7wbA7vdAAB4AABqAACWAABgAACaAAAIAAByAAAsBAafA-ZFA9GNA8jdA78LAABeA8SPA7_HAABiA8JBA8CDAABmA8IVA8FRAAC0A8HbAABcAACAAABCA8RRA8MDAABmA8QVA8PbAABAAABUAABCAABgA8iVA8VDAABmA8bBA8YRAAC0A8abAABcAACAA8hHA8gRA8fbAABAAACSAAAuAAAIAACaA83HA8mPAABiA82LA81VA8qDAAACA8wBA8tRAAB0A8vbAABcAACAA80RA8zbAAB2AAB4AACCAACIAAA8A9FDA9EVA8_RA88BAAAYA8-bAABWAABUA9DBA9CbAABcAACAAABgAACIAABuA-YPA9vHA9cLA9LdAACQA9bVA9URA9PBAADiA9RDAAAIA9TbAAEaAAB4A9WDAAAIA9aBA9ZbAABcAACAAACCAACIA9uVA9tdA9mRA9hBAAC0A9jDAABmA9lbAABAAAEkA9oDAABmA9sBA9rbAABcAACAAAAqAABaAABIA-BDA9ydAABmA96BA95VA92RAAAYA94bAABcAACAAACIA-ARA9_VA9-bAABWAABUAACIAABgA-NBA-MLA-LVA-IRA-HdAAC0AABuA-KbAABcAACAAABCAACwA-XRA-WLA-VVA-UbA-TdAABAAABuAABUAABCAACwAABgAAAsA_rNA_qHA_DPA-wBA-nDA-gbAAD4A-mRA-jVAAAYA-ldAAEOAACIAACAA-vdA-qbAAD4A-uRA-tVAAEwAABsAACAAAEUA-6DA-5RA-0dAAEOA-4VA-3bAAEYAAEWAACIAAAwA_CRA_BdA_AVA-_bAABAAAEWAABsAAEUAAAwA_XLA_GdAABeA_WDA_PBA_OVA_LRAAAYA_NbAADOAACAAACIA_VRA_UVA_TbAAB2AAEWAACIAAAwAAEUA_pDA_oVA_hRA_cBAAAYA_gbA_fdAABAAAA8AAEWA_nBA_mbA_ldAAB4AAA8AACAAAAwAACaAAA2AAByBAZPBAYHBADLA_wDAAAIA_6BA_5VA_0RAADiA_4bA_3dAAA6AAEUAACAAABsBACRBABVBAAbA__dAABAAAEUAAEWAABsAAAwBAXVBAORBANDBAIBAAAYBAMbBALdAABAAABaAAEWAAACBAWBBAVdBAUDBATbAAB4AACAAAACAABaAAAwAABIAAByAAAsAAAm"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0319


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0319

open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 9), (3, 5, 10), (4, 5, 9), (4, 5, 10)]

private theorem triangle_roster : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem fixed_weights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster triangle_roster fixed_weights

#print axioms weights_checked

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0319


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0319

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_000 :
    witnesses000.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_000 : witnesses000.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_000 blocker listed)

theorem checked_weights_001 :
    witnesses001.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_001 : witnesses001.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_001 blocker listed)

theorem checked_weights_002 :
    witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_002 : witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_002 blocker listed)

theorem checked_weights_003 :
    witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_003 : witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_003 blocker listed)

theorem checked_weights_004 :
    witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_004 blocker listed)

theorem checked_weights_005 :
    witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_005 : witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_005 blocker listed)

theorem checked_weights_006 :
    witnesses006.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_006 : witnesses006.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_006 blocker listed)

theorem checked_weights_007 :
    witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_007 : witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_007 blocker listed)

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002
#print axioms checked_003
#print axioms checked_004
#print axioms checked_005
#print axioms checked_006
#print axioms checked_007

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0319


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0319

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_008 :
    witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_008 : witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_008 blocker listed)

theorem checked_weights_009 :
    witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_009 : witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_009 blocker listed)

theorem checked_weights_010 :
    witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_010 : witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_010 blocker listed)

theorem checked_weights_011 :
    witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_011 : witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_011 blocker listed)

theorem checked_weights_012 :
    witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_012 : witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_012 blocker listed)

theorem checked_weights_013 :
    witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_013 : witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_013 blocker listed)

theorem checked_weights_014 :
    witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_014 : witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_014 blocker listed)

theorem checked_weights_015 :
    witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_015 : witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_015 blocker listed)

#print axioms checked_008
#print axioms checked_009
#print axioms checked_010
#print axioms checked_011
#print axioms checked_012
#print axioms checked_013
#print axioms checked_014
#print axioms checked_015

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0319


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0319

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_016 :
    witnesses016.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_016 : witnesses016.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_016 blocker listed)

theorem checked_weights_017 :
    witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_017 : witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_017 blocker listed)

theorem checked_weights_018 :
    witnesses018.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_018 : witnesses018.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_018 blocker listed)

theorem checked_weights_019 :
    witnesses019.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_019 : witnesses019.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_019 blocker listed)

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018
#print axioms checked_019

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0319


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0319

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0319
