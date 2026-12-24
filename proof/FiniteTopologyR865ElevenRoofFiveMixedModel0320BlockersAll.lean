module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0320

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1856, 384, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 68, 72, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 516, 552, 560, 1025, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [72], [65], [130], [132], [257], [136], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98316, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081356, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572876, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589930, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081450, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572970, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨1081536, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨921, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨853, ⟨[(0,6), (3,6), (1,7), (3,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨1283, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨1690, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨99930, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591450, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1082970, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1574490, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨5130, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨25856, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨104448, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨595968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1087488, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98470, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6156, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨41059, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨43264, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨29705, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨4361, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨49248, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨45324, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨2403, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨40965, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨24579, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨47113, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1381, ⟨[(0,6), (3,6), (2,7), (3,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨55306, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨42336, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨54284, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨26976, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨28938, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨24677, ⟨[(0,6), (3,6), (2,7), (3,7), (0,9), (2,9)], [65]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4666, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨78080, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98496, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83397, ⟨[(0,6), (3,6), (3,7), (4,7), (0,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81930, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨73737, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50437, ⟨[(0,6), (3,6), (0,8), (2,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52224, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨82118, ⟨[(2,6), (3,6), (3,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87040, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49158, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨1579008, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24745, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨29088, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨2309, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6310, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨2614, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨88070, ⟨[(2,6), (3,6), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82080, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3078, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨79877, ⟨[(0,6), (3,6), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50633, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (2,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨41161, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49354, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨73891, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4515, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨819, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨594181, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86275, ⟨[(0,6), (2,6), (0,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100617, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2505, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨594950, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨78851, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26886, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨99689, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1449, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨107936, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88160, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42412, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [72]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101536, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29126, ⟨[(2,6), (3,6), (3,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨44201, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨4549, ⟨[(0,6), (3,6), (3,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨5318, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨51625, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨103430, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27052, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [72]⟩⟩,
  .edge ⟨102661, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27082, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨27653, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨27849, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨3244, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨102755, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3274, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99990, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42246, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨30825, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨107786, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101008, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44035, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨29036, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (2,9)], [72]⟩⟩,
  .edge ⟨6250, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99749, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49324, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨73925, ⟨[(0,6), (3,6), (3,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5228, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨84419, ⟨[(0,6), (2,6), (3,7), (4,7), (0,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76224, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1086560, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46185, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨76198, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54464, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨76138, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨75018, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76044, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨75168, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30885, ⟨[(0,6), (3,6), (2,7), (4,7), (3,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨101386, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨76965, ⟨[(0,6), (3,6), (2,7), (4,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45418, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨85184, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1083657, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51459, ⟨[(0,6), (2,6), (0,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨1602565, ⟨[(3,5), (4,5), (0,6), (3,6), (2,8), (4,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29893, ⟨[(0,6), (3,6), (3,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨100771, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨85004, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081510, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45478, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨83209, ⟨[(0,6), (4,6), (0,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1577221, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55456, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨75206, ⟨[(2,6), (3,6), (3,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47267, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82028, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨75116, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86373, ⟨[(0,6), (3,6), (2,7), (3,7), (0,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨78949, ⟨[(0,6), (3,6), (2,7), (3,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨79971, ⟨[(0,6), (2,6), (2,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42442, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨45504, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨53669, ⟨[(0,6), (3,6), (2,7), (4,7), (0,8), (4,8), (2,9), (3,9)], [65]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨76995, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84329, ⟨[(0,6), (4,6), (2,7), (3,7), (0,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46275, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨53699, ⟨[(0,6), (2,6), (3,7), (4,7), (0,8), (4,8), (2,9), (3,9)], [65]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AhuZAMxXAEofAAFhAAAyAB5HAAIFAAA6AAyNAALPAAAwAAfLAAODAADeAAQVAAAqAAYBAATRAABEAAVbAABQAAXdAABGAAAuAAeRAAbbAAA-AAddAABGAABOAAAYAAxdAAiDAABUAAqBAAlRAABEAAnVAABwAApbAABQAAD6AAsVAABwAAwRAAvbAAA-AACSAAAYAACGABQBAA9DAA2RAABEAA4VAAAsAA6bAABQAA8dAABUAAAuAA_RAABEABJPABILABDVAABuABFbAABQABHdAAEaAAAuAAAkABPdABMVAABwABObAABQAAEcAAByABkDABTdAABUABdPABWLAAAMABYVAAAsABcRABbbAAA-AABeAABSABjbABgRAAA-ABiVAAAsAABmAADkAB4LABvPABoVAABuABuRABrbAAA-ABtdAAEaAABOAAAYAB3bAByRAAA-AB2VAB1dAABwAAByAAAYAADkAAAkADPPAB8NAAAwAC2DACTFACALAACAACKBACDVAACIACFRAAB-ACHbAABMACJdAAB2AAAuACMVAACIACSbACPRAAA-ACRdAAB2AAEWAABqACnLACeBACXRAACUACZVAABuACbbAAEeACddAAEaAAAuACgVAABuACmbACjRAAA-ACldAAEaAAEWAABqAC1dACqVAABwACwBACtRAAEIACvbAABOAAEiAC0RACzbAAA-AABqAABSAAEgADOdAC5LAAEaAC7VAABwADNnADGRAC_pAAA2ADFFADCBAAB-ADEbAAA-AABqAAAkADMBADLFADKbAABMAAD2AAAkAAAYAAAGAABoAELDADoFADdBADURAAB-ADWdAAB2ADcLADZVAACIADbbAABMAAAuAACGADfdAAB2ADnLADiVAACIADmRADlbAAA-AABqAAEWAACGAEKNAD7LADsVAAAqAD0BADvRAABKADxbAAA8ADzdAABGAAAuAD6bAD3RAAA-AD5dAABGAAEWAABqAEJdAD-VAABwAEEBAEBRAAEIAEDbAABOAAD6AEIRAEHbAAA-AABqAACoAACGAAASAEnLAESNAEPVAAAqAERdAABGAABoAEmFAEdBAEWRAAB-AEaVAEZdAABwAABoAEcbAABMAAD2AElbAEgRAAA-AEkVAEjdAABwAABoAAAYAABqAAASAAAMAI0FAGDNAEsPAAAwAFWLAEvHAAA6AExDAAAkAFFhAE8BAE1RAAB-AE3VAAAqAE5bAACKAE7dAACsAAAuAE-VAAAqAFERAFBbAABiAFDdAACsAABOAAAYAFHVAAAqAFPRAFKBAAB-AFObAFNdAABaAABoAABqAFVbAFUBAFTdAABeAABoAAAYAADWAFYHAAA6AFuhAFtDAFkBAFdRAAB-AFfVAACIAFhbAACKAFjdAACEAAAuAFmVAACIAFsRAFpbAABiAFrdAACEAAB6AACoAAAMAGCDAF5BAFyRAAB-AF0VAACIAF4bAF3dAABOAACGAACqAF7VAACIAGBRAGAbAF_dAACkAACGAABqAACoAAAMAGFHAAA6AG3DAGihAGJVAACIAGVRAGMBAAB-AGSPAGPLAACAAGRdAACEAABGAGUbAABiAACOAGbPAGYLAACAAGadAACEAABGAGddAACEAGhBAGgbAACKAAAuAACMAG2PAGlLAACAAGnVAACIAGvRAGqBAAB-AGubAGtdAACkAABGAABqAG1BAG0bAGzdAABOAABGAABWAACmAABkAIZPAHmhAHLLAG8VAABuAHEBAG_RAAB-AHBbAACKAHDdAACGAAAuAHKRAHHbAABiAHJdAACGAABOAAAYAHZBAHOnAAA0AHYpAHRbAACKAHTRAAB-AHXVAHWdAAB0AABGAABWAAAIAHlbAHkpAHdRAABiAHfnAAA0AHjVAHidAAB0AABGAAAYAAAIAAA8AH4LAHpVAABuAHxRAHsBAAB-AHwbAHvdAAB8AABoAABqAH3bAH2BAH1dAAD8AABoAAAYAADWAH-BAH9nAH8pAAB4AAAIAAAGAIYbAIXdAIGVAIFnAIEpAAB4AAAIAAAGAIOJAINRAIMnAILpAAB4AAAIAAAGAAAYAIWTAIVRAIUnAITpAAB4AAAIAAAGAAAYAAAcAABGAAA8AIzhAIoBAInpAIenAAA0AImdAIhbAACKAIjVAAB0AIlRAAB-AAEqAACQAAAOAIyLAIxbAIsRAABiAIwVAIvdAAB0AACQAAAYAACOAAAMAABkAKuNAKFHAJcDAI5LAADeAI7VAAAsAI9PAAAwAJNhAJGBAJBRAABEAJDbAABqAJFdAABoAAAuAJMbAJJRAABiAJLdAABoAABsAABMAJVRAJQBAABEAJUbAJTdAABcAACGAABMAJbbAJaBAJZdAABOAACGAADgAACqAJePAAAwAJwLAJvdAJiVAAAqAJqBAJlhAACsAJnRAABEAJpbAADUAADSAJuRAJtbAABaAABMAAAYAAB2AKEhAJ7BAJ0RAABEAJ2bAABqAJ6VAJ5dAAB0AAB2AADSAKDbAJ-RAABiAKCVAKBdAAB0AAB2AAAYAABMAAA4AKthAKIPAAAwAKcLAKLdAACsAKbDAKUBAKPRAABKAKRVAAAqAKTbAAEoAAAuAKWVAAAqAKaRAKZbAABiAABMAABsAAB2AKsDAKrdAKgVAAB0AKmBAKjRAACaAKlbAABOAACuAKqRAKpbAABiAABMAACoAADiAAAMAAAAAMKHALjDALMBAK_hAK0dAABoAK2RAABEAK4VAAAsAK-LAK7PAAAMAK9bAABqAAAuAABGALLPALCLAAAMALEVAAAsALGRAABEALKbALJdAABOAABGAABWAABkALYPALPLAAAMALRVAAAsALXRALWbALVdAABcAABGAABMAABSALihALbdAABoALhbALeRAABiALgVAAAsAABsAABMAABkAMJLAL0PALzdALoVAABuALuBALrbAAB6ALtRAABEAADSALyRALxbAAB8AABMAAAYAAB2AMIhAL_BAL4RAABEAL6bAABqAL-VAL9dAAB0AAB2AADSAMHbAMCRAABiAMGVAMFdAAB0AAB2AAAYAABMAABkAAAkAMwPAMvhAMeLAMPdAACGAMRVAABuAMdDAMYBAMVRAACUAMXbAACSAAAuAMcRAMbbAABiAABMAABsAAB2AMuDAMtdAMiVAAB0AMoBAMlRAACaAMnbAABOAABWAMsRAMrbAABiAABMAABSAABGAAAkAAAAAAASAXZVAR4RAOfHAM2DAAAsANeFAM5BAABEAM_fAM8bAABIAM-dAABYAABOANPNANCLAADmANEPAAASANKhANHbAABiANJdAAB0AABOANObANNdAAAuAACGAACSANXPANSLAABuANWbANVdAAAuAABGAAA8ANdhANabAABiANcdAAB0AABOAABkAOALANhPAABuANxdANkhAAB0ANsNANnfAABGANpBAABEANrbAAAuAABMANuBAABEANwbAAAuAADkAN_fAN4NAN1BAABEAN3bAABWAABOAN6BAABEAN-bAN9hAABiAAByAABOAAB2AOOdAODBAABEAOFbAAAuAONNAOKPAOJfAADyAABMAOMhAAB0AACSAAAkAOeNAOXPAOWfAOTbAAEsAOVBAABEAABOAAB2AOdhAOaBAABEAOcbAABiAABOAACGAAAkAQJhAPSPAOjLAABuAO5NAOuFAOnBAAC2AOpDAAC4AOrbAABiAOtdAAB0AABOAOwfAABkAOybAABiAO4BAO1DAAAYAO3dAAB0AAB2AABMAPHDAO8BAAAYAPCFAO_fAAC8APBdAAB0AABGAPEbAABiAPGdAAB0AABeAPRFAPKdAAB0APQfAPNBAADCAPPbAABiAABOAABGAAAkAPyFAPfBAPWDAAAYAPeLAPZNAABSAPbfAADCAPddAAB0AACQAAAMAPtDAPifAAC8APqNAPlbAABiAPnLAAAkAPpdAAB0AAB6APsbAABiAACOAPvbAABiAPxdAAB0AABOAQINAP_LAP2fAAC-AP4bAABiAP-BAP7DAAAYAP9dAAB0AAB2AABMAQHDAQCdAAB0AQEBAAAYAQGbAABiAAB6AAAMAAASARDPAQMLAABuAQiNAQXFAQQBAAC2AQWbAQTDAAC4AQVdAAAuAABoAABqAQhfAQabAAEsAQgBAQdDAAAYAQfdAADyAABoAABqAAAAAQ0DAQtFAQmBAAAYAQsbAQpdAAAuAQrfAADSAABGAABqAQzdAQwBAAAYAQybAAAuAABqAAEgARCFARBdAQ4bAAAuARABAQ_nAQ8fAABsAQ-pAAEYAAAIAAAGAABqAABoAAAkARlNARcLARRfARIbAABWARQBARLFAABSARNDAAAYARPdAABGAABoAABqARbFARUBAABSARWDAAAkARabARZdAAAuAABoAABqAAAAARkDARjdARgBAAAYARibAAAuAABqAACGAAAMAR3fAR2FARtDARqBAAAYARsbAADSAABqAR1dARwBAABsAR0LARzbAAAuAABqAAAMAABoAAASAABkAT4HAR7DAAAsAS_FASafASHNASALAADmASCPAAASASEdAABYASGhAAAAAACGASJdAABYASTBASMbAABMASSLASPPAABuASRhAAAAAADqAABaASZLASWPAABuASYhAAAAAADoAABKASsNASdLAADmASfPAAASASnBASmbASjdAABCASlhAABqAACGAAA-ASrhASqdAAB0AAEIAAEOAS2PASvLAABuAS1BAS0bASzdAABCAABGAAA-AABKAS-hAS5dAAB0AS9BAS8bAABqAAA-AAEIAABkAT3BATeLATPdATEPAABuATKNATHfAABGATJbAABCAAA-ATMhAAB0ATObAABCAADqATdfATWNATTPAABuATVbAADuAACkATYPAABuATcbATbhAABqAAByAACkAAB2ATqdAThbAABCATnPATmNATlfAADyAAA-AAAkATphAAB0AADwAT2NAT1fATwPATvbAACOAACkAT0bATzhAABqAACGAACkAAB2AAAkAAB-AVuPAU1fAUQNAT9hAABkAUDFAUADAAC4AUCdAADyAABoAUFLAABuAUPbAUIpAAAOAUOBAULDAAE0AUNdAADyAABoAAB-AAD4AUSLAABuAUqDAUdFAUWhAAC8AUYdAAB2AUcBAUbbAABMAABaAAEyAUpBAUkbAUhdAABOAUjhAACiAAEgAUodAUnhAAB0AAD4AABaAAB-AU0FAUzBAUubAABMAUyhAUxdAAB0AABaAAD0AABKAAAkAVhFAU4LAABuAVKNAVDBAVCbAU9DAAC4AU_dAAEMAVBhAADkAABoAAA-AVFDAAC4AVJdAVIhAAB0AACcAAEIAVUDAVTdAVOhAAB0AVSBAVRbAABOAAA-AACcAABGAVgBAVfdAVYhAAB0AVebAVdnAVcpAAEKAAAIAAAGAAA-AABGAABKAVtBAVshAVlLAABuAVndAAB0AVrDAVqbAACiAAA-AAB2AAAAAAB-AW-NAWXfAWCLAVzhAAC-AV5FAV2dAABGAV4DAAAkAABoAWBBAWAbAV9DAAA8AV_dAABGAABoAAD4AAB-AWWDAWJFAWGhAAC8AWIdAAB2AACGAWVBAWQbAWNdAABOAWPhAACiAACGAWUdAWThAAB0AAD4AADAAAB-AAAMAWzFAWqBAWpbAWiDAWdhAACiAWfLAAAkAWhdAABOAACGAWoLAWldAABeAWnhAAEmAABoAAAMAAA-AWyhAWtdAAB0AWxDAWwLAAAkAAC6AAEIAACcAW9hAW8BAW3dAAB0AW7DAW6bAACiAAA-AAB2AAB-AAAAAXQhAXPBAXOFAXHDAXEfAAC8AXGbAACiAAA-AXJdAAB0AXNfAXMbAABMAADEAACQAAASAACeAXYfAXXFAXWBAXVbAABMAADqAACeAAASAABkAc_RAbGFAZhfAYcNAXnPAXgBAAC2AXiHAAASAXkbAAEsAXmhAABkAABqAX7HAXqBAABEAXyLAXtDAAAkAXvbAABIAXxdAABGAABOAX0hAAAAAX2bAABIAX6DAX5dAAB2AACGAACSAYJBAX-hAADCAYEDAYBLAAAkAYDdAAB2AACGAYILAYHdAABGAABoAAAMAYTDAYMLAAAkAYOdAAB2AYSbAYRhAABiAACGAAB6AYbLAYWdAABGAYabAYZhAABiAABoAABOAAAMAYyHAYfBAABEAYxLAYoPAYjDAAAMAYlbAABIAYndAADiAABOAYqhAAAAAYsbAABIAYwDAYvdAAB2AAEEAAEwAAAqAZMDAY9BAY8LAY3PAACUAY5hAADCAY7dAAB2AAEEAAAqAZLLAZEPAZBbAAEUAZDhAAA4AABqAZGdAAB2AZKbAZJhAABiAAEEAADIAAAqAZgPAZXhAZQBAADCAZWLAZTbAABiAZVdAACGAABOAAAqAZfLAZedAZbBAAEuAZdbAAB8AABqAABoAAAqAADOAaZNAZ2BAZlPAAC2AZvhAZudAZpHAABEAZrDAACaAZtLAAEkAAAMAABwAZ1LAZyDAAAkAZ0HAABEAAD-AACwAaMDAZ5LAAAkAaDPAaCdAZ9HAAASAZ_bAACyAaBhAAByAABqAABwAaLhAaGbAABiAaKHAaJdAABoAABwAAC0AACwAaYbAaPhAABiAaXHAaSPAAASAaWLAaVdAADcAABwAACwAAD-AADaAaxPAawLAalBAaeDAACUAagHAABEAakhAajdAACGAABwAAD-AavdAaobAAB8AauDAarHAAAMAathAACGAABqAADaAABwAAAqAbFhAa8HAa1BAABEAa7dAa4DAABoAa6bAABiAADaAABwAbEDAbBBAbAdAACaAABwAbDbAABiAACOAADOAABkAc-DAb9HAbKBAABEAbkLAbZdAbOPAAAMAbUNAbRfAABGAbTbAABcAABMAbWhAABoAbYbAABcAADkAbjbAbeNAbdfAAECAABwAbgPAAAMAbihAABiAAEEAADGAbwdAbnbAABcAbphAABoAbvPAbuNAbtfAACQAABMAAAqAAEAAb8NAb7fAb2PAb1bAAEsAADGAb6bAb5hAABiAACGAADGAABwAAAqAcjPAcYfAcJNAcChAABkAcIdAcFBAAE2AcHbAAEsAABqAAEQAcXLAcMBAACUAcSbAcPdAAB8AcRhAABiAAEQAcWdAcVhAACGAABqAADGAAAqAcidAchhAccLAACGAceBAACaAcgbAABiAABMAAAAAABwAc9NAc8LAczfAcsBAcpdAABGAcrhAADMAAEQAcudAABGAcybAcxhAABiAAEQAADGAc7hAc2bAABiAc6BAc5dAACaAABwAABMAAAAAADKAAASAACIAgRfAe2FAd_NAdYPAdFHAAASAdRDAdILAAAkAdKdAAB2AdQbAdNBAABMAdPhAABkAAEWAAAuAdThAABkAdXBAdWbAABMAAD2AAAYAdqLAdbDAAAkAdjHAdedAABGAdiBAdhbAABMAAAuAAAYAdpBAdmbAABMAdodAABGAAAuAAAYAd2HAdthAAAAAd1bAdwBAABMAd0DAdzdAAB2AACGAAAYAAD6Ad-BAd9DAd6bAABMAd8dAAB2AAAuAAAMAACoAeXHAeWLAeLPAeEDAAAMAeGdAADiAeKBAeJbAABMAAAuAAAYAeNhAAAAAeVbAeQBAABMAeUDAeTdAAB2AAEEAAAYAADqAAAqAepDAeadAAB2AekPAejLAeibAefBAABMAehhAAA4AAEWAAAuAAAqAeoBAenbAABMAAAuAACeAe1PAe0LAezBAeubAABMAeyhAexdAACGAAAuAAD2AAAYAAAqAADOAfsNAfrDAfYHAfDLAe8PAAAMAe-dAABGAfCBAfBbAAA8AAAuAAB-AfLPAfGdAACQAfKBAfJbAACOAAAuAAB-AfXBAfSbAfPdAABOAfRhAABqAACGAfWdAfVhAABoAAD6AAAuAAB-AfiPAfbhAABkAfhdAfgBAffbAABOAAD4AAB-AAEQAfqLAfpBAfmbAAA8AfodAABGAAAuAAB-AADKAACIAgQLAf_PAf-DAfxHAAAMAf9BAf4bAf1dAABOAf3hAACSAAEQAf8dAf7hAACGAAD4AAAuAAB-AACIAgPHAgOBAgNDAgIbAgFdAABOAgHhAABqAAEEAgMdAgLhAABoAADqAAAuAACIAAB-AAASAAAqAhtbAg8BAg7dAgWDAABOAgqHAghLAgaPAAB6AgeNAgdFAABeAACIAgghAABqAABkAgpFAgoNAglPAAASAgnhAABqAACwAAAqAACIAg6FAgzNAgwPAgvhAADkAAD-AgyLAABeAAAMAg5PAg4LAg3hAACGAAD-AAAqAADOAACIAABwAhWHAhVDAhKLAhJFAhCNAAAkAhEPAAAMAhIhAhHdAABoAABwAABkAAB-AhUNAhTFAhOPAAASAhShAhRdAABoAABwAACwAAB-AAAqAAAYAhsFAhrDAhiNAhbLAAAkAhhPAhgdAhfhAAByAACcAABwAACoAhqPAhpLAhodAhnhAACGAACcAABwAAAqAACeAAAYAAB-AAA-A2sXAsFVAmgRAjPfAh0bAAA-AimBAiNHAh4FAAB-Ah6DAAAYAiENAh9PAACeAh_LAAAqAiBdAABwAiDhAACcAACGAiMLAiHPAACoAiJdAABwAiLhAACcAAByAAAkAiPDAAAYAibLAiSNAAAqAiUFAAB-AiaPAiXhAACwAiZdAABwAABoAAASAidFAAB-AilNAikPAihhAABkAijdAABwAABoAAAMAAAkAiodAABwAjODAi7HAisFAACIAi0NAivPAADOAixLAAAqAizhAAD-AACGAi4PAi3LAAAMAABeAi6hAAD-AADkAjFLAi-FAACIAjANAAAqAjEPAjDhAACwAABqAAASAjNPAjKNAjJhAABkAABqAjMFAACIAABeAAB6AABOAkrFAj2NAjTLAAAqAjlPAjWHAAASAjYBAAB-AjaDAACIAjgbAjddAAAuAjfhAADqAABoAjkdAjjhAAEEAABqAABOAjnDAACIAj1HAjqBAAB-AjwbAjtdAAAuAjvhAAD4AACGAj0dAjzhAAEQAACSAABOAAAMAj4DAACIAkMHAkDPAj8LAADKAj-BAAB-AkCbAkBdAAAuAABGAAA8AkLhAkGdAAEQAkIBAAB-AkKbAAD4AABOAABkAkiLAkbPAkQBAAB-AkWbAkTdAAAuAkVhAAD6AABoAkadAkZhAACGAABqAABOAkhdAkeBAAB-AkgbAAAuAACOAACQAkqPAkpdAkmBAAB-AkobAAAuAAA8AABGAAAMAljNAlMHAk7DAkwPAADOAkyLAAAqAk0BAAAYAk6bAk3hAAD2Ak5dAAAuAACGAABMAlLdAlCPAk_BAACeAlBbAAAuAABMAlELAAAqAlGbAAAuAlKBAlJhAAEWAAA4AABMAAB2AlOLAAAqAlaPAlZhAlSbAADqAlYBAlVDAAAYAlXdAAEEAAB2AABMAAAAAliDAlhdAleBAAAYAlgbAAAuAABMAADiAAAMAmLPAl6LAlvHAloBAACoAlqDAAAMAlubAltdAAAuAAB2AABMAl5hAlybAAD6Al4BAl1DAAAYAl3dAACGAAB2AABMAAAAAmKDAmDHAl-BAAAYAmCbAmBdAAAuAABGAABMAmJdAmGBAAAYAmIbAAAuAABMAABGAAAkAmfHAmUDAmThAmQBAAAYAmSbAAD2AABMAABkAmeLAmddAmYbAAAuAmcBAmbhAAEWAABkAABMAAB2AAAkAAASAoaFAmjDAACIAnlHAnAPAmnNAAASAmpLAADKAmzfAmshAAAAAmybAmvBAABMAmxdAABwAACaAABiAm7BAm6dAm3bAADGAm5hAAEQAABiAABGAm_dAm-hAAEQAADMAABGAnMfAnDdAABwAnFhAAAAAnLLAnKBAnJbAABMAABiAACaAACGAncNAnPLAAAqAnbBAnWbAnTdAADGAnVhAABqAACGAnadAnZhAAEQAABiAAB8AACUAnkhAnfdAAEQAnjBAnibAABqAAEsAAE2AABkAoZBAoALAn1dAnqNAAAqAnsfAABwAnyPAnvbAADGAnxhAACGAABiAn0bAADGAAEsAn_bAn-hAn5PAAEAAn7NAAAqAn9fAABMAACQAABoAABcAoMdAoDbAADGAoJNAoIPAoHhAAEEAABiAAAMAoLfAABwAAECAoYPAoTNAoShAoRbAADkAABcAABoAoXfAoWbAABMAABcAABGAAAMAABEAqAfApJNAoyPAofhAABkAopHAoiDAADOAomBAolbAACOAABiAoodAABwAACaAoxBAosdAABwAowDAovbAADaAABiAABoAABEAo0LAAAqApABAo3dAABwAo_bAo6DAADaAo-HAo9hAABqAACGAAAMAAB8ApIDApHHApEhAAD-ApGdAABwAACGAABEAACUAptBApYDApNbAADaApXhApQHAAD-ApWPApTLAACwApVdAABwAADcAAASAABiApsLApjPApchAACwApibApfHAAC0AphdAABwAABoAABiApldAABwAprHApqbApphAABqAAByAACyAAASAAAkAp_PAp2hApxLAACwAp1DAp0HAAD-AABEAAAkAp4dAABwAp-HAp9DAp8LAAAMAAEkAACaAABEAAC2ArGNAqxHAqYDAqFPAADOAqPhAqILAAAqAqKdAABoAqOBAqNbAABqAAB8AAEuAqXBAqSLAAAqAqWbAqVdAABOAACGAABiAADCAqoBAqbLAAAqAqjPAqidAqfbAADIAqhhAAEEAABiAAB2AqnbAqmhAABqAAA4AAEUAqqLAAAqAqwPAqvhAqudAAEEAAB2AADCAACUArFBAq0LAAAqAq-PAq9hAq8bAq5DAAEwAq7dAAEEAAB2AABIAAAAArEDArDbArCdAABOAADiAABIAAAMAABEAr8PArpHArcBArTDArMLAAAMArSdArPbAABOArRhAABoAABiAABGArbLAradArXbAAB6ArZhAACGAABiAAB2AAAkArohArjDArgLAAAMAridAABoAABGArnLArmdAACGAAB2AAAkAADCAr7BAr0LArzhArybArvDAACSArxdAACGAAB2AABIAAAAAr6DAr5bAr4dAABOAABGAABIAAAkAABEAsEBAsDHAsCbAsBhAABqAABkAAEsAAASAAC2AxnRAvoHAtzPAskNAsThAsMfAABkAsOFAAASAsQBAACeAsSbAADqAABMAsVBAACeAsXFAAASAsfDAsedAsbfAACQAsdbAADEAABMAAB0AsjfAsibAAA-AACiAAC8AtMfAsxFAsohAAAAAsqBAAB-AswdAstDAAB2AsvbAAA-AACiAAB0As7BAs0hAACcAs6dAs3DAAEIAs5LAAC6AAAkAAB0As9bAAA-AtFDAtALAAAMAtEdAtDhAABoAAEmAABeAtLhAtKLAtJdAACGAABOAAAkAACiAtiLAtPDAAAMAtdFAtSBAAB-AtYbAtVdAADAAtXhAAD4AAB0AtcdAtbhAACGAACiAABOAthhAtgdAACGAAB2AAC8AtyhAttFAtmBAAB-AtobAAD4AtsDAtrdAABoAABGAAA8AtxdAtwDAABoAAAkAABGAAC-AutfAuCFAt3BAAB-At5hAAAAAuBLAuAdAt9DAAB2At_bAAA-AACiAAB0AABuAusLAubNAuSDAuHBAABKAuJdAABGAuRhAuMbAAA-AuOnAAAGAuQpAAAIAAEKAAB0AuUdAABGAuahAuXBAACcAuZbAAA-AABOAAB0AujBAuiDAufdAAEIAuhhAACcAAB0AAC4AulbAAA-AurDAuqdAuphAABoAADkAAEMAAC4AABuAvTNAvSLAu7DAuyFAAAkAu0BAABKAu6bAu3hAAD0Au5dAABaAAB0AABMAvJFAu-BAAB-AvEbAvBdAABaAvDhAAD4AAB0AvIdAvHhAAEgAACiAABOAvRhAvQdAvNBAAEyAvPbAABaAABMAAB2AAC8AABuAvnhAviFAvhLAvYbAAD4AvgpAvbBAAB-AvfDAvedAABoAADyAAE0AAAOAABuAvmDAvldAABoAADyAAC4AABkAxmDAwjFAvsBAAB-AwGLAv7dAvwNAAAkAvyfAAB2Av4PAv1bAACkAv3hAACGAABqAv6bAACkAACOAwFbAwAPAv_hAADwAAB0AwCNAAAkAwEfAAA-AADyAABCAwWdAwJfAAB2AwRNAwQPAwNbAACkAwPhAAByAABqAABuAwVPAwUbAACkAADuAABuAwiPAwdNAwchAwbbAADqAABCAAB0AwhfAwgbAAA-AABCAABGAABuAxJfAw4NAwvPAwohAABkAwudAwrBAAEIAwtbAAA-AABqAAB0Aw3LAwyBAABKAw0bAAA-Aw2dAABGAABCAABuAxILAxHPAxABAw9hAAEOAw_dAAEIAAB0AxCbAAA-AxGdAxFhAACGAABqAABCAAASAADmAxdNAxcdAxTBAxOLAABKAxSPAxRhAADoAAAAAABuAxbbAxWLAABaAxaPAxZhAADqAAAAAABuAABMAABYAxlLAxkPAxjdAxihAACGAAAAAABYAAASAADmAAAsA1BHAzYhAyfPAx-NAxtfAABkAxvFAAASAx5DAxydAABoAx4BAx1LAAAMAx3bAABqAAAuAABsAx9BAx8bAABqAADSAAAYAyILAyBDAAAMAyDdAACGAyHBAyGbAABqAAAuAAAYAyUfAyLFAAAAAyTBAySDAyPbAABqAyRdAABoAAAuAAAkAABSAyebAyXBAABqAydFAycDAybdAABoAABGAAAYAABSAABWAzXLAzCNAyxDAykFAAAkAymdAABoAywbAypBAABqAyrnAAAGAyvfAyupAAAIAAEYAABsAAAuAy5FAy0dAAEgAy4BAy3bAABqAAAuAAAYAzBBAy8bAABqAzAdAy_fAABGAADSAAAuAAAYAzOFAzFfAAAAAzNbAzIBAABqAzMDAzLdAABoAADyAAAYAAEsAzWBAzRbAABqAzVDAzUdAABoAAAuAAC4AAC2AABuA0QPAzxFAzcNAAASAzmLAzfDAAAMAzldAzkBAzjbAAB6AABiAAAYAAB0AzwfAzvbAzqBAABMAzuDAztdAAB2AAB0AAAYAABiAAC-A0FBAz4DAz3bAz2dAABOAAB0AABiA0EfAz9NAz8bAACOAABiA0DbA0CLA0BdAAB6AAB0AAAkAABiAAC8A0PDA0ILAAAMA0ONA0NfA0MdAACQAAB0AADCAABSAAAYA1ALA0rNA0eDA0VFAAAkA0ddA0YfAABGA0cBA0bbAABOAABiAADCAAB0A0qBA0lFA0kbA0jdAABeAAB0AABiA0pfA0odAABGAAB0AAC8AAAYA03FA02fA01bA0wBAABMA00DA0zdAAB2AAB0AAAYAABiAABkA0_BA0-DA09bA08dAABOAAB0AABiAAC4AAC2AABuA2rDA2EFA1jLA1WdA1HNAAAkA1PPA1KhAACGA1OBA1NbAABOAABiAABEA1RfAAB2A1VbA1UBAABOAABEAAEsA1iBA1hbA1aNAAAkA1ePA1dhAACSAAB0A1gfAABMAADyAAAuAABEA2DPA10dA1nfAAB2A1vNA1uBA1rbAABOA1thAAByAABiAABEA1zBA1ybAABOAABWAABEA2ChA17NA16BA15bAADkAAAuAABEA2BfA2ABA1_bAABMAAAuAABEAABGAAB0AABuA2qBA2lfA2WNA2PPA2KhAABkA2ObA2NdAABOAAB0AABiA2VLA2SbAAA8A2UdAABGAAAuAABuA2kLA2jPA2ehA2bbAACSA2ddAACGAAAuA2ibA2hdAABOAAB0AABiAAASAADmA2pbA2odAABOAABYAABIAABEAAAsA-2fA6rFA4yNA3XHA2yPAAASA20hAAAAA3GLA23DAAAkA25dAABGA3FVA3ABA29RAABSA2_bAABMAABiA3ERA3DbAABWAABOAACaAAB0A3WdA3VVA3KDAAB2A3QBA3NRAABsA3PbAABMAABiA3URA3TbAAAuAACSAACUAABuAACGA3_DA3aLAAAkA3wPA3dhAABkA3nBA3gbAABMA3mRA3jVAAAYA3ldAAB2AAB0AABiA3vRA3ubA3rVAADSA3tdAAB2AAB0AABqAABEA3ydAAB2A3-VA35BA32RAAAYA34bAABMAAB8A39bA38RAADSAABEAAB6AABuA4XBA4MPA4DhAABkA4LdA4GbAABMA4KRA4JVAABsAAAsAABiAABoA4WLA4VVA4QRAABSA4SbAABMA4UdAABGAABcAAAsAAAMA4lhA4aPAABkA4kLA4jVA4iRA4fbAABWA4hdAABGAABOAABEAAAsAAAMA4xdA4wRA4vVA4qLAABGA4uPA4tbAAAuAABqAAAMAAAsAABEAABoA5cHA41hAAAAA5bPA5ILA45DAAAMA47dAADiA5HVA5CBA4_RAACoA5BbAABMAABiA5GRA5FbAACuAABOAACaAAB0A5adA5LDAAB2A5TBA5SVA5PRAABsA5RbAABMAABiAAAqA5ZRA5YVA5XbAAAuAAEoAAAqAABKAACsAAAwA6GDA6FPA50LA5hhAAA4A5rBA5kbAABMA5qRA5nVAAAYA5pdAAB2AAB0AABiA5zRA5ybA5vVAADSA5xdAAB2AAB0AABqAABEA52dAAB2A6EVA59BA56RAAAYA58bAABMAABaA6DhA6CRA6BbAADSAADUAABEAACsAAAqAAAwA6qLA6pVA6oPA6ZhA6SRA6NbAACqA6PBAADgA6RdAACGAABOA6YBA6VbAABMA6XdAACGAABcAABEA6hBA6cbAABMA6gRA6fdAABsAABoAABiA6nRA6mbA6ldAAAuAABoAABqAABEAAAwAAAsAADeA9dNA9cHA8rDA7KPA6xhAABkA69BA60LAAAMA62bAACOA68RA65VAAAYA67dAACQAAB0AABiA6_pAAAOA7JnA7CdAACQA7IbA7HVA7GRAAEqAAB-AAB0AACKAAA0A7-hA7tLA7oBA7PbAAA8A7RdAABGA7jVA7cJA7VTAAAcA7XRAAAYA7ZnAAAGA7bpAAAIAAB4A7eRAAAYA7gnAAAGA7ipAAAIAAB4A7lnAAAGA7npAAAIAAB4A7qnAAAGA7spAAAIAAB4A79VA72RA7xbAADWA7zBAAAYA71dAABoAAD8A78BA75bAABqA77dAABoAAB8AAB-AABuA8aLA8NBA8CbAAA8A8EpAAAIA8MRA8LnA8IVAAAYA8KdAABGAAB0AAA0AABiA8ZnA8QpAAAIA8YbA8XRA8UVAABWA8WdAABGAAB0AAB-AACKAAA0A8qVA8jBA8eRAAAYA8ibA8hdAABOAACGAABiA8pRA8obA8ndAAAuAACGAACKAAB-AABuA9BhA8uPAABkA9ALA8_VA84RA8zBAACmA81bAABWA83dAABGAABOA8-BA87bAABqA89dAABGAACkAAB-AACIAACAA9bVA9QRA9LPA9KdA9HBAACMA9JbAAAuAACKAACEA9PLA9OdAABGAACEAACAA9aBA9VPA9UbAACOAABiA9ZLA9YdAABGAACEAACAAAB-AACIAAA6A-1PA-MLA-LHA92hA9jDAAAMA9tBA9sVA9nRAACoA9pbAABqA9rdAACGAACkAACIA91RA90VA9xbAACqA9zdAACGAABOAACIAAB-A94DAAAMA-CBA-BVA98RAACoA-AbA9_dAAB6AACEAABiAACIA-KRA-JVA-IbA-HdAAAuAACEAACKAACIAAB-AAA6A-0HA-zDA-ghA-fVA-YRA-TbAADWA-VBAAAYA-XdAABoAABeA-eBA-bbAABqA-ddAABoAABaAAB-AAAqA-qBA-pVA-kRAAAYA-obA-ndAABOAACsAABiAAAqA-yRA-xVA-wbA-vdAAAuAACsAACKAAAqAAB-AAAkAAA6AAAwBDahBBnHBASPA_XDA-8LAAAMA_SNA-_FAAASA_JBA_CbAABqA_IRA_FVAAAYA_HdAABoAABwAAA-A_RRA_OVA_NbAAD2AABMA_QdAABoAABwAAB-A_WVA_VdAABoAABGAAAqA_7FA_aNAAASA_qLA_ddAACGA_pVA_kBA_hRAACoA_jbAABqAAA-A_oRA_nbAAD6AABOAAEIAABwA_6VA_zBA_ubAABqA_yRA_xdAAEWAABGAAA-A_5RA_4bA_3dAAAuAABGAAA8AABKAAAqBAHBBAGdA__LAACGBAFVBACRAAEWBAEbAABqAAA-AACIAAB2BARRBAQdBALLAACGBAPVBAObAAAuAABMAACIAAB2AAB-BBmNBAtDBAWdAABoBAsLBArVBAanAAAGBAiRBAdBAAAYBAfFAAAkBAhbAAD2AABMBAqpBAlFAAAkBApBBAobAABqAAA-AAB-AAA2AABwAAEaBBRFBA-LBAxdAAEgBA9VBA4BBA1RAABSBA3bAABqAAA-BA8RBA7bAAEiAABOAAEIAABwBBIBBBHVBBCbAABqBBGRBBFdAAEWAAEaAAA-AABuBBQRBBPVBBObBBNdAAAuAAEaAAEeAABuAACUBBlLBBcBBBbVBBWbAABqBBaRBBZdAAEWAAB2AAA-AACIBBkVBBjRBBibBBhdAAAuAAB2AABMAAB-AACIAACAAAAwBDZFBCwNBCTBBCADBBtLAAAkBB3PBBwbAADkBB2RBBzVAAAYBB1dAAByAABwAAA-BB_VBB6RAAAYBB-bBB9dAABOAAEaAAA-AABuBCSdBCJPBCEbAADkBCIRBCHVAABmAAAsAAA-BCRLBCQVBCNRAABSBCPbAABeAAA-AAAsAAAMAABUBCnDBCmRBCdPBCYdAAByBCcVBCbbAAEcAABQAABwBCfLAAAkBClVBCkbBCjdAAAuAAEaAABQAABuAABEBCvRBCuVBCtbBCsdAAAuAABUAABQAAAsAABEBDYPBDFLBC0dAACGBDEDBC9BBC8VBC5RAAAYBC7bAACSAAA-AABwBDDRBDCVBDBbAAD6AABQAABwAABEAABUBDXDBDWVBDPBBDKRAAAYBDObBDNdAABOAABGAAA-BDVRBDUbBDTdAAAuAABGAABQAABEAAAqAADeAAAwAAA6AAAy"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0320


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0320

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0320


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0320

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0320


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0320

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0320


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0320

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0320


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0320

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0320
