module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0460

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1920, 1408, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [68, 72, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [129], [130], [132], [257], [136], [260], [72]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98310, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98405, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98496, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨2130021, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130112, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145920, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2129926, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨792, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨1114118, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1619, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨165, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨1355, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨3075, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨103427, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2135043, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3150851, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24651, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨78923, ⟨[(2,6), (3,6), (0,7), (3,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨114848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55456, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨4488, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨87040, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25856, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨100744, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨106632, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47240, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨43264, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨49155, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨29088, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨41032, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42243, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨82080, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99925, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6307, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨107781, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨114693, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24616, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99661, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2131277, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2376, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨5125, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨50504, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨73864, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101381, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2132997, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52224, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨102728, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2134344, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53581, ⟨[(2,6), (4,6), (0,7), (3,7), (0,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨1685, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨49349, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨1421, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨79944, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2132360, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51597, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (3,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨2132624, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2136064, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨78888, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨55301, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨100653, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4397, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨27720, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨100917, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104448, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29832, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨4661, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨110848, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨106541, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1320, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨26976, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨28933, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨85184, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2132269, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51496, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨88160, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42336, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨45413, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨25392, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨49248, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨84998, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6150, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨198, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4694, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨45318, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨49318, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨5315, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨3269, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨98467, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29774, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [72]⟩⟩,
  .edge ⟨102699, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2347, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68]⟩⟩,
  .edge ⟨5222, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨73806, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82115, ⟨[(2,6), (3,6), (3,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81925, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3238, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨53550, ⟨[(3,6), (4,6), (0,7), (2,7), (0,8), (4,8), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨76877, ⟨[(2,6), (4,6), (0,7), (3,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24717, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨26883, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨27077, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨102963, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41003, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨44072, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨29123, ⟨[(2,6), (3,6), (3,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨4430, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [72]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101536, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107936, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30797, ⟨[(2,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨6245, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨99723, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29030, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (2,9)], [72]⟩⟩,
  .edge ⟨2446, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (3,8)], [72]⟩⟩,
  .edge ⟨103520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27046, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [72]⟩⟩,
  .edge ⟨27790, ⟨[(3,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [72]⟩⟩,
  .edge ⟨30859, ⟨[(2,6), (3,6), (0,7), (4,7), (3,8), (4,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨88067, ⟨[(2,6), (3,6), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84363, ⟨[(2,6), (3,6), (0,7), (4,7), (0,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨78080, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76038, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83336, ⟨[(0,7), (4,7), (0,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1118536, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86312, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86347, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42406, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨1114213, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨73773, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54278, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [72]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨75168, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45504, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨76846, ⟨[(3,6), (4,6), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54464, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨84270, ⟨[(3,6), (4,6), (0,7), (2,7), (0,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76195, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨75013, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨75110, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82022, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83278, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47149, ⟨[(2,6), (4,6), (0,7), (2,7), (3,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨75203, ⟨[(2,6), (3,6), (3,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44173, ⟨[(2,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨2710, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨41102, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨2130083, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨45475, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨79915, ⟨[(2,6), (3,6), (0,7), (2,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42437, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨50574, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (2,8), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨76224, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76133, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46126, ⟨[(3,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨46219, ⟨[(2,6), (3,6), (0,7), (4,7), (2,8), (4,8), (0,9), (3,9)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AhcfARfPAEcNAAFhAAAEAB5ZAAIXAABeAAyDAALFAACuAAfBAAOVAAC2AAQLAAAGAAYRAATHAAAsAAVbAAESAAXdAAA6AABOAAeHAAbbAAA-AAddAAA6AAAwAACUAAxdAAiVAAEWAAqRAAlHAAAsAAnLAACoAApbAAESAAEMAAsLAACoAAwHAAvbAAA-AAEcAACUAADIABQVAA9RAA2HAAAsAA4LAABCAA6bAAESAA8dAAEWAABOAA_dAAEWABJFABCBAABWABELAABCABIHABHbAAA-AADSAADAABLLAABCABPHABObAAA-AAD8AAEYABkRABTHAAAsABdFABcBABXLAAAYABZbAAESABbdAABsAABOAAAcABjdABgLAACoABibAAESAAEUAACqABwFABvBABoLAAAYABuHABrbAAA-ABtdAABsAAAwAACUAAAcAB4bABzHAAA-AB3LAB2dAACoAACqAACUAAD8ADPFAB8DAACuACUBACRVACAXAAC4ACCLAAAYACKRACFHAABuACHbAAE0ACJdAABsAABOACQbACNHAAA-ACPdAABsAAECAAD6ACTdAABsAAAuAC-XACpRACYHAABUACgVACbLAABwACdbAAA4ACfdAABiAABOACirAAAKACkbAAA4ACoLACndAACoAAAuAAB8ACzVACsLAABwACybACvHAAA-ACxdAABiAAECAAD6AC9bAC2HAAA-AC8LAC5rAAAKAC7dAACoAAAuAACUAAD6ADOdADBLAACoADNVADIHADFRAABYADHbAAA-AAD6ADMRADLbAAAwAAEyAADAAAAcAAD2AD1dADSLAACoADkVADVXAABiADjDADYBAAA6ADeHADbRAABYADdbAAA-AAD6ADiRADhbAAAwAAEMAACEAACsAD0BADnDAAA6ADzXADuHADrRAABUADtbAAA-AAD6ADyRADxbAAA4AAB8AACUAACsAABWAEbBAEGDAEFVAD6LAAAGAEARAD9HAAAaAD_bAABAAABOAEEHAEDbAAA-AAD6AAECAAAuAEaXAERRAEKHAABUAEQVAENLAABwAEPbAAA4AABOAAAuAEZVAEULAABwAEYHAEXbAAA-AAD6AAECAAAuAACsAADIAK6XAGHhAEgZAACKAFIFAEjDAAAAAE1BAEmVAABcAEodAABMAEuHAErbAAA0AEtRAAAyAAAwAEwLAAAYAE0RAEzbAAA4AABOAACUAFHLAE4VAADgAFAHAE7bAAA0AE9dAAAoAE_RAAAyAAAwAFCdAAAoAFGRAFFbAAA4AAAkAAAaAAAGAFcLAFLVAADgAFNdAAAoAFbBAFQDAAC6AFWHAFTbAAA0AFVRAAAyAAAwAFaRAFZbAAA4AAC8AADeAABWAFwHAFfRAAAyAFhbAAA0AFpVAFkdAABiAFoBAFnDAAAcAADqAACYAFvBAFuDAFtdAAA6AAAwAADCAABWAF8VAF3RAF0bAAA4AF2dAABiAABOAF7BAF6DAAAcAADeAACEAGGRAGFDAGEBAGBbAAA4AGDdAAA6AABOAABWAADCAACUAIDZAG0FAGLDAACsAGfBAGOVAABWAGQLAAAYAGYRAGTHAAAsAGVbAAA4AGXdAACAAABOAGeHAGbbAAA2AGddAACAAAAwAACUAGzLAGqHAGjRAAAsAGlVAABCAGnbAAA2AGpdAAAqAAAwAGsVAABCAGyRAGvbAAA4AGxdAAAqAAAkAAAaAAAGAHKLAG3dAAAqAHJBAG6DAABIAHCHAG9RAAAsAG_VAABCAHBbAAA2AAAwAHEVAABCAHIRAHHbAAA4AADEAAEiAADIAHwDAHdBAHOVAAAcAHWRAHRHAAAsAHTbAAA4AHVdAAA6AABOAHcHAHZbAAA2AHbdAAA6AAAwAACUAHnHAHgRAAAsAHibAAA2AHmVAHldAABiAADIAAEcAHvbAHqRAAA4AHuVAHtdAABiAADIAACUAAEMAH6HAHzRAAAsAH5dAH2VAABiAH4bAAA2AAEeAAEgAICbAH9RAAA4AIBVAIAdAABiAAEgAACUAADEAJ7FAIwDAIdVAISRAIJHAADsAILBAAAcAINLAADKAIPbAAA4AIRdAABiAABOAIUBAAAcAIWLAADKAIaHAIZbAAEsAAD6AIcdAABiAAECAInRAIgHAADsAImdAIjLAAC0AIlbAAA4AAB8AAAuAIvdAIqLAAC0AIuHAItbAAEsAAD6AACUAAAuAJWVAJDRAI4HAI1BAABuAI3LAACUAAAGAI6bAAA4AJABAI9LAAAYAI_dAABiAABOAJCdAABiAAAkAJNBAJMbAJHHAAEoAJJLAAAYAJLdAABiAAECAAD6AJPdAABiAJVHAJULAJTbAADaAAD6AAAGAAEEAJqRAJhBAJcHAJbdAAB2AAAuAJeLAAAYAJgbAAA4AAB8AJjbAAA4AJpHAJoLAJndAACeAAAuAAAGAAAmAJ2HAJ1bAJwBAJvdAADQAAAuAJ0LAJzdAABOAAAuAAAGAAD6AJ6BAJ5LAAAYAACUAAAaAKTDAKIBAKDRAKAVAAAcAKCdAAA6AAAuAKFVAAAcAKHdAAA6AAAuAKORAKNVAKMdAABiAADIAABWAKSVAKRdAABiAADIAABWAKnRAKeVAKXdAABiAKdLAKaHAACUAKcbAAA4AADEAAEgAKmLAKldAKiHAACeAKkbAAA4AADEAAAuAADCAK5HAKwVAKrdAABiAKvLAKubAADaAAD6AAEgAK4LAK3BAK2bAK1dAABOAAAuAAD6AABWAADCAADeAOcLAL9hAK-dAAAoALSbALBHAAA0ALRRALEVAADiALGZAACQALMDALJFAAAAALLBAAC6AABWALQBALPFAAAYAACsAAAcAABUALmDALVBAAC6ALXFAAAAALfVALaZAABCALeHALdRAACUAACYAADkALlZALkHALjRAAAsAAAwAACGAABWALyVALpZAABCALxFALsBAAAYALwHALvRAACUAADSAAAkAACsAL8BAL7HAL2FAAAYAL6ZAL5RAAAsAAAwAACsAACGAAAcANxDAMoFAMVZAMCBAAAYAMMHAMFRAAAsAMHVAABCAMJbAAEsAMLdAAC0AAAwAMURAMPVAABCAMRbAACyAMTdAAC0AACGAABUAMfHAMYbAAEsAMeRAMbVAACUAMddAAC0AAAuAAD6AMnRAMidAAC0AMmVAMlbAAEGAAByAAAuAABUANOBAM7ZAMsVAABCAM0RAMvbAAEwAMxHAAAsAMzdAAA6AACGAM6HAM3bAADYAM5dAAA6AAAwAABUANFHAM-bAADYANERANBVAACUANDdAAA6AAAuAAD6ANNRANMbANJVAABAANLdAAA6AAAuAAByAABUANgZANRVAABCANZRANUHAAAsANYbANXdAAA8AADIAADOANfbANeHANddAABOAADIAABUAAEcANwVANpRANkHAACUANobANndAAAwAADIAAByANvHANubANtdAABOAADIAAD6AABUAABWAOHZAN0VAABCAOGBAN3FAAAYAN_RAN6HAAAsAN-bAN9dAAA8AACqAADEAOFHAOEbAODdAABOAACqAAD8AABUAAAcAObFAOKBAAAYAOaVAOTRAOOHAACUAOSbAORdAAAwAAD2AAByAOZHAOYbAOXdAABOAAD2AAD6AABUAAAcAACsAQSDAPdHAO0FAOhhAAAAAOzVAOsZAOlBAABWAOnRAAAsAOpbAAEsAOrdAAEOAACWAOydAOvRAAE2AOxbAAEsAAD6AACgAABwAPOZAPNVAO-hAO5bAAA0AO7RAAAsAO9dAAAuAACWAPGBAPBbAAE-APDRAAAsAPFdAAA6AACWAPIRAAAsAPMbAPLdAACMAADIAAE6AABwAPcBAPZhAPSbAAA0APYVAPVRAADoAPXdAAA6AACWAABwAPbdAAA6AACgAADmAQRVAQAZAPpBAPiFAABWAPoRAPlbAABAAPndAAA6AABOAABUAPxFAPwRAPtbAACyAPvdAAEOAABOAABUAP5hAP4RAP1bAACQAP3dAAAuAABOAABUAP_bAP-RAP9dAAAwAADIAABUAAEMAQQRAQJFAQEhAAAAAQIbAQHdAAAwAACgAAByAQPBAQMbAABAAQOdAAA6AABOAADmAABUAABwAReBAQ1FAQ0VAQjhAQYdAABMAQebAQbRAABKAQdHAAA0AABUAQiRAQhHAABuAABOAACWAQlZAABWAQtRAQoHAABuAQsbAQrdAAAwAACgAAByAQzHAQybAQxdAADQAACgAAD6AABUAABwARdZARKhARBHAQ6bAAA0AQ8RAAAsARAVAQ_dAAAuAACWAABwARJRAREbAACQARIVARHdAAAuAABOAABwAABUARUHARNRAAAsARTVARSbARRdAACMAAEgAAD8AABwARcRARbVARabARZdAAAwAAEgAADEAABwAABUAACsAAAGAbrZAU2hATBFASQBARlDAAAAARnXAACKAR7NARqLAAACARyRARtHAABkARvbAACQARxdAABMAABOAR0dAABMAR2VAABWAR6HAR5bAAA-AAAwAACUAR9dAABMASHbASARAACQASGHASDLAACSASFVAABWAABwAABUASJVAABWASPLASOHASNRAACEAAAwAACGAABwASSDAAAAASUXAACKASsNAShRASYHAABkASabAACQASgVASdLAADuASfdAAAuAABOAAAcASrVASkLAADuASqHASnbAAA-ASpdAAAuAADSAADAAAAcATAVAS3RASwbAACQAS2LASzHAACUAS1dAAAuAAAkAAAGAS_LAS-HAS7bAAB8AS9dAAAuAADSAABUAAAGAAAcATDXAACKAULNATgRATHHAABkATJbAACQATTLATMVAADuATOdAACoATSBATRDAAAGAADyAADQATfBATaDATXVAAAeATZdAAA6AABOATeVATddAAAuAABOAADKAAAYATuVATjLAADuATtBATmDAAAeATsHATpbAAA-ATrdAAAuAADwAADsAAAYAUALAT5BATyDAAAGAT4HAT1bAAA-AT3dAACoAAAwAADsAT_HAT8bAAA-AT-dAACoAAAwAABuAUKHAUJDAUIBAUFbAAA-AUHdAAA6AAAwAAAYAADKAACUAU1DAUgBAUPVAAAeAUfLAUYRAUTbAACQAUVHAAC-AUXdAAA6AACGAUeHAUbbAADYAUddAAA6AAAwAABUAABwAU0VAUrRAUkbAACQAUqLAUnHAACUAUpdAAAuAADQAAAYAUtdAAAuAUzbAUyHAUxLAAB8AAAYAABUAADUAAC4AACuAZKFAV_DAVOVAU7BAABWAU9dAAEOAVNLAVANAADCAVCXAACsAVIHAVFRAACUAVHbAAE8AAE4AVMRAVLbAACyAABaAABUAABEAVQXAACsAVuNAVjLAVUBAAAGAVcHAVXRAADeAVZbAAA-AVbdAACoAAAwAVibAVfRAACyAVhdAACoAAD-AABaAVpRAVmHAADeAVobAACyAABaAVtHAVsbAAA-AAEQAACUAV-dAV3RAV2LAVzHAADMAV1bAACyAABaAABwAV9LAV8HAV7bAABOAAE4AABUAABwAACaAXVBAWaXAWXLAWENAADmAWOHAWHRAACEAWJVAABWAWLbAAEkAWNdAACAAAAwAWQVAABWAWWbAWTRAAA4AWVdAACAAAD-AABaAWZdAACAAABEAXCNAWvLAWmHAWfRAACEAWhbAAA-AWjVAABWAWldAACoAAAwAWubAWpRAACkAWrVAABWAWtdAACoAAD-AABaAW5HAW0RAWzdAABoAABEAW2VAABWAW4bAAA-AAEQAW7VAABWAXBRAXAbAW_dAACYAABEAABaAACUAXEVAABWAXULAXNRAXIHAACEAXMbAXLdAACYAACaAABaAXTHAXSbAXRdAABOAACaAAE4AABUAABwAYjNAX8XAXpHAXaRAABUAXiLAXdVAABwAXfbAAA-AXhdAACoAAAwAXkbAAA-AXoVAXndAABiAABEAAEQAXzLAXsVAABwAXybAXvRAAA4AXxdAACoAAD-AABaAX7bAX2RAAA4AX6VAX5dAABiAABEAACUAABaAYQHAYHLAYGVAYBRAACUAYDbAAA-AYFdAACoAADSAAAcAYNRAYMVAYLdAABYAABEAAAcAYPbAAA-AAEaAYaLAYTdAACoAYZRAYYVAYXbAACiAABaAAAcAAD4AYiRAYhbAYgVAYfdAAAwAABEAAAcAABaAADAAY3XAY2dAYnVAABiAYvRAYuLAYrHAACeAYtbAAA4AABaAAAGAY1HAY0LAYzbAABOAAEmAAAGAAAaAADGAZJVAZILAZBRAY8HAACUAZAbAY_dAAAwAADGAABaAZHHAZGbAZFdAABOAADGAAE4AABUAAAGAAAcAaeDAZ9BAZqVAZPXAAAcAZVNAZSLAAAGAZUdAAA6AABEAZhRAZYbAABAAZgHAZbrAAAgAZdLAACUAZfdAAA6AABEAABaAZpbAZoHAZlLAADYAZndAAA6AABEAABUAAE4AZsdAAA6AZ8LAZvNAAAGAZ7XAZ2HAZzRAADAAZ1bAADYAAAwAZ6RAZ5bAAA4AABaAAD-AACaAABEAadLAacdAaBNAACoAaPXAaEVAABiAaKRAaHHAACeAaJbAAA4AABaAaOHAaNbAABOAAEcAABuAabVAaWRAaTHAACUAaVbAAAwAABaAaaHAaZbAABOAAE4AABUAAC4AADIAAAYAbqNAbHXAa0LAarHAakRAABUAamVAABwAaobAAA-AaqdAACoAAAwAatdAACoAavVAABwAazRAaybAAA4AABaAAD-Aa-HAa3RAABUAa9dAa6VAABiAa8bAAA-AAEQAABEAbGbAbBRAAA4AbFVAbEdAABiAABEAACUAABaAbXLAbKdAACoAbWVAbRHAbORAACUAbQbAAA-AAD8AbVRAbUbAACiAABaAADsAACqAbhHAbgVAbdRAbcdAABYAABEAbfbAAA-AAD8AADKAbpRAboVAbnbAbmdAAAwAABEAABaAADKAADsAACuAevNAdYLAchHAbwbAAA-AcKRAbzVAACUAb_BAb6FAb3hAAACAb5dAACoAAAuAb8DAAAGAb-XAABUAACsAcBXAABUAcJDAcIFAcFhAAAAAcHdAACoAAAuAABWAAAcAcMdAACoAcgVAcXBAcSFAcRhAAACAAD6AcUDAAAGAcWXAABwAACsAcfFAccDAcbhAAAAAAD6AceXAABwAADSAACYAAAwAcjdAACoAc_VAcyBActFAcohAAACAcsRAcrbAACiAABaAAAsAcvDAAAGAcxXAABwAACsAc-RAc1bAACiAc9FAc6DAc5hAAAAAABaAc8XAABwAAD0AADQAAAsAdXhAdMFAdDBAAACAdFDAAAAAdLbAdKRAdJXAAA4AAAcAAAsAACMAdWBAdVRAdQDAAAGAdUXAdTbAAA4AACMAACsAAAsAABWAAAuAeuVAeVRAd-BAdpdAdeDAAA6AdgXAABiAdoFAdjhAABMAdlHAABYAdnbAAAwAABaAACsAdzHAdsDAAAaAdwFAdvhAABQAABEAdyXAABUAACsAd9bAd8hAd3FAABKAd5DAABAAd7XAAA4AACsAABEAABOAeIXAeBdAABiAeHFAeEHAABUAeGbAAA4AABOAAAYAeUFAeTDAeMhAAAAAeSdAePHAABYAeRbAAAwAABaAABEAABIAAAYAetHAeYbAAA-AesdAejBAeihAedFAABMAefDAAA6AehXAABiAACsAAD6AelXAABiAerDAeqFAephAAAAAAD6AAAYAABIAAA8AAAsAABCAhbXAgCVAfbDAe0BAAAcAfKFAe3hAAAAAfBRAe6bAAA4AfAHAe9LAACUAe_dAABiAABEAABaAfJHAfIbAfFLAADaAfHdAABiAABEAAD6AAAsAfaLAfTRAfOdAABiAfQHAACUAfSbAAA4AADQAfZHAfWbAADaAfYdAABiAACYAAAsAAAYAgBFAfyBAffhAABcAfpRAfibAAA4AfoHAflLAACUAfndAABiAABEAABaAfxHAfwbAftLAADaAfvdAABiAABEAAD6AAAsAf0dAABiAgALAf7HAf4RAACUAf6bAADaAADcAf_RAf-bAAA4AAAkAAAsAAAGAACuAgyDAgbRAgQFAgHhAAAAAgPLAgOdAgLHAACeAgNbAAA4AABaAAAuAABCAgaBAgTdAAA6AgZLAgWHAADAAgYbAAA4AACMAABCAABWAgphAgeFAAAAAgoBAgnLAgmHAgjbAADYAgldAAA6AAAwAAAsAABCAABWAgxHAgwLAgvbAgudAABOAAAuAAD6AABCAAAsAhaBAhZFAhGhAhFLAg-HAg5bAACSAg7dAABMAg9RAACCAAAwAhAdAABMAhERAhDbAAA4AACMAAAsAABCAhQRAhPLAhMHAhLdAACeAAAuAhObAAA4AABaAABCAhYHAhXLAhWbAhVdAABOAAAuAAD6AABCAAAsAACuAAC2AABeAxaPAnPZAkMNAhhXAABeAi7VAiMDAhlBAAC2AhnFAACuAh7hAhyRAhrHAAAsAhtLAABCAhvbAAD6AhxdAAAuAABOAh0LAABCAh4HAh3bAABaAAA4Ah6dAAAuAACeAh9LAABCAiFHAiEdAiBRAAAsAiDbAACMAAA4AABMAiLbAiKdAiJRAAAwAACCAABMAACSAikRAiXhAiQHAAAsAiSLAABCAiUbAAD6AiWdAAAuAABOAijFAiaBAABWAicLAABCAieHAAAsAiibAihdAAAwAAA6AADYAAAAAiwFAinBAABWAivdAiqLAABCAiuHAitbAACMAAA4AADAAAA6Ai6hAizLAABCAi1dAAAuAi5HAi4bAABaAAA4AACeAAAAAjjDAi-FAACuAjOBAjNdAjCLAAAGAjIHAjFRAAAsAjHbAAAkAAA4AjMRAjLbAADcAADaAACUAABiAjihAjZRAjSHAAAsAjUbAAD6AjYLAjXdAABEAABiAADaAjhbAjcHAABaAjgLAjfdAABEAABiAACUAAA4AABcAkLBAj2FAjnLAAAYAjvRAjqHAAAsAjubAjtdAACYAABiAADaAj1dAj0HAjzbAADQAAA4AACUAABiAkKhAkBRAj6HAAAsAj8bAAD6AkALAj_dAABEAABiAADaAkJbAkEHAABaAkILAkHdAABEAABiAACUAAA4AAAAAAAcAlkLAkPVAABCAkpRAkSHAAAsAkobAkVdAAA8AkfBAkeXAkZDAABIAkbFAAAYAkdhAAD6AAAAAABiAkhhAAD6AknFAkmDAklXAACsAABiAAA6AABMAAA-AlBBAk4XAktFAAAYAkvDAABIAk3hAkydAABEAk2HAk1bAABaAAAwAABYAAAAAlAdAk7FAAAYAk_HAk-bAABOAAA4AABUAABiAlXdAlOHAlFbAABOAlHhAABEAlNFAlMDAlLXAACsAAA4AABAAABKAlWDAlTFAlSXAACsAABUAlVhAABEAABQAAAaAljDAliXAlbFAACsAlhhAlgHAlfbAABaAAAwAABYAABMAABiAAA6AmcHAmbdAmAVAlphAAAuAl1FAlsBAABWAluRAAAsAl0DAlxXAACsAlzbAACMAAA4AAAGAl_BAl-DAl5bAACMAl7RAAAsAl9XAAAcAAA4AAAAAAACAmOBAmDRAAAsAmNbAmGFAADQAmKDAmJXAAD0AABwAmMhAABaAAAAAACiAmUFAmTDAmSXAACsAABwAAAGAmahAmXRAAAsAmZbAABaAACiAAACAACoAnObAm1RAm0dAmhVAAAwAmrBAmkFAACYAmoDAmnXAADSAABwAmqhAAD6AAAAAmxFAmwDAmvXAACsAABwAAAGAmzhAAD6AAACAACoAnNVAnCBAnBXAm6DAAAcAm8FAABWAnAhAm_dAAAuAACoAAAAAABUAnIFAnHDAnGXAACsAABUAAAGAnMhAnLdAAAuAACoAAACAACUAAA-AuFhApyFAofDAnUNAACuAn4XAnpLAngHAnZRAADsAnbVAADKAndbAABaAnfdAABEAAAwAniVAADKAnmRAnlbAAD8AAA-AnodAABEAABYAn3dAnsVAACqAnyHAnvRAADsAnxbAABaAACiAn2RAn1bAAD8AAA-AACUAACoAoMLAoDHAn8bAABaAoCRAn_VAACUAoBdAABEAABiAAA4AoLRAoGdAABEAoKVAoJbAAEQAAA-AABiAABUAoWHAoVdAoUVAoRRAAD-AoTbAABaAAA4AABwAACoAoeRAodVAocbAobdAAAwAACoAAA-AABwAABUApBBAoiLAAAYAokdAADIApANAozXAooVAAC4AouRAorHAABUAotbAAE4AABOAoyHAoxbAABaAAAwAACUAo_VAo6RAo3HAABuAo5bAAEcAABOAo-HAo9bAABaAAA4AACeAABiAACoApVVApUdApFLAABEApTNApIXAACaApOHApLRAAD-ApNbAABaAAA4ApSRApRbAAAwAADYAADAAAAGAAA6ApxXApsNAphRApabAAE4ApcHAABUApgLApfdAABEAAA6AADYAprbApkHAABaApqrAppLApodAABEAAA6AACUAAAgAABAApwLApvdAABEAAA6AAAGAAAcAs-DArpBAqcNAqJXAp4VAAAcAp6LAAAGAqCRAp9HAABUAp_bAAE4AqBdAADGAABOAqIHAqFbAABaAqHdAADGAAAwAACUAqLdAADGAqbVAqURAqPHAAAaAqRLAAAGAqTbAAEmAABOAqWLAAAGAqaHAqZbAABaAAA4AACeAABiArEXAqxHAqoLAqhRAADAAqjbAABaAqlVAAAcAqndAABEAAAwAqwdAqrRAAD4AqtVAAAcAqvbAABaAACiAACoAq7LAq2RAq1bAAEaAAA-Aq4VAAAcAq6dAABEAABYAq9VAAAcArDRArCbArBdAADSAACoAAA-AACUArYHArPLArIbAABaArORArLVAACUArNdAABEAABiAAA4ArXVArSbAABaArWRArVdAAD-AACoAAA4AABwAroRArhLArgbArdVAAEQArfdAABEAABiAAA-ArnVArmbArldAAAwAACoAAA-AABwAABUAslXAr-NAr9VAruLAABwAr2RArxHAABUArzbAAE4Ar1dAACaAABOAr8HAr5bAABaAr7dAACaAACYAACEAABWAsSLAsJHAsIVAsDRAACUAsFbAABaAsHdAABEAACYAABWAsPRAsOVAsNbAAEQAAA-AABWAsRdAABEAABoAscHAsVbAABaAsbRAsaVAsZdAAD-AACoAABWAACkAskRAsjbAsiVAshdAAAwAACoAABWAAA-AACEAspLAsodAABEAACAAs9NAs0HAszVAsubAABaAsyRAsxdAAD-AACAAAA4AABWAs8RAs7VAs6bAs5dAAAwAACAAAEkAABWAACEAADmAtwVAtvXAtSNAtDdAACaAtLRAtGLAABwAtIHAABUAtKbAAE4AABOAtNLAABwAtRHAtQbAABaAACyAADMAteLAtZRAtWHAACUAtYbAAEQAAA-AtdHAtcbAABaAACyAADeAtuBAtnHAtibAABaAtmRAtldAAD-AACoAACyAttRAtsbAtrdAAAwAACoAAA-AADeAAAGAACsAuEBAuDdAt0LAABEAuCNAuBXAt8HAt5RAABUAt7bAABaAACyAuARAt_bAAE4AAE8AACUAACsAADCAAEOAABWAv7FAv6XAuzNAuKDAACuAugBAuNVAAC4AuXRAuWdAuRbAADUAuTHAABUAuVLAAAYAAB8AAAuAufbAuaLAAAYAueHAuddAADQAAAuAACUAACQAuyVAujLAABwAurRAumHAABUAuqbAupdAAAwAAA6AADYAuxbAuwHAuvdAACGAAA6AAC-AACQAAAeAvfRAvSVAvBLAu4HAACUAu6DAADKAu8BAAAYAvAbAu_dAAAwAAA6AAA-AvJBAvEHAABuAvIbAvHdAAAwAACoAAA-AvRDAvMHAADsAvQbAvPdAAAwAACoAAA-AAAGAveLAvVBAAAYAvdDAvYHAADsAvcbAvbdAADwAAAuAAA-AAAeAADuAv5HAv4bAvvLAvkBAAAYAvqDAvnVAADKAvpdAABOAAAuAvuVAvtdAABOAAA6AAAeAv3VAv2dAvzBAADQAv1DAADyAAAGAACoAADuAACQAABkAACKAwtBAwsDAwrXAwUNAwBVAAAcAwLRAwELAAAGAwGHAABUAwKbAwJdAADSAAAuAAB8AwTbAwOLAAAGAwSHAwRdAAAkAAAuAACUAACQAwgRAwXVAAAcAwfLAwaHAADAAwebAwddAADSAAAuAAA-AADuAwqHAwpbAwkVAAAcAwoLAwndAABOAAAuAADuAACQAABkAACKAAAAAxZDAxYXAxFNAxEdAw7bAw6VAw1LAABwAw3HAACGAw5RAAAwAACEAABWAxDRAw-HAABUAxCLAxBVAABwAABWAACSAACQAABMAxXLAxQRAxPdAxOVAxLHAACUAxNbAAAwAAA-AABWAABMAxWHAxVbAxUdAABOAABMAACQAABkAAACAACKAAAAA-eNA4BXA0gLAyrDAxgBAAAGAyKFAxjZAACsAx3hAxuHAxnRAABUAxpVAABwAxrbAADEAxtdAAEgAAAwAx2RAxxVAABwAxzbAAD8Ax1dAAEgAACMAAAsAyBHAx6RAABUAyAbAx9VAABwAx_dAABOAAAuAACQAyJbAyIRAyFVAABwAyHdAACWAAAuAAAsAAA0AyMVAABwAyehAydZAyWRAyRHAABUAyTbAAD6AyVdAACgAADQAycHAyZbAAByAybdAACgAAAwAABuAABWAyqdAylbAyiRAACWAykHAABOAABuAypRAyoHAABUAAA0AABKAABMAzhHAyuVAABwAzAZAyxRAABUAy5FAy0BAADmAy4bAy3dAABOAAA6AABAAy_hAy8bAAByAy-dAACgAAAwAAAAAzYBAzRFAzKhAzFbAAEMAzHRAABUAzJdAADIAAAwAzMRAABUAzQbAzPdAABOAAAuAACQAzTRAABUAzXbAzWdAABOAAEOAACyAzgFAzbRAABUAzfbAzedAABOAAA6AABAAABWA0LFAzyZAzlBAADmAzphAzodAACgAAA6AzxbAzsVAABwAzwRAzvdAACWAAA6AADoAAA0Az0VAABwA0EhAz9BAz8RAz5bAAE6Az7dAADIAACMAAAsA0DbA0CRA0BdAACWAAA6AAAsAAE-A0KbA0JRA0IdAACWAAAuAAAsAAA0A0fhA0OVAABwA0WZA0RdAACgA0VRA0UbAAD6AAEsAAE2A0eBA0dRA0cbA0bdAACWAAEOAAEsAAAsAABWAAAAA3AhA1NDA04ZA0lFAACsA03BA0oVAAAcA0wRA0rHAABUA0tbAAD6A0vdAAD2AABOA02HA0zbAAByA01dAAD2AAAwAACUAAAYA1MVA07BAAAcA1LFA1ERA0_HAABUA1BbAAD8A1DdAACqAABOA1KHA1HbAADEA1JdAACqAAA8AAAsAAAYAABCA2XFA1yBA1hZA1SVAABWA1aRA1VHAABUA1XbAAD6A1ZdAADIAABOA1gHA1dbAAByA1fdAADIAAAwAACUA1xVA1qRA1lbAAEcA1nHAABUA1pdAADIAABOA1wHA1tbAADOA1vdAADIAAA8AAAsAABCA2GZA19HA12RAABUA14bAAByA18VA17dAAAuAAA6AABAA2FbA2ARAAD6A2EVA2DdAAAuAAA6AACUAADYA2WVA2PRA2KHAABUA2ObA2NdAAAwAAA6AADYA2VbA2UHA2TdAACGAAA6AAAsAAEwAABCA2rZA2iHA2bRAABUA2hdA2eVAAAuA2gbAAByAAEGAAC0A2qbA2lRAAD6A2pVA2odAAAuAAC0AACUAAEsA2_BA22HA2vRAABUA21VA20bA2zdAACGAAC0AACyAABCA2-RA29VA28bA27dAAAwAAC0AAEsAABCAAAsAAAYA4AdA3tbA3aDA3PVA3GBAAAcA3IHAACGA3OFA3LZAACsA3NRAAAwAAAsAAAYA3ZZA3SFAACsA3YBA3VHAAAkA3XRAADSAACUAAAYAABCA3sBA3rFA3kVA3fZAABWA3hHAACGA3jRAAAwAAAsA3qZA3nHAADkA3pRAACYAACUAABCAAAAAAC6A3_HA3wRAABUA3-VA39ZA34DA31BAAAcA33FAACsAAAYA38FA37BAABWAAC6AAAAAACQAADiAAA0AAAoA81hA66ZA5DFA4sDA4ZRA4IHAADeA4SVA4LLAADCA4NBAABWA4PbAAD6A4RdAAAuAABOA4YdA4VLAAEgA4XbAAD6AADaAABiA4jVA4cLAADCA4edAAAuA4iHA4hbAADEAAA4AACeA4rdA4mLAAEgA4qHA4pbAADEAAA4AACUAABiA44BA4zRA4wVAABWA4ydAADIAABiA41VAABWA43dAADIAABiA4-RA49VA48dAAAuAAA6AAAcA5CVA5BdAAAuAAA6AAAcA6PDA5qVA5XRA5MHA5JBAAAaA5LLAACUAAAYA5ObAAD6A5UBA5RLAAAGA5TdAAAuAABOA5WdAAAuAADQA5hBA5gbA5bHAAAmA5dLAAAGA5fdAAAuAACeAAA4A5nHA5mLA5lbAAB8AAA4AAAYA5pdAAAuAAB2A5-RA51BA50dA5vHAAEEA5xLAAAGA5zbAAD6AADaAABiA53bAAD6A59HA58LA57dAAECAABiAAAYAAEoA6KHA6JbA6EBA6DdAAAkAABiA6ILA6HdAABOAABiAAAYAAA4A6OBA6NLAAAGAACUAABuA6jVA6aRA6TdAAAuA6ZLA6WHAACUA6YbAAD6AAEsAAC0A6iHA6ddAAAuA6hLA6gbAAB8AAA4AAC0AADsA6vRA6uBA6tLA6qHA6pdAAECAABiA6sbAAD6AAEsAADKAAAcA65HA64BA63LA62bA61dAABOAABiAAA4AADKAAAcAADsA8KFA71LA7QDA7HHA7AbAADEA7GRA7DVAACUA7FdAAEgAABiAAA4A7PRA7KdAAEgA7OVA7NbAAEeAAA2AABiAAAsA7kBA7bHA7UbAAEMA7aRA7XVAACUA7ZdAADIAABiAAA4A7jRA7ibA7fVAAEcA7hdAADIAABiAAA2AAAsA70VA7tRA7oHAACUA7sbA7rdAAAwAAA6AAA2A7zHA7ybA7xdAABOAAA6AAA4AAAsAAAcA8JdA74BAADIA8IDA8BHA8AVA79RAAEiA7_bAADEAAA4AABCA8HRA8GVA8FbAAAwAAA2AABCAAAsAABIAAAqA80DA8hBA8OLAAAGA8YHA8XVA8SRAAAaA8WbA8VdAAAkAAAqAAA4AABCA8gRA8fVA8ebA8ddAAAwAAAqAAA2AABCAAAsA8zVA8yLA8rRA8mHAACUA8qbA8pdAAAwAACAAAA2A8xHA8wbA8vdAABOAACAAAA4AAAsAAAYAABWAACsA-dZA92FA9jLA9QHA9FVA88RAACUA8-DAADCA9ABAABWA9EbA9DdAABOAAA6AAA4A9LRA9IBAACEA9KDAADeAAAcA9PbA9OdAABOAABiAAA4A9iRA9hbA9aVA9VBAABWA9XDAADCA9ZdAAAwAAA6A9gdA9dBAACYA9fDAADqAAAcAABiAAA0AAAyA91VA90dA9nBAABWA9zDA9uHA9rRAADeA9tbAAC8AAA4A9ybA9xRAAAwAAAyAAA0AAC6AAAoAADgA-cDA-LBA96LAAAGA-KVA-DHA-CdA9_RAAAaA-BbAAAkAAA4AAAoA-JbA-IdA-HRAAAwAAAyAAAoAAA0AADgA-bVA-adA-VHA-ULA-RRAACUA-TbAABOAAA4AAAYA-ZbA-YRAAAwAAAyAAA0AABMAABcAAAAAACKBC2hBBDZA_uFA_JdA-kBAADIA-6DA-nXAACsA-xRA-qVAAAuA-wLA-tHAAECA-vbAAD6AAA-AABwA-5HA-0VAAAuA-4LA-3bAABOAAA4AABwAABUA-8VAAAuA_ILA_DRA_AHAAECA_CbAAD6AAA-A_HHA_GbAABOAABAAAAaAAAGA_tLA_cVA_NBAABWA_bDA_QXAACsA_WHA_TRAACUA_VbAAB8AAA4A_aRA_ZbAAD6AAA-AABUAAA6A_sXA_fDAACsA_rBA_mHA_jRAACEA_lbAAEMAAAwA_qRA_pbAAD6AAA-AABYAAA6AABiAACoBBCDBArBBACXA_zdAAD2BABLA_2VAAAcA_8HA_5RAADAA_7bAAEyAAAwBAARA__bAAD6AAA-AABYAACoBAYRBAPVBAGbAAD6BAOHBAJLAACUBANrBAMdAAAuAACoAAAKAAA-BAXLBASbAAD6BAWHBAVdAAECAABiAAA-AABwBAqHBAjVBAirBAhbBAeLAAB8BAgdAAAuAACoAAA4AAAKBApLBAobBAndAABOAABiAAA4AABwAABUBAvVBAudAAAuAABsBBBXBBALBA5RBA0bAAD6BA4HBA3dAAECAABsAAA-BA_HBA-bBA9dAABOAABsAAE0AABuAAAYAAC4AACuBC1XBCMDBBvVBBcRBBRFBBKbAAD8BBQHBBNLAACUBBPdAACqAACoAAA-BBTBAAAcBBbLBBWHAACUBBabBBZdAAAwAABsAAA-AAAYBBuHBBlFBBgdAACqBBkLBBjbAAEUAAESAACoBBnBAAAcBBtLBBsbBBrdAABOAABsAAESAAAYAAAsBCDRBCCdBB5FBB4LBB1HAAEYBB3bAAD8AAA-AABCBCBBBCALBB9HAADABB_bAADSAAA-AABCAABWAAEWBCLHBCKLBCJbBCIdAABOAAEWAAESAABCAAAsBC0FBChBBCQdAADIBCgVBCZRBCYLBCVHAACUBCXbAAEcAAA-AACoBCfHBCeLBCdbAAEMAAESAACoAAAsAAEWBCzVBCyLBCrRBCmHAACUBCqbBCpdAAAwAAA6AAA-BCxHBCwbBCvdAABOAAA6AAESAAAsAAAGAAC2AACuAABeAAAE"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0460


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0460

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0460


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0460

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0460


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0460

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0460


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0460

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0460


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0460

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0460
