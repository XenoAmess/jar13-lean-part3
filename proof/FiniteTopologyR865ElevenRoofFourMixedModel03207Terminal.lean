module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel03207MaskWindow012

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1408, 1408, 2016, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 80, 528, 544, 1040, 1056], [130], [132], [136], [257], [258], [513], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3084, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨3274, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3456, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨263552, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3398, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263494, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3856, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨263952, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨3674, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263770, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49200, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨52842, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3241, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50848, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨297, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨263180, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨313120, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98400, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨263337, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263737, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨345705, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1680, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨82000, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨345610, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148992, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨198666, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2832, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨219968, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨133132, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨219753, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨152064, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨150016, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨393228, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90944, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨459072, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295941, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296096, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨1572876, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98633, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1573190, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1671493, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393509, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨451077, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨98307, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨491814, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1671462, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294921, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532492, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196614, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨328896, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨58144, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98602, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426272, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨458762, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98501, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1084576, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨557216, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨133446, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149776, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1981440, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4752, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨8860, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53920, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨166211, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58028, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53765, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨86534, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨198947, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨86720, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1081353, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557061, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨590016, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨589830, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨1114122, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90634, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83462, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98470, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨165, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨82070, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨49301, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨57865, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50693, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1081516, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90828, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114316, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83648, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨137785, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2617, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨137818, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2650, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149561, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8976, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114432, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149594, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081632, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147509, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨147542, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨542208, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1589, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨4661, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨133685, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [130]⟩⟩,
  .edge ⟨4694, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨1622, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨133718, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [132]⟩⟩,
  .edge ⟨540816, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨163942, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨49433, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨165424, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨168496, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨166448, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨133776, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨591440, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨328000, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786816, ⟨[(3,8), (4,8), (3,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295200, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3365, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54153, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨51081, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨557449, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨166176, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86691, ⟨[(1,7), (2,7), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨83619, ⟨[(1,7), (2,7), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨8761, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589987, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8794, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53955, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨50883, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨58245, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081733, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86922, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨83850, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨91014, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165994, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114502, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198761, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196709, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨590218, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨102997, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨232021, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (2,8), (0,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨557251, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393542, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592906, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81971, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨2716, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543244, ⟨[(3,7), (4,7), (0,9), (4,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49235, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1081450, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57962, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107066, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409872, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51818, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100922, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84490, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51884, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101546, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558640, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557158, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨560234, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295084, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198976, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295018, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327690, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50790, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨99894, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [132]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297520, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨281088, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨786444, ⟨[(3,7), (4,7), (3,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12672, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82202, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨198426, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨197002, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨1820, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147740, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨196800, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨328710, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨296038, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨101670, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201296, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨199248, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨560416, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393418, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50988, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨557356, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨54060, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨52000, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4892, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨409690, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102966, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [132]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53862, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨328070, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330390, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨164000, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨164140, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨278800, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12490, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278618, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12300, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278684, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330320, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨84870, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84800, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51721, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409657, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52101, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨548954, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1589338, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295301, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327971, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297621, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨163845, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1053456, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198195, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540725, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨6156, ⟨[(3,7), (4,7), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278585, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540758, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨196771, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨133289, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786758, ⟨[(2,7), (3,7), (2,8), (4,8), (3,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393385, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590156, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨86860, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨164233, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨164035, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨83788, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨560451, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨560137, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨593001, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295235, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327785, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297555, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨589925, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨83557, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨328805, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨330291, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨591411, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨558675, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨327884, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90729, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114217, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84585, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101577, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107097, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100953, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨84684, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147600, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨133322, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114403, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081667, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84771, ⟨[(1,7), (2,7), (1,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90915, ⟨[(1,7), (2,7), (1,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52035, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨58179, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99925, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨101701, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86629, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨165657, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨263370, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296131, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨196940, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328867, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨12457, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BcaHAifFAL4RAAFPAAAWAFHNAAIDAAASACAhAALjAAIOABZTAAwJAATBAAQLAAAkAASfAABUAAGGAAVdAAA0AAXVAAFeAAZnAAHAAAbZAAF6AAlLAAelAADoAAgpAADAAAiXAAA8AAkbAAC-AAB-AAvfAAoXAAA8AAqbAAC-AAslAADoAAupAADAAAB-AAB4ABYdABFLAA0BAAAkAA2fAAAqAA4nAAHAAA6XAAGYAA8VAAHIAA-ZAAHCABAbAABKABClAADoABEpAADAAAB-ABXfABIBAABUABKnAAHAABMXAAGYABOVAAHIABQZAAHCABSbAABKABUlAADoABWpAADAAAB-AAGGAAHyABtfABcBAABUABmdABfJAAA0ABhnAAHAABlVABkXAAAAAADkAAAyABonAAHAABsVABrXAAAAAABGAAA4AB_LABwnAAHAAB6dABzJAAA0AB5VAB2BAAAkAB4XAAAAAADkAAAyAB-VAB9XAAAAAABGAAA4AAGGADCLAC7fACEBAAAkACGjAAGIACqTACZJACKVAAFeACMdAAAcACOZAAF6ACQnAAF0ACSXAAA8ACUbAAC-ACWlAADsACYpAADEAAB-ACpdACcnAAF0ACeVAAFyACgXAAF4ACiZAAF2ACkbAABsACmlAADsACopAADEAAB-AAHyAC0dACtJAAAcACvnAAF0ACzVACyXAAAAAADkAAAyAC2nAAF0AC6VAC5XAAAAAABGAAA4AC_JAC-BAAAkAABeADBBAAAkAABeAEIJADnTADGVAAFeADgfADZBADKdAADcADMZAAF6ADOnAACUADQjAAGqADSXAAA8ADUbAAC-ADWlAABkADYpAACSAAB-ADfjADcXAAA8ADelAABIAAIQAAG4ADmjADjXAAA8ADllAABIAABQAAGGAD7jADqdAAFgAD0fADtBAAGqADzVADwXAAAAADylAAAmAAFSAAD6AD6VAD3XAAAAAD5lAAAmAAFSAAAiAEHfAEGBAD_dAADcAEFVAEClAAAmAEEXAAAAAABGAAA4AAG4AAGGAE4fAEnBAEMnAACUAEmdAEdTAEQjAAGqAESVAACqAEUXAAGaAEWZAACKAEYbAACoAEalAABkAEcpAACSAAB-AElVAEglAAAmAEiXAAAAAEkjAAGqAADkAAAyAADYAE3nAE2jAErlAABIAEzTAEydAEvXAABAAExVAAA4AAIQAAEkAE1XAABAAAHcAAG4AAD-AFGjAFFnAE8lAABIAFCTAFBdAFAVAAA4AABQAAAcAFEXAABAAAFQAAB4AAGGAJDfAGSLAFLjAAGIAF7TAFkJAFPBAAAkAFRVAAFeAFjhAFUDAABuAFWdAAAcAFYZAAF6AFanAAF0AFcXAAA8AFebAAC-AFglAADsAFipAADEAAB-AAFiAF6dAFnBAAAkAFpnAAF0AF5hAFsDAABuAFuVAAFyAFwXAAF4AFyZAAF2AF0bAABsAF2lAADsAF4pAADEAAB-AACWAAHyAGRhAF-nAAF0AGKdAGBBAAAkAGDJAAAcAGJVAGGDAABuAGIXAAAAAADkAAAyAGQVAGNlAAAmAGPXAAAAAABGAAA4AAFiAIQhAHTDAGWlAAFKAHATAGrdAGaXAAE4AGcBAABeAGeJAAFYAGgnAACYAGiZAACMAGkVAACeAGmbAACcAGojAABoAGqpAACaAAB-AG9JAGuXAAA8AGwBAABeAGyZAAF6AG0nAACYAG2VAAFeAG4bAAC-AG6jAABoAG8pAACaAAB-AG_nAACYAADYAHCjAABoAHMdAHFJAAFYAHHnAACYAHLXAHKZAAGyAACAAADkAHSXAHPnAACYAHRVAAAAAAA4AABGAIPBAH-TAHpdAHYJAADcAHaXAAGaAHclAABkAHenAACUAHgZAACKAHiVAACqAHkbAACoAHmjAAGqAHopAACSAAB-AH7JAHsVAAFeAHuZAAF6AHwnAACUAHyjAAGqAH0XAAA8AH2bAAC-AH4lAABkAH6pAACSAAB-AH9nAACUAADYAIAjAAGqAIKdAIDlAABkAIFJAADcAIJXAIIVAAAAAAAyAADkAIOVAINXAAAAAABGAAA4AAACAIwJAIdBAIaTAIVdAADcAIXVAAFeAIZnAACUAACWAIcjAAGqAAFiAIlTAIgVAAFeAIkjAIjlAABIAABqAAFiAIvjAIodAAFgAIuVAIrXAAAAAItlAAAmAAFSAACyAAFiAI0BAIznAACUAACWAJCjAJBnAI4lAABIAI-TAI9dAI8VAAA4AABqAAA0AJAXAABAAAGUAACWAAFiAKjJAJ4TAJHVAAFeAJrLAJKBAAAkAJYjAJNdAAFgAJVDAJQhAABoAJSXAAA8AJUlAABIAABqAJXlAABIAAIMAJqDAJphAJcdAAFYAJeZAAF6AJgnAACYAJiXAAA8AJkbAAC-AJmlAAFKAJopAACaAAB-AAFiAAHGAJ3hAJwDAJvjAABoAAGGAJ2jAJzXAAA8AJ1lAABIAABQAAGGAAAqAKSjAJ7dAAFgAKJhAJ-DAABoAKEVAKBXAAAAAKDlAAAmAAFSAKILAKHBAAAkAAEEAAAiAKRVAKQLAKNXAAAAAKPlAAAmAAFSAAAqAACyAKihAKdDAKWdAAFYAKcVAKZlAAAmAKbXAAAAAABGAAA4AKhLAKgBAAAkAAHGAAGGAAFiALlhALCDAKnjAABoAK7TAK6dAKrVAACeAK5LAKuXAAE4AKwbAACcAKylAAFKAK0pAACaAK2ZAACMAK4nAACYAAB-AAGGAAHyALBLALAVAK_XAAAAAADkAAAyAAGGALWLALFBAAAkALVnALUjALJlAABIALRTALQdALNXAABAALPVAAA4AAIMAAEqALTXAABAAAHUAAHGAAEeALkjALjnALalAABIALgTALfdALeVAAA4AABQAAAcALiXAABAAAFQAAB4AAGGAL3LAL2jAL1nALqlAABIALyTALxdALuXAABAALwVAAA4AABqAAA0AL0XAABAAAGUAACWAAFiAAAqAUAlAO_hAL8DAAFKANSBAMjLAMAPAACiAMSJAMLTAMENAAHSAMGfAABkAMIXAAC2AMKVAAAmAAAGAMNjAABIAMPdAAG0AMRVAAAmAAA4AMgTAMddAMWNAAHSAMYfAABkAMaXAAFSAMcVAAAmAAAGAMfjAABIAAHyAMiVAAAmAAAyAMlfAABkANLPAM6JAMxTAMqXAAEmAMsNAAHiAMunAAFUAMwVAAAmAAFuAMzdAAGSAM1jAABIAM5XAM4VAAAAAAA4AABGANEXAM_TAM-dAAFSAAAcANBVAAAAANDjAABAAADeANKTANHNAAHiANJjAABIAAD2AAA8ANPXANOjAABAAAGGANRjAABIAAD2AN8PANVNAAHiANZfANYLAAFEAAACANtXANkJANdTAAEmANfdAAGSANhVAAAAANjjAABAAAA4ANsdANnTAAFSANpVAAAAANrnAAFUAAHgAAEqAN3JANwdAAGSAN2TANzVAAAmAN1nAAFUAAHKAAH-AN7TAN6jAABIAACGAAA8AOgXAN_jAABAAOTTAOCnAAFUAOMfAOJJAOGLAAFQAOINAAGUAAACAOLdAAFSAADYAOSNAOPJAAGUAORdAAFSAADYAAEeAOVVAAAAAOfdAOeJAOZNAAA0AOdfAOcLAAAcAAACAAHGAAAyAAA4AOufAOlJAOkVAAAmAAAGAOtTAOonAAFUAOsdAOrVAAAmAAAGAADYAAA8AOwjAABIAO-LAO9NAO2JAO1VAAAmAAAGAO8TAO7dAO6VAAAmAAAGAAB8AAA8AACGAAD2ARZfAPCBAABkAQIPAPFLAAFEAPpJAPYNAPJDAAAIAPPTAPMXAAEmAPOjAABIAACOAPRdAAGSAPXXAPUVAAAAAPWjAABAAAA4AAH6APiXAPbTAAEmAPddAAGSAPfVAAAAAPhjAABAAAA4APkdAAGSAPoTAPnjAABIAAFGAAGYAP_XAP2DAPtNAAAIAPxTAPwdAAFSAAA0APzVAAAAAP1nAAFUAADmAP6TAP5dAAFSAAEkAP8VAAAAAP-jAABAAAGuAQHTAQCjAABIAQGDAQFNAAAIAAFGAACOAAA8ARWNAQvDAQYJAQRTAQOXAAC6AQQVAAAaAAAGAQTdAAGOAQVjAABIAQXVAAAmAAA4AQkXAQbLAAFIAQhTAQedAAFSAQgjAABAAAHyAQjZAAGyAACAAQuTAQnLAAFIAQpnAAFUAQtdAQsVAAAmAAAGAADYAAA8ARDXAQyjAABAARCLAQ7TAQ2nAAFUAQ4JAAFQAQ6dAAFSAADYAQ9VAAAAARBJARAdAAAcAAA4AAAyAAG4ARLJARILARHVAAAmAAAGARKjAABIAACOARVTAROjAABIARULARTdARSVAAAmAAAGAAB8AACOAAA8ARYjAABIAAFiATBLASUJARzPAReBAACiARiNARhDAAAIAABeARsXARlTAAEmARndAAGSARpVAAAAARrjAABAAAA4ARudAAGSARyTARxjAABIAAFGAAGYASRNASCDAR3dAAGOAR9TAR6VAAAaAR8XAAC6AAAGAR_VAAAmASBjAABIAAA4ASQBASJTASGXAAC2ASIVAAAmAAAGASLdAAG0ASNVAAAmASPjAABIAAA4AABeASTjAABIAAFiASwPASlXASYBAACiAScNASbDAAAIAABeASkdASfTAAFSAShVAAAAASjnAAFUAADmAAA0ASrNASoBAACiASqDAAAIAABeASvTASujAABIAAFGAAA8AS8TASzjAABIAS7NAS6dAS3XAAFSAS5VAAAmAAAGAAHyAAFiATAXAS_ZAAGyAACAAAA8AT_NATqXATXDATOJATHTAAC6ATJdAAGOATLPAAAIATNVAAAAAAAiATQPAAAIATUTATTdAAFSAAAcATWVAAAAAAAyATZjAABAATpPATgTATdJAAEmATfdAAFSAAAcATmJATjdAAGSATlVAAAAAAA4AToVAAAAAADeAAGGAT6JAT3PATuDAAAIATwdAAGSAT2TATzVAAAmAT1nAAFUAAFuAAF4AT5jAABIAAD2AT-TAT9jAABIAAD2AAA8AAAqAZqXAWxPAUwTAUFJAAEmAUvdAUYhAUJDAAE4AULNAAHwAURfAUOBAAGaAUQLAAE6AAACAUTjAABAAUXLAUWBAACiAAHQAABwAUkfAUbLAAE6AUdBAAGaAUfjAABAAUjNAUiDAAAIAAGmAABMAUmjAABAAUuLAUtNAUqBAACiAUsDAAAIAABeAABMAABwAAGKAVqLAVPNAU0DAAAIAU2BAACiAVIJAU_fAU6jAABAAU8dAAAcAU-VAAAAAAA4AVHhAVCjAABAAVEdAAA0AVGVAAAAAAA4AABeAVKjAABAAVOdAVNVAAAAAAAUAAEyAVphAVSBAACiAVcDAVVjAAA6AVXVAAAAAVbdAVaJAACkAAAUAAA4AVofAVlJAVgjAABAAVidAAAcAVkVAAAAAAA4AVnVAAAAAAAUAAHQAADoAWwfAWdhAV8DAVvjAAA6AVxnAACYAV5dAV0NAAAIAV2JAACkAV4VAAAAAAAUAV7VAAAAAAA4AWKBAV_jAABAAWBnAACUAWHdAWEJAACmAWGVAAAAAAAUAWJVAAAAAAA4AWUJAWTNAWOjAABAAWQdAAA0AWSVAAAAAAA4AAACAWcNAWXjAABAAWbdAWaVAAAAAAAUAAEyAAACAWvNAWgDAAAIAWuBAWrJAWknAACUAWmjAABAAWodAACmAWqVAAAAAAA4AWtVAAAAAAAUAAGmAADoAADsAYdhAX2TAXFDAW2dAAE4AXEJAW5NAAC6AW_LAW8jAAA6AW-nAACYAADqAXDfAXCnAACYAADqAADsAAGKAXdfAXSBAXJdAAGaAXRJAXMLAAC2AXONAAHuAXQnAACUAADqAAGKAXYdAXVjAABAAXXnAAEoAADqAXcJAXbVAAAAAAAKAAGKAX1LAXoBAXhJAAC2AXndAXkNAAHoAXmnAAEoAADqAAGKAX0NAXvdAXsjAABAAXunAAEoAADqAXzJAXyVAAAAAAAKAAGKAAHQAADsAYEfAYBJAYAnAX7DAACYAX9BAACUAX_VAAAAAAAKAADqAYDVAAAAAAAKAYcLAYZJAYMDAYJjAAA6AYLnAACYAADqAYUBAYPjAABAAYTnAYSVAAAAAAAKAADqAYYNAYXVAAAAAAAKAAHQAYbVAAAAAAAKAADsAZpNAZMJAY7LAYoTAYjDAAC6AYlBAAC2AYnVAAAAAAAKAY6nAYxDAYsdAAG2AYufAAFAAYwVAAAAAAAKAY3BAY0dAAGwAY2VAAAAAAAKAY5VAAAAAAAKAADqAZLfAZGDAY_TAAC6AZFnAZCdAAG2AZEVAAAAAAAKAADqAZKBAZJnAACUAADqAAGmAADsAZefAZddAZaTAZRBAAGaAZXDAZULAAE0AZWnAAEoAADqAZZnAAEoAADqAZcVAAAAAAAKAAGKAZoLAZndAZkTAZjnAAEoAADqAZmVAAAAAAAKAAGKAADsAADoAhCTAe1PAdUfAa9LAaYdAZxBAACiAaFNAZ0DAAAIAZ2JAAAcAZ4hAAAqAZ6nAAB4AZ8ZAACEAZ-VAAAiAaAbAACIAaCjAAGGAaEpAACsAAB-AaXhAaIJAAAcAaKDAACgAaMnAAB4AaOZAACEAaQVAAAiAaSbAACIAaUjAAGGAaWpAACsAAB-AADoAa8JAabBAACiAarNAaeDAAAIAagnAAB4AaijAAGGAakZAACAAampAACsAaoVAAAyAaqbAACCAAB-Aa7hAauDAACgAawnAAB4AayZAACAAa0VAAAyAa2bAACCAa4jAAGGAa6pAACsAAB-AADoAAGKAcphAb2dAbTNAbCDAAAIAbEBAAB0AbGJAAA0AbInAACWAbKZAACQAbMVAACyAbObAACuAbQjAAFiAbSpAACwAAB-AblBAbWDAABeAbYJAACmAbanAACUAbcZAACKAbeVAACqAbgbAACoAbijAAGqAbkpAACSAAB-Ab1DAboJAACkAbqnAACYAbsZAACMAbuVAACeAbwbAACcAbyjAABoAb0pAACaAAB-AAACAcoJAcJNAb6DAAAIAb8BAAB0Ab-nAACWAcAZAACAAcCVAAAyAcEbAACCAcGjAAFiAcIpAACwAAB-AcZBAcMnAACUAcODAABeAcQZAACAAcSVAAAyAcUbAACCAcWjAAGqAcYpAACSAAB-AcnDAccbAACCAcenAACYAcgVAAAyAciZAACAAckjAABoAcmpAACaAAB-AAACAAGKAdTNAc-JActDAAAIAc9BAcwdAACmAcybAACCAc0nAACUAc2VAAAyAc4ZAACAAc6jAAGqAc8pAACSAAB-AAGmAdQBAdPdAdCDAAAIAdEnAACUAdGZAACKAdIVAACqAdKbAACoAdMjAAGqAdOpAACSAAB-AAGKAdSDAAAIAAGmAADoAe0LAeLNAdwJAdrhAdaDAAAIAdcBAACiAdedAAA0AdgnAACWAdiZAACAAdkVAAAyAdmbAACCAdojAAFiAdqpAACwAAB-AdtDAAAIAdvBAACiAABeAeEhAeDdAd0BAACiAd2DAAAIAd4nAACWAd6ZAACQAd8VAACyAd-bAACuAeAjAAFiAeCpAACwAAB-AAGKAeKdAeHBAACiAeJDAAAIAABeAAGKAezhAewDAefdAeQJAACkAeSBAACiAeUnAACYAeWZAACMAeYVAACeAeabAACcAecjAABoAeepAACaAAB-AevJAeiBAACiAekbAACCAemnAACYAeoVAAAyAeqZAACAAesjAABoAeupAACaAAB-AAGKAeyBAACiAAHQAADoAADsAgHfAfkhAfHdAe-DAe7BAABeAe9VAACeAAAGAfCBAfBVAACqAAAGAfGVAfFnAADKAADqAAAGAfjJAfSBAfPLAfMDAABeAfOVAADMAAAGAfRnAACUAADqAfaDAfZVAfWLAAFOAfYnAACYAADqAAAGAfiVAfhnAfeLAAE-AfgNAADmAAACAADqAAAGAAGKAgGNAf3dAfqBAfpVAACqAAAGAfwDAfvVAfunAADKAADqAAAGAf2LAf1VAf0nAADKAADqAAAGAAGmAgFJAgEVAf7DAADUAf_BAf-nAACUAADqAgDLAgCnAAE-AADqAAGmAAAGAAGKAADoAhBLAgoNAgZJAgODAgNVAADUAAAGAgSBAgRVAADMAAAGAgYVAgXnAgWhAADmAABeAADqAAAGAgndAgmVAgjhAgeBAAHYAggDAACeAginAADKAADqAglnAADKAADqAAAGAAGKAhAhAgzDAgudAgtVAACeAAAGAgyJAgxnAACYAADqAAGKAg_BAg4JAg3VAADMAAAGAg-dAg9VAg8nAADKAADqAAAGAAGKAAHQAADoAADsAieJAiddAhqPAhXNAhIDAAAIAhQLAhLBAACiAhNfAAAcAhPhAAA0AABeAhWfAhTBAACmAhVhAAA0AAGmAADsAhhfAhghAhbBAACmAhdDAACkAhfLAAAcAAACAADoAhpLAhohAhlDAACkAhnBAACiAAHQAADoAADsAiCfAh3hAh2nAhvDAACYAhxBAACUAhzLAAAcAh1NAAA0AAACAADqAiBNAiAnAh7DAAG2Ah9BAACUAh_LAAAcAAGmAADqAADoAicLAiRNAiQnAiHDAAG2AiJBAAGwAiPVAiMbAABmAiOhAAA0AABeAAAGAADqAibhAiWDAiVnAACYAADqAiaBAiZnAAGwAADqAAHQAADoAADsAAFSAAA8A-bDAt4BAmNhAisNAilLAAACAinfAABeAipRAAASAirlAAFKAADsAkiLAivRAAAkAjvPAjSJAjHTAi0dAAEkAi2fAABeAi4VAAAyAi6jAAG4Ai8XAAC2Ai-ZAACAAjAbAAD8AjClAAFKAjEnAAD-AjGpAACaAAB-AjJjAAG4AjLdAAEkAjRVAjOlAAAsAjQXAAAgAABGAAA4AjUlAAFKAjoTAjndAjYfAABeAjajAAG4AjcVAAD6AjeZAAD4AjgXAAE4AjibAACcAjknAAD-AjmpAACaAAB-AAGKAjuXAjrjAAA6AjtVAAAgAAAUAAA8AkJJAj-TAjzXAAC2Aj1lAAFKAj9VAj4fAABeAj6dAAEkAj8nAAHeAADqAAAGAkAlAAFKAkCdAAEkAkIVAkHXAkGnAAEiAADqAAFSAAAKAkZTAkWdAkNlAAFKAkPXAAE4AkVVAkSbAACcAkUnAADKAADqAAAGAkYlAAFKAAGKAkblAAFKAkhVAkgXAkfnAAEiAADqAAA8AAAKAkkfAABeAmKRAldPAlEJAk7TAkqdAAFYAksVAAAyAkujAAFcAkwZAACAAkylAAFKAk0XAAA8Ak2bAAC-Ak4nAAEYAk6pAACaAAB-Ak9dAAFYAk_jAAFcAlDVAlCXAAAGAABGAAA4AlGjAAFcAlYTAlXdAlKVAAEMAlMlAAFKAlOZAAEKAlQXAAE4AlSbAACcAlUnAAEYAlWpAACaAAB-AAAcAlcVAlbXAAAGAADiAADeAl1JAlqTAlhdAAFYAlnVAlkXAAAQAlmjAAFaAAGGAlplAAFKAABQAlsdAAFYAl0jAlvlAAByAlzVAlyXAAA6AAFSAAAiAAGGAmBTAmAdAl_jAl6XAAA6Al8VAAA4Al-lAAByAABQAAGGAAAcAmJjAmIVAmFlAAByAmHXAAA6AAFQAAAyAAGGAmMlAAFKAADsApvNAoCfAmRLAAACAmTRAAASAnLPAmyJAmXdAAEqAmpTAmaVAAAyAmcXAAC6AmeZAACAAmgjAAHGAmibAAEAAmklAABkAmmnAAEeAmopAACSAAB-AmrjAAHGAmxVAmulAABkAmwXAAAEAABGAAA4Am0lAABkAnGTAnFdAm4jAAHGAm6VAAEEAm8ZAAECAm-XAAGaAnAbAACoAnCnAAEeAnEpAACSAAB-AAGKAnKXAnJVAAAEAAAUAAA8AnhJAnOdAAEqAnYTAnRXAAC6AnXVAnUlAAAaAnWnAAHgAADqAAAGAnalAABkAngVAnfXAnenAAHMAADqAAFSAAAKAn1TAnydAnlXAAGaAnxVAnobAACoAnwZAnrjAAA4AntlAABkAnvnAADKAADqAAFWAAAGAn0lAABkAAGKAoBVAoAXAn_ZAn6lAABkAn-dAn9nAAHMAADqAAGKAACAAAA8AAAyAoELAAACAoGRAAASAo6JAohPAoUTAoLXAAC6AoTlAoOVAAAaAoQdAAGOAoSjAAFwAAD2AADsAoadAoXjAAHyAoZlAAGOAABwAogXAodVAAAEAofjAAH0AAA4AAF4Ao5lAokdAAGOAoqTAonXAAC6AopVAAAaAAAGAo4VAo3jAo2ZAo1XAo0bAoznAoypAAB-AADEAAB4AABsAAF4AACEAAGGAAAiAADsApSTApHPApGlAo_jAAFwApFXApCVAAAEApEdAAFSAAAcAAD2AADsApRdApQjApLVAAA4ApPlApOXAABGAAAGAAAKAAGGAAAcApcPApbXApalApXVAAAEApZjAAFwAADeAADsAAA8ApudAptVApsjAprZApqlAppXApobApnnApmpAAB-AADEAAB4AAC-AAA8AADsAACAAAGGAAAyAAAcAr7RAq4PAqxfAp0LAAAkAqSJAqJTAp4dAADcAp6VAAAyAp8ZAACAAp-XAAA8AqAlAABkAqCbAAC-AqEjAAHEAqGnAAD0AqIpAACSAAB-AqLdAADcAqNjAAHEAqRVAqQXAAAGAABGAAA4AqmTAqldAqWVAADyAqYXAAGaAqaZAADwAqclAABkAqebAACoAqgjAAHEAqinAAD0AqkpAACSAAB-AAA0AqojAAHEAqwXAqrVAAAGAqvdAqunAAD0AADmAAA0AAFsAq1JAq0LAAAkAAAqAq3LAAAkAAAqArWJAq7LAAAkArVfArITAq_dAADcArFVArCXAAAQArEjAAIIAAFiArHlAABkAABqArKdAADcArUVArTjArOlAABkArSXArRnAAHMAACWAAFSAAFiAACyAAAqAroTArndArkfArbLAAAkArjjAreXAABGArgVAAA4ArilAABkAABqAAFiArmLAAAkAAAqAAA0Ar6dAr3fAr2jArtLAAAkAr1VArwlAABkAr0XArznAAHMAACWAAGUAAAyAAFiAr5LAAAkAAAqAAA0At3lAsqTAsnLAsUPAsJJAsCfAABkAsEjAAG-AsGVAAAsAsIXAAC2AAFGAsLfAABkAsNjAAG-AsTXAsQVAAAgAsSdAAFSAAA0AAFGAseJAsXXAAC2AsdjAsadAAGcAscVAAAuAAAGAAFGAsmdAshXAAFSAsljAskVAAA4AAAGAAFGAAA0AspfAABkAAAqAtQJAsxdAsuLAAG0AswfAABkAAAqAs9PAs6LAs1jAAG-As5XAs4VAAAgAAA4AABGAs8fAABkAAAqAs_fAABkAtPLAtOjAtNVAtMZAtLXAtKbAtJnAtIpAAB-AADAAACWAABKAAGYAACQAACyAAFiAAAqAtiPAthXAteLAtVVAAAgAtXjAAG6AtddAtcZAtbbAAISAAC-AAFqAAA0AtgfAABkAAAqAAA8At2dAt1XAtmfAABkAt0LAtzZAtyVAtxbAtwjAtvnAtupAAB-AADAAACWAAFiAAC-AAAyAACAAAAqAAA8AAA0AADoAyshAvrRAt8NAAASAu6fAt_LAABuAu5PAueJAuVTAuEdAAFYAuGVAAAyAuIjAAFcAuKZAACAAuMlAAFKAuOXAAA8AuQbAAC-AuSnAAEYAuUpAACaAAB-AuXdAAFYAuZjAAFcAudVAucXAAAGAABGAAA4AugjAAFcAuyTAuxdAukVAAEMAumlAAFKAuoZAAEKAuqXAAE4AusbAACcAuunAAEYAuwpAACaAAB-AADGAu4dAu3VAu2XAAAGAADQAADMAADGAACiAu-PAu9jAAFcAAGqAvUJAvJTAvCdAAFYAvIjAvFlAAByAvHVAAFaAABOAAGqAvLdAAFYAvTjAvOlAAByAvSVAvRXAAA6AAFSAABOAAGqAvqdAvfTAvejAvZXAAA6AvblAAByAvdVAAA4AABOAAGqAvpLAvojAvjlAAByAvnVAvmXAAA6AAGoAAAyAAGqAACiAACmAvtlAAFKAyLfAxCJAwpPAwWTAv7NAv0XAAC6Av2LAAAqAv4dAAA0Av6VAAAyAADuAwNLAv-dAAAcAwAXAAE2AwCVAAAyAwEZAACAAwGbAAEwAwIjAAGGAwKnAAB4AwMpAACaAAB-AwVjAwQdAAHyAwSXAAA6AwUVAAAyAADuAABaAwedAwZNAAA0AwbLAAAcAwdjAAHyAABaAwijAwhXAAA6AAFSAwoXAwnVAwmLAAE8AABaAAA4AABGAxBLAw2TAwtXAAE2Aw1VAwwNAAAqAwydAAAcAw0nAAE-AADqAAAGAw4dAAAcAxAXAw_VAw8NAAAqAw-nAAEiAADqAAAKAAFSAACiAxuPAxfLAxYTAxXdAxINAAAqAxKVAAAiAxMjAAGGAxOXAAE4AxQZAACEAxSbAACcAxUnAAB4AxWpAACaAAB-AAGKAxeXAxbNAAAqAxdVAAE8AAAUAAA8AxpTAxodAxnjAxkXAAA6AxmVAAA4AADuAABaAAGKAxtXAxsjAAA6AABaAAA8Ax8TAx7dAxyXAAE4Ax6VAx5LAx2NAAAqAx4nAADKAADqAACiAAAGAAGKAyKVAyJdAyILAyHXAyCNAAAqAyGZAyFnAAEiAADqAACAAAA8AACiAAGKAAAKAyrPAyqjAydTAyWdAyRNAAFiAyTXAAA6AyVVAAA4AABOAycJAyZNAAFiAybVAAAyAABOAAGKAylJAygdAAHyAykVAyjXAAA6AAFSAABOAypLAyoXAAA6AAA8AADsAAGqAAGkA3wNA1tfA0uLAyxRAAASAznJAzQPAzHTAy2dAAAcAy4XAAC6Ay6VAAAyAy8ZAACAAy-jAAGGAzAbAAEAAzClAAFIAzEnAAB4AzGpAAEsAAB-AzJdAAAcAzLjAAGGAzPVAzOXAAAEAABGAAA4AzcTAzTXAAC6AzbVAzWdAAAcAzYlAAAaAzanAAE-AADqAAAGAzedAAAcAzglAAFIAzmVAzlXAzknAAFCAADqAAFSAAAKA0NPAz4XAzrjAAEQAztVAAAEAzzTAzwdAAE0AzylAAFIAAEyAz3dAz2lAAFIAAAUAAA4A0MTA0JdAz8VAAAiAz-ZAACEA0AjAAGGA0CbAAEuA0ElAAFIA0GnAAB4A0IpAAEsAAB-A0LlAAFIAAGKAAA8A0hTA0edA0RXAAE0A0dVA0UbAAEuA0cZA0XjAAA4A0ZlAAFIA0bnAADKAADqAAFWAAAGA0glAAFIAAGKA0tXA0klAAFIA0sVA0rdA0qZA0pnAAFCAADqAACAAAGKAAAKAAA8A1OJA1NPA04TA0zXAAC6A01RAAASA03VAAAyAADuA1AdA07lAAGOA09jAAHyA0_RAAASAABaA1GVA1DXAAAEA1FlAAIKAAFSA1MjA1JRAAASA1LXAAH0AADuAAA4AACiA1sPA1RRAAASA1nTA1cjA1ZdA1WXAABGA1YVAAA4AADuA1blAAFwAAGKA1mdA1hVA1glAAIKAABaA1lXA1klAAFSAABaAADuAADGA1rXA1qVAAAEAADMAAA8AACiA2zPA2OJA1_TA1yXAAC6A10RAAASA12VAAAyA1-jA15dAAHyA19LA18lAAFwAABOAADuAAGqA2DdA2CjAAHyAAGqA2NVA2GRAAASA2MjA2JXAAAEA2LlAAFwAAFSAAGqAACqA2QRAAASA2iLA2hjA2aTA2VlAAFwA2ZdA2YVAAA4AABOAAGKA2eVA2dXAAAEAAA8A2glAAFwAAAUAAGqA2sTA2rjA2qdA2nVAAA4A2pXAABGAADuAAAcAAGqA2yjA2xVA2wXAAAEAAA8AADMAAGqA21RAAASA3vLA3QJA3PlA26dAAGOA3ATA29XAAC6A2_VAAAaAAAGA3OVA3NZA3MXA3LbA3KjA3JnA3IpAAB-AAEIAACUAAGqAAEGAAGeAACKAACqAAGkA3cTA3bdA3alA3ZjA3WXAABGA3YVAAA4AAAGAAGqAAGkAACmA3udA3tVA3sXA3rZA3qlA3pbA3ojA3nnA3mpAAB-AAEIAACUAAGqAAC-AAGkAACAAAA8AAAyAACmAACiA8mfA7HLA5eRA4zPA4UJA4JTA34dAAAcA36VAAAyA38jAAGGA3-ZAACAA4AlAADsA4CXAAA8A4EbAAC-A4GnAAB4A4IpAADEAAB-A4LdAAAcA4NjAAGGA4TVA4QlAAAKA4SXAAAGAABGAAA4A4WlAADsA4oTA4ndA4aVAAAiA4cjAAGGA4eZAACEA4gXAAF4A4ibAABsA4knAAB4A4mpAADEAAB-AAA0A4yXA4rVAAAGA4tjAAD2A4xdA4wnAAB4AADmAAA0AAGUA5JJA4-TA49jA44XAAA8A46lAABwA48VAADeAABqAAFiA5AdAAAcA5IjA5DlAABwA5HVA5GXAAD2AAFSAABqAAFiA5VTA5UdA5TjA5OXAABGA5QlAABwA5SVAAA4AABqAAFiAAA0A5djA5YlAABwA5cVA5bXAAD2AAGUAAAyAAFiA6MPA51JA5qTA5jjAAGGA5plA5mVAAAyA5oXAAFQAAFGAABMA5sdAAAcA5ujAAGGA50XA5zVA5ylAABQAABMAAA4AABGA6BTA6AdA55jAAGGA5_lA58VAAAiA5-XAAFSAAFGAABMAAA0A6LXA6KlA6FVAABQA6JdA6InAAB4AADmAAA0AADoAAA8A6oJA6nlA6WTA6VjA6SXAADiA6UVAADeAAAGAAFiA6YdAAAcA6mjA6lVA6kZA6jXA6ibA6hnA6gpAAB-AADAAACWAABKAAGYAACQAACyAAFiAADoA60TA6zdA6yjA6tVAAA4A6xlA6wXAABGAAAGAAAKAAFiAAA0A7GdA7FVA7EjA7DZA7ClA7BXA7AbA6_nA6-pAAB-AADAAACWAAC-AAA8AADoAACAAAFiAAAyAAA0A8ljA7uTA7ZdA7YPA7NJAAHyA7PVAAA4A7XlA7SXAABGA7WRA7VnAADqAAHWAADuAAHaAACiA7tJA7sPA7nRA7eVAAAyA7gXAAA8A7iZAACAA7mlA7lnAADqAAHWAAHaA7pVAAAyA7rXAADkAADuAACiAAA0A8KJA7zdA7yPAAHyAACiA8JVA8IPA77RA74lAAAKA76XAAAGAAFSA8HXA8GZA8FbA8ElA8DnA8CpAAB-AADAAAHWAADoAABKAAIGAAGYAACiAAHYA8kVA8TRA8SPA8PlAAAKA8RXAAAGAAGUAACiA8jdA8iPA8hXA8gZA8fbA8elA8dnA8cpAAB-AADAAAHWAADoAAC-AADOAAA8AACiAAA0AADMAAEWA-aLA-ZPA9gRA9HJA86TA8tVAAAyA85jA8wdAAHyA8yXAAA8A80ZAACAA84lA83nAADqAACUAABOAAGqA8-dA89jAAHyAAGqA9GVA9FjA9ClAAAKA9EXAAAGAAFSAAGqAACqA9XTA9WdA9NVA9MjAAA4AAGqA9VjA9UlA9RXAABGA9TnAADqAACUAABOAAGqAAA0A9fVA9ejA9blAAAKA9dXAAAGAAGUAAGqAAICA9wTA9vjA9odA9lVAAA4A9nXAABGAAIEA9uJA9rVAAAyA9tXAADkAAIEAAA0AAGqA-GJA91dA90jAAHyAAGqA-FjA-EVA-DXA-CnA-BZA-AbA9_lA9-pAAB-AADAAADoAABKAACKAACUAAGYAACqAAGqA-YdA-XXA-WVA-VZA-UjA-TnA-SbA-RlA-QpAAB-AADAAADoAAC-AACUAAGqAAEaAAICAAA8AAA0AAB0AAAqBQLBBEYRBA3fA-gLAAAkBAAPA_fTA--dA-lJAADcA-5hA-oNAABUA-qVAADyA-sXAAGaA-uZAADwA-wlAABkA-ybAACoA-0jAAHEA-2nAAD0A-4pAACSAAB-A-7VAADyA-9jAAHEAABoA_WJA_BVAAAyA_ThA_ENAABUA_GZAACAA_IXAAA8A_KlAABkA_MbAAC-A_OjAAHEA_QnAAD0A_SpAACSAAB-A_VjAAHEAABoA_chA_ZNAABUA_bnAAD0AAG2A_enAAD0AACYA_1hA_iNAABUA_sJA_ldAADcA_njAAHEA_rVA_qXAAAGAABGAAA4A_0VA_vlAAAKA_xXAAAGA_zjAAHEAADWAADUA_7dA_4JAADcA_6nAAD0AACYA__VA_-jAAHEAABoAACeBAeJBAFhBAENAABUAAAIBARTBAIdAADcBAOVBALXAAAQBANjAAIIAABoBAQlAABkAAFkBATdAADcBAdVBAcjBAbnBAYXAAHMBAalAABkAAFSAACYAABoAACeBA2NBAhhAABUBA1dBAsTBArjBAmXAABGBAoVAAA4BAqlAABkAAFkAABoBAulAABkBA0VBAzXBAynAAHMAACYAAGEAAAyAACkAAAIBA5LAAAkBDnPBCaJBBxTBBgNBBRhBBAdAAA0BBCVAAAyBBEjAAFiBBGZAACABBIlAADoBBKXAAA8BBMbAAC-BBOnAACWBBQpAADAAAB-BBTVAAAyBBfjBBWdAAHyBBYXAAA8BBaZAACABBelBBdnAADqAACYAAFkAABoBBiVAAAyBBwjBBldAAHyBBnXAAA8BBpZAACABBvhBBulBBtnAADqAAFAAAFmAAAqAADaBB7dBB4NBB1hAAA0BB3jAAHyAABoBB6jAAHyAADaBCPNBCGhBB_jAAFiBCFVBCClAAAKBCEXAAAGAABGAAA4BCOVBCJXAAAGBCNjBCMlAAAKAAFSAABGAACeBCZVBCYZBCTXAAAGBCXjBCWlAAAKAAFSAABGAAGAAAFMBDQNBC3hBCelAADoBCwTBCvdBCijAAFiBCkVAACyBCmZAACQBCoXAAGYBCqbAABKBCsnAACWBCupAADAAAB-AAAcBCyjAAFiBC2XBC1VAAAGAADeAADiBDHTBDGdBC9VBC8jAAA4AABoBDFjBDElBDBXAABGBDDnAADqAACYAAFkAABoAAAcBDPVBDOZBDLXAAAGBDNlAAAKAAFQAAF-AAFOBDcTBDbdBDajBDVVAAA4BDZlBDYnAADqAAFAAAFmAADaAAAcBDmVBDljBDkdBDhlAAAKBDjXAAAGAAFQAAAcAADaAADUBEXNBEWhBEBJBD2TBDtXAAA8BDvlAADoBD1VBDydAAA0BD0nAADmAAB4AABQBD4dAAA0BEAjBD7lAABMBD_VBD-XAAFGAAFSAAAiAAGGBENTBEMdBELjBEGXAABGBEIVAAA4BEKlAABMAABQAAGGAAAcBEVjBEQlAABMBEUVBETXAAFGAAFQAAAyAAGGAACgAAAIBNUNBJzhBGOLBFbPBFKTBEzJBEgdAAA0BEiXAAC2BEkfAAAqBEmVAAAyBEoZAACABEqjAAFiBEsbAAD8BEulAAHSBEwnAACWBEypAAHmAAB-BFHdBE2fAAAqBE4VAACyBE6jAAFiBE8XAAHoBE-ZAACQBFAbAAHkBFClAAHSBFEnAACWBFGpAAHmAAB-BFJlAAHSAAGKBFMjAAFiBFOlAAHSBFWdBFRJAAA0BFVVBFUXAAAgAAA8AAAUBFaXBFZVAAAgAAA4AABGBF1JBFqTBFfXAAC2BFhlAAHSBFpVBFkfAAAqBFmdAAA0BFonAADmAADqAAAGBFsdAAA0BFulAAHSBF0VBFzXBFynAAHOAADqAAFSAAAKBGFTBGCdBF5XAAHoBGBVBF8lAAAwBF-bAAHkBGAnAADKAADqAAAGBGElAAHSAAGKBGNXBGIlAAHSBGMVBGLnAAHOAADqAAAKAAA8BIIfBHdTBG2dBGlPBGUJAAA0BGWVAACyBGYXAAGaBGaZAACQBGcbAACoBGejAAFiBGglAABkBGinAACWBGkpAACSAAB-BGnXAAGaBG1VBGqJAAA0BGsbAACoBG0ZBGvjAAA4BGxlAABkBGznAADKAADqAAFWAAAGBHWJBHJPBG6XAAHuBG8VAAAyBG-ZAACABHAbAAHsBHCjAAFiBHElAABkBHGnAACWBHIpAACSAAB-BHLXAAHuBHVVBHObAAHsBHUZBHRlAABkBHTnAADmAADqAAFWAAAGBHaPBHZlAABkAAGKBHclAABkAAGKBHzJBHoPBHhdAAA0BHjjAAFiBHnVBHmXAAHqAABGAAA4BHqlAABkBHsdAAA0BHyVBHxXBHwnAAHMAADqAAFSAAAKBH7PBH6XBH3VAAHqBH5lAABkAAAUAAA8BIHVBIGXBIFZBIAlAABkBIEdBIDnAAHMAADqAAGKAACAAAA8AAAyBI0PBIfJBIUTBINjAAFiBITlBIQVAAAyBISXAAGUAAD2AABwBIWdAAA0BIYjAAFiBIeXBIdlBIcVAABqAAA4AABwAABGBIrTBIqdBIjjAAFiBIplBImVAABqBIoXAAFSAAD2AABwAAAcBItjAAFiBIzXBIylBIxVAABqAADeAABwAAA8BJUJBJTlBJCTBI5XAAGUBJBVBJAjBI9dAAA0BI_nAADmAAB4AAD2AAAGBJEdAAA0BJSVBJRjBJQZBJPXBJObBJNnBJMpAAB-AADEAAB4AABsAAF4AACEAAGGAAAiAADsBJgTBJfdBJejBJZVAAA4BJdlBJcXAABGAAAGAAAKAAGGAAAcBJydBJxVBJwjBJvZBJulBJtXBJsbBJrnBJqpAAB-AADEAAB4AAC-AAA8AADsAACAAAGGAAAyAAAcBMNPBKkLBKRJBKETBKDjBJ6XAAC2BJ8fAAGGBJ-dAAHyBKAVAAAyBKClAAG-AAFkAABoBKIdBKHjAAHyAABoBKQVBKPjBKMlAAAsBKOXAAAgAAFSAABoAACeBKjjBKcTBKVfAAGGBKXlAAG-BKbdBKaVAAA4AAFkAAGKBKelAAG-BKiVBKhXAAAgAAA8AAAUAABoBLUfBK5TBKydBKxjBKqXAABGBKsJAAHyBKuVAAA4BKwlAABkAAFkAABoBK0lAABkBK4JBK3VAAAyAAFkAAGKBLHdBK-JBK9nAADYAACYBLAlAABkBLGVBLFXBLEnAAHMAACYAAA8AAAUBLTVBLSjBLLlAABkBLRJBLQXBLPnAAHMAACYAAFSAAGKAABoAACeBLkTBLjjBLcdBLZVAAA4BLbXAABGAAFoBLiJBLfVAAAyBLhXAADkAAFoAAAcAABoBL6JBLpdBLojAAHyAABoBL5jBL4VBL3XBL2nBL1ZBL0bBLzlBLypAAB-AADEAADsAABsAACMAACYAAF4AACeAABoBMMVBMLjBMKdBMJpBMIXBMHZBMGbBMFlBMEnAAB-AACYAADsAAC-AAF-AAA8AADEAAAcAABoAAFOBNTlBMkTBMRfAABkBMjLBMaJBMVdAAG0BMXXAAC2BMZVAAAuAAAGBMidBMhjBMeXAABGBMgVAAA4AAAGAABoAACkAACgBM-dBMrJBMoLAAG0BMqfAABkAACgBMtfAABkBM9LBM8XBM7ZBM6VBM5bBM4jBM3nBM2pAAB-AAESAACYAABoAAC-AAAyAACAAAA8AACgBNSJBNBfAABkBNRLBNQVBNPZBNOXBNNbBNMjBNLnBNKpAAB-AAESAACYAABoAAEOAAGWAACMAACeAACgAACkAAGCBP8hBO3lBNYfAABkBN6LBNpJBNoPBNdjAAG-BNjTBNgVAAAsBNiXAAC2AAAMBNldAAG0BNnVAAAsAAA4AAAIBN5PBN0XBNtjAAG6BNxTBNwdAAFSAADIBNzVAAAgAADUBN4TBN3jAAG-AAB6AAA8AAAIBOOTBONjBOEdBODPBOAXAABGBOCVAAA4AAAMAAAIBOMPBOLJBOIVAAAyBOKXAADkAAAMAAAcAAAIAADaBOmJBOVdBOUPBOTjAAHyAADaAAAIBOljBOkVBOjPBOinBOhXBOgZBOfbBOepAAB-AADEAABsAAGAAAF4AAFAAAAIAAFMAADaBO2jBO1VBO0dBOzZBOynBOxXBOwbBOvpAAB-AADEAAC-AAA8AAFAAADSAAAcAADUAADaBPbJBPaPBPHLBPGjBPBTBO-XAAC2BPAVAAAyAAAMBPDXAAG6BPFdAAHyAAFSAAEgBPZfBPYjBPPTBPMdAAHyBPOVAAAyAAAOBPXnBPSdAADYBPWVBPVXAAHMAAFSAAAOAAG8AAEgAADsAAAIBPrTBPqdBPjfBPiVBPhjAAA4AAEgAAAOBPpLBPoVBPnjAAA4AAEgAAAOAADsAAGKBP7VBP6jBP5PBPyLBPxXAAAgAAA8BP4fBP3nBP2XAAHMAAA8AAG8AADsAAAIAAEgAAAOBQKlBQJPBQGLBQDJBQCjAAG-AABoBQFjAAG-AABoBQIfAABkAAAqAAAIAADoBYNfBUmLBShRBRuTBQ5JBQSdAAAcBQoPBQVVAAAyBQXjAAGGBQnhBQalAADsBQcZAACABQeNAAAqBQgXAAA8BQibAAC-BQknAAB4BQmpAADEAAB-AABoBQ0jBQrXAAA8BQtlAABwBQzNBQwhAAAqBQyVAADeAAFkAAAIBQ4hBQ3NAAAqAAAIAABoBRddBRQPBQ9VAAAiBQ_jAAGGBRPhBRCNAAAqBRElAADsBRGZAACEBRIXAAF4BRKbAABsBRMnAAB4BROpAADEAAB-AABoBRUhBRTNAAAqAAAIBRcjBRXXAABGBRZlAABwBRbVAAA4AAFkAABoBRpPBRglAADsBRmhBRjNAAAqBRljAAGGAADIBRojAAGGAABoBRthBRsNAAAqAAAIAACkBSEPBRxjAAGGBSDhBR0NAAAqBR-dBR3JAAAcBR9VBR6lAAAKBR8XAAAGAADWAADUBSCVBSBXAAAGAABGAAA4AABoBSIhBSHNAAAqAAAIBSWdBSLJAAAcBSVNBSUjBSPlAABwBSTVBSSXAAD2AAGEAAAyAABoAAAIBSgJBSfjBSalAABwBSeVBSdXAAD2AAFSAACeAABoAACkBTnPBS4NBSlhAAAqBSpTBSojAAGGAABoBS1dBSsJAAAcBSwVBSvjAAGGAABoBS0XBSzjAAGGAABoAAAQBS3jAAGGAABoBTQJBS7jAAGGBTPhBTGVBS_TAAAyBTBdAAAcBTFXBTElAABQAAEgAABGBTIdAAAcBTOTBTNlBTMXAAFQAAAMAAAOAAA4AABoBTcTBTTjAAGGBTblBTadBTXVAAAiBTZXAAFSAAAMAADIAAEgBTejAAGGBTmXBTlhBTklBTjVAABQAADUAAEgAABoAAA8BUlNBTqhAAAqBUGJBUFlBT0TBTzjBTwXAADiBTyVAADeAAAGAABoBT2dAAAcBUEVBUDZBUCXBUBbBUAjBT_nBT-pAAB-AAESAACYAABoAAEOAAGWAACMAACeAAGCBUSTBURdBUQlBUPjBUMXAABGBUOVAAA4AAAGAABoAAGCAACkBUkdBUjVBUiXBUhZBUglBUfbBUejBUdnBUcpAAB-AAESAACYAABoAAC-AAGCAACAAAA8AAAyAACkAAAIBWYhBWXNBWWPBVnRBVKJBU_TBUudAAA0BUwVAAAyBUyjAAFiBU0ZAACABU2lAADoBU4XAAA8BU6bAAC-BU8nAACWBU-pAADAAAB-BVBdAAA0BVDjAAFiBVJVBVGlAAAKBVIXAAAGAABGAAA4BVMjAAFiBVeTBVddBVQVAACyBVSlAADoBVUZAACQBVWXAAGYBVYbAABKBVanAACWBVcpAADAAAB-AADGBVmdBVlVBVilAAAKBVkXAAAGAADQAADMAADGBV9JBV0TBVrjAAFiBVtVAAAyBVvdAAA0BVzXBVylAAGUAABaAADuBV2dAAA0BV4jAAFiBV8VBV7lAABqAABaAAA4BWLTBWIdBWBVAACyBWDjAAFiBWHXBWGlAAFSAABaAADuBWKjAAFiAADGBWNjAAFiBWVdBWUVBWTXBWSlAABqAABaAAA8AADMAADGAACiAAACBYMNBYLPBXUJBW5RBWsTBWfVAAAyBWrjBWidAAHyBWkXAAA8BWmZAACABWqlBWpnAADqAACYAAFkAABoBWwdBWvjAAHyAABoBW4VBWzXAAAGBW3jBW2lAAAKAAFSAABGAACeBXTjBXCTBW9dAAHyBW_VAAAyBXBXAADkAADuBXEdAAHyBXSVBXRXBXQZBXPbBXOlBXNnBXMpAAB-AAH2AACYAAGmAAH8AACMAAH6AACeAABoBXuRBXlTBXkdBXbVBXajAAA4AABoBXjjBXilBXfXAABGBXhnAADqAACYAAFkAABoAAEkBXtVBXsdBXpXAAAGBXrlAAAKAAHcAAEkAADMBX4TBX3dBX2jBXzVAAA4BX1XAABGAADuAABoAAEkBYKdBYJVBYIXBYHZBYGjBYFbBYElBYDnBYCpAAB-AAH2AACYAAGmAAC-AABoAADOAAA8AADMAAEkAACiAAACBahNBaghBYvPBYgRBYdTBYWJBYVjAAFiAAGqBYadBYZjAAFiAAGqBYcjAAFiAAGqBYfjAAFiAAGqBYkJBYjjAAFiAAGqBYoTBYnjAAFiAAGqBYsLBYrjAAFiAAGqBYujAAFiAAGqBZjRBZMJBY_TBY-jBY1XAAA8BY3lAABMBY9VBY6dAAA0BY8nAADmAACUAABOAAGqBZBdAAA0BZLjBZElAABMBZKVBZJLBZIXAAFGAAFSAACiAABOAAGqBZidBZXTBZWjBZRXAABGBZTlAABMBZVVAAA4AABOAAGqBZhLBZgjBZblAABMBZfVBZeXAAFGAAGoAAAyAAGqAACiAACmBafLBaAJBZ_lBZuTBZpXAAGUBZtVBZsnAADmAACUAAAGBZwdAAA0BZ-VBZ9ZBZ8XBZ7bBZ6jBZ5nBZ4pAAB-AAEIAACUAAGqAAEGAAGeAACKAACqAAGkBaMTBaLdBaKlBaJjBaGXAABGBaIVAAA4AAAGAAGqAAGkAACmBaedBadVBacXBabZBaalBaZbBaYjBaXnBaWpAAB-AAEIAACUAAGqAAC-AAGkAACAAAA8AAAyAACmAACiAABeBcZhBcYLBbbRBbaPBbDJBa2TBapVAAAyBa1jBasdAAHyBauXAAA8BawZAACABa0lBaznAADqAACUAABOAAGqBa6dBa5jAAHyAAGqBbCVBbBjBa-lAAAKBbAXAAAGAAFSAAGqAACqBbZdBbSTBbJVBbIjAAA4AAGqBbRjBbQlBbNXAABGBbPnAADqAACUAABOAAGqBbYVBbVXAAAGBbXlAAAKAAHUAADUAAEqAAAIBcXPBb4JBb3jBbmTBbhVAAAyBbllBbkXAADkAAAMAAAOBbodAAHyBb2VBb1lBb0nBbzXBbyZBbxbBbwpAAB-AAH4AAIAAACKAAH-AACUAAHQAACqAAGqBcETBcDjBcCdBb9VAAA4BcBlBcAXAABGAAAMAAAOAAEqAAGqBcWdBcVVBcUXBcTlBcSpBcRZBcQbBcPjBcOnAAB-AACUAAGqAAC-AADSAAH4AAHQAAA8AADUAAEqAAAIAAACAABeCWWFB6bDBosBBgrfBeYNBchhAABeBcjLAAACBdhRBcmPAAAIBdGJBc7TBcqdAAEqBcsVAADUBcuXAAA8BcwlAAHQBcypAAH4Bc0ZAADSBc2bAAC-Bc4jAAGqBc6nAACUAAB-Bc9jAAGqBc_dAAEqBdFVBdClAAAOBdEXAAAMAABGAAA4BdIjAAGqBdaTBdZdBdMVAACqBdOlAAHQBdQnAACUBdSXAAH-BdUZAACKBdWbAAIABdYpAAH4AAB-AAHyBdgVBddlAAAOBdfXAAAMAADkAAAyBdjPAAAIBd7JBdmdAAEqBduTBdpVAADUBdtXBdslAAHUAAAKAAAGBd4VBdxjAAGqBdzlAABOBd3XBd2nAACUAADqAABGBd6jAAGqAAA4BeJTBeGdBd_VAACqBeBjAAGqBeFlBeEXAAFSAAAGAAAKBeIjAAGqAAHyBeXVBeMjAAGqBeWdBeVXBeUZBeRlAABOBeTnAACUAADqAACAAAA8AAHyAAAyBeahAABeBgMPBfZRBeeLAACiBe-JBezTBeidAACmBekVAAAyBemXAAA8BeoZAACABeqlAAGkBesbAAC-BeujAAGqBewnAACUBeypAAEIAAB-Be1dAACmBe3lAAGkBe5jAAGqBe9XBe8VAAAGAAA4AABGBfAlAAGkBfSTBfRdBfEVAACqBfGZAACKBfIXAAGeBfKbAAEGBfMjAAGqBfOnAACUBfQpAAEIAAB-AAA0BfYXBfVVAAAGBfXnAACUAADmAAGUBfxJBfcdAACmBfoTBffLAACiBfhjAAGqBfnlBfkVAAAyBfmXAAGoAAFGAABMBfqjAAGqBfwXBfvlBfuVAABOAAA4AABMAABGBf_TBf-dBf1jAAGqBf9lBf4VAABOBf6LAACiBf8XAAFSAAFGAABMAAA0BgBjAAGqBgLXBgKlBgFVAABOBgJdBgInAACUAADmAAA0AABMAAA8BgcRBgZJBgWTBgTLBgSjAAGqAAFiBgVjAAGqAAFiBgYjAAGqAAFiBgbjAAGqAAFiBggTBgfjAAGqAAFiBgoJBgldBgkjAAGqAAFiBgnjAAGqAAFiBgqjAAGqAAFiBkTLBiihBgvNAAACBgxPAACiBhpJBhQRBhHTBg2dAAEkBg4VAADMBg6XAAA8Bg8ZAADOBg-jAABoBhAbAAC-BhClAAGmBhEnAACYBhGpAAH2AAB-BhJdAAEkBhLjAABoBhPVBhOXAADuAABGAAA4BhaTBhTVAADMBhVdAAEkBhZXBhYlAAHcAAAKAAAGBhcdAAEkBhmVBhfjAABoBhhlAAFkBhlXBhknAACYAADqAABGBhojAABoAAA4BiFRBhsjAABoBh-TBh9dBhwVAACeBhyXAAH6Bh0ZAACMBh2bAAH8Bh4lAAGmBh6nAACYBh8pAAH2AAB-AAHyBiEdBiDVBiCXAADuAADkAAAyAAHyBiTTBiQdBiJVAACeBiPXBiMjAABGBiOlAAFSAAAKAAAGBiSjAABoAAHyBihVBiWjAABoBigdBifXBieZBiblAAFkBidnAACYAADqAACAAAA8AAHyAAAyBikNAAACBimPAACiBjWRBjBJBi0TBizjBisdAADGBiuVAADMBiwXAAA8BiylAABaAABqAAFiBi4dBi3jAADGAAFiBjAVBi_jBi8XAADuBi-lAABaAAFSAAFiAACyBjLTBjKdBjJjBjGVAAA4BjIlAABaAABqAAFiAAA0BjVjBjUVBjTdBjQXAADuBjSlAABaAAGUAAA0AAAyAAFiBj0JBjzjBjiTBjbdAADGBjdVAADMBjhlBjgXAADQAAAGAAAKBjkdAADGBjyVBjxlBjwZBjvXBjubBjtnBjspAAB-AADAAACWAABKAAGYAACQAADoAACyAAFiBkATBj_dBj-jBj5VAAA4Bj9lBj8XAABGAAAGAAAKAAFiAAA0BkSdBkRVBkQjBkPZBkOlBkNXBkMbBkLnBkKpAAB-AADAAACWAAC-AAA8AADoAACAAAFiAAAyAAA0BmZRBlUPBkXNAAAIBlThBk4JBktTBkcdAACkBkeVAAAyBkgXAAA8BkiZAACABkklAAGCBkmbAAC-BkojAABoBkqnAACYBkspAAESAAB-BkvdAACkBkxlAAGCBkzjAABoBk3XBk2VAAAGAAA4AABGBk6lAAGCBlMTBlLdBk-VAACeBlAZAACMBlCXAAGWBlEbAAEOBlGjAABoBlInAACYBlKpAAESAAB-AAAcBlOjAABoBlSXBlRVAAAGAADeAADiAAAqBmENBltJBliTBlhjBlaXAAA8BlchAABoBlelAAEgBlgVAADUAABQAAGGBlsjBlllAAEgBlndAADIBlrVBlqXAAAMAAFSAAAiAAGGBmDjBlwhAABoBl6VBl5dBl0TAAA4Bl2lAAAOBl4XAAAMAAFQAAAcBmCTBmBdBl-XAABGBmAlAAEgAABQAAAcAAAyAAGGBmYhBmVTBmKdBmJjAABoAAGGBmUJBmRVBmOXAAAQBmQjAABoAAGGBmTjAABoAAGGAAAcBmXjAABoAAGGAAAqBnNTBm4PBm1hBmodBmfJAACkBmhjAABoBmnlBmkVAACeBmmXAAFSAAD2AABwBm0JBmrNAAAIBmtjAABoBmzlBmwVAAAyBmyXAAGEAAD2AABwAAAcBm3NAAAIAAAqBnMjBm7hAABoBnLNBnCdBm_VAAA4BnBXAABGAAAGBnKJBnFVAADUBnJlBnIXAADWAAAGAAAKAAAcAAAqAAGGBoDJBngdBnVPBnShAACkBnUNAAAIAAAqBnflBnahBnZjAABoAAGGBneNBndjAADIAAGGAAAqAADsBnuPBnrhBnkjAABoBnqXBnplBnoVAAFkAAA4AABwAABGBntNAAAIAAAqBoCVBoBjBnyhAABoBoANBn_lBn-ZBn9XBn8bBn7nBn6pAAB-AADEAAB4AABsAAF4AACEAADsAAAqAAGGAAAiBordBoWPBoLjBoIhAABoBoKNAAAIAAAqBoVXBoUlBoPNAAAIBoThBoSVAAFkAADeAAAqAABwAAA8BoqVBopjBoahAABoBoolBonZBomNBolXBokbBojnBoipAAB-AADEAAB4AAC-AAA8AAAqAACAAADsAAGGAAAyAAAcB0gRBrlNBo-hBoxlAADoBozPAAAIBo3LBo2fAAAqAABkBo7JBo6jAABoAAG-Bo9jAABoAAG-BqElBphJBpSTBpDVAAAOBpFjAAEgBpHPAAAIBpPLBpKfAADsBpMnAAG8BpOXAAA8AAHMBpRXAAA8AAAgBpUdAAGKBpcfBpXLAADsBpZVAAAOBpbjAAEgAAA4BpeVAAAOBpgjAAEgAAA4BpjPAAAIBp3LBpmfAADsBpojAAEgBpyTBprnAAG8BpxdBpuVAAAOBpwXAAFSAAHMAADYBp2dBp1VAAAOAAAyAAHyBp5jAAEgBp_TBp-XBp9dAAFSAAHyAAG6BqDXBqCVAAAMAAAyAAC2BrkfBrDLBqwTBqZJBqKjAADaBqMVAADUBqOdAAAcBqQZAADSBqSnAAFABqUXAAA8BqWbAAC-BqYpAADEAAB-BqrdBqcjAADaBqeVAAFMBqgPAAAIBqinAAFABqkXAAF4BqmZAAGABqobAABsBqqpAADEAAB-BqtPAAAIBqvjAADaAAHyBqyjAADaBq8dBq1PAAAIBq3JAAAcBq7VBq6XAAAMAADkAAAyBq-PAAAIBrCXBrBVAAAMAAA4AABGBrVJBrGPAAAIBrMXBrJTAAA8BrLjAAB6AAG-BrUjBrRTBrQVAADUAAAgBrTdAADIAAFSAAG6BrXPAAAIBrjjBreTBrddBrcVAAA4AAAsAAG0BriVBrhXAAAMAAC2AAAsAAG-AABkBvHhBsuPBrplAAGCBsZTBsAdBrtJAACkBr_fBrwLAACgBryVAACeBr0ZAACMBr2XAAGWBr4bAAEOBr6jAABoBr8nAACYBr-pAAESAAB-AABkBsUJBsTfBsELAACgBsGXAAA8BsIZAACABsKVAAAyBsMbAAC-BsOjAABoBsQnAACYBsSpAAESAAB-AABkBsYLBsXfAACgAABkAAG0BstfBscLAACgBsmJBsfdAACkBshjAABoBslXBskVAAAGAAA4AABGBssdBsrXBsqVAAAGAAAuAAC2AAG0AABkBuYLBtpfBtaTBtFJBs0VAAFOBs2jAABoBs4dAAAcBs6pAADEBs8XAAA8Bs-ZAAF-BtAbAAC-BtClAADsBtEnAACYAAB-BtXdBtIjAABoBtKVAACeBtMXAAF4BtOnAACYBtQZAACMBtSbAABsBtUlAADsBtWpAADEAAB-BtZjAABoAAHyBtcjAABoBtkdBtfJAAAcBtjVBtiXAAFoAADkAAAyBtoVBtnXAAFoAABGAAA4BuFTBt4dBttVAACeBtvjAABoBt3lBtyJAAGKBt0XAAFSBt2nAACYAAHMAABkBuCJBuBlBt8VAAAUBt-XAAA8BuAnAACYAAHMAABkBuEnAACYAADYBuNdBuMlBuJJAAGKBuLVAAFkAAAyAABkBuPjAABoBuXXBuWJBuVVBuUlAAFkAABkAAA4AAHyAABGBusJBubjAABoBujTBuilBufVAAAUBuhXAAA8AAAgAAG-BurfBuqlBundAAGKBupVAAFkAAA4AAG-AAGGBu6TBu3dBuwVAACeBuyjAABoBu2lBu1XAAFSAAAgAAAsBu5jAABoAAHyBu8jAABoBvGXBvFfBvEdBvDVBvClAAFkAAG-AAAyAAHyAAGGAAC2BytLBw0fBwJPBvqJBvfTBvOdAAAcBvQVAAAyBvSjAAGGBvUZAACABvWlAADsBvYXAAA8BvabAAC-BvcnAAB4BvepAADEAAB-BvhdAAAcBvjjAAGGBvpVBvmlAAAKBvoXAAAGAABGAAA4BvslAADsBv-TBv9dBvwVAAAiBvyjAAGGBv0ZAACEBv2XAAF4Bv4bAABsBv6nAAB4Bv8pAADEAAB-AAA0BwIXBwBVAAAGBwDjAAD2BwHdBwGnAAB4AADmAAA0AAGUBwfJBwUTBwTjBwOXAAA8BwQlAABwBwSVAADeAABqAAFiBwWdAAAcBwejBwZlAABwBwdVBwcXAAD2AAFSAABqAAFiBwrTBwqdBwpjBwkXAABGBwmlAABwBwoVAAA4AABqAAFiAAA0BwzjBwulAABwBwyVBwxXAAD2AAGUAAAyAAFiBxgTBxLJBxEPBw5VAAAyBw7XAAA8Bw9ZAACABxDlBxAdAAGKBxCnAADqAAHMAABkBxGXAAA8BxKVBxJlAAAUAABkAAHqBxXPBxWlBxVdBxQVAAAKBxSXAAFSBxUnAADqAAHMAAA0AABkBxfdBxejBxbVAAA4BxdXAABGAAHqAAFiAAA0ByIdBxpJBxmPBxllAAGKAABkBxolAAGKAABkBx3PBx2XBxtVAAAGBx1bBxwZAAFWBx0lBxznAADqAADmAABkAAHsAAHuByHXByGVByFZByEbByDjByClByBnByApAAB-AACSAACWAABkAAFiAAHsAACAAAAyAAHuByaPByZXByMVAAAGByYJByXbByQZAAFWByWjByVlByUnAADqAADKAABkAAA4AACoAAA0AAGaBysJByrVByqXBypZByobBynjBymlBylnBykpAAB-AACSAACWAABkAAFiAACoAACQAAGaAACyAAA0BzhPBzIJBy5TByyXAAA8By4lBy1VAAAKBy3nAADqAAHOAAHSBy9dBy8lAAGKAAHSBzHXBzAVAAAGBzGlBzFbBzEnAADqAADKAAHkAAAwAAHoBzUTBzTdBzSlBzNVAAAKBzPXAAFSBzRnAADqAAHOAAHSAAA0BzgXBzflBzYVAAAGBzefBzddBzcnAADqAADmAAA0AAAqAAHSAAC2BzzTBzyjBzxlBzqdBznXAABGBzpVAAA4AAAgBzwJBztVAAAUBzvXAAA8AAAgAAA0AAHSAAFiB0LJBz4dBz3lAAGKAAHSB0KfB0JVB0IjB0HXB0GZB0FbB0ElB0DnB0CpAAB-AAHmAACWAAHSAAHkAACQAAHoAAFiAACyAAAqB0fdB0eXB0dfB0cVB0bZB0ajB0ZbB0YlB0XnB0WpAAB-AAHmAACWAAHSAAD8AAFiAACAAAAyAAAqAAC2AAA0B4CfB4BLB1UPB0lNAAAIB0nhAACgB09JB0yTB0rjAAGGB0xlB0uVAAAyB0wXAAFQAAFGAABMB00dAAAcB02jAAGGB08XB07VB06lAABQAABMAAA4AABGB1JTB1IdB1BjAAGGB1HlB1EVAAAiB1GXAAFSAAFGAABMAAA0B1TXB1SlB1NVAABQB1RdB1QnAAB4AADmAAA0AADoAAA8B2iJB1tNB1iTB1ZVAADUB1bjAADaB1ddAAAcB1hlB1gXAAFQAAAGAAAKB1kdAAAcB1mjAADaB1sVB1plAAFmB1rnAAFAAADqAAA4B2HhB14TB1xVAAFOB1zZAAF-B13XB12lAAFQAAAKAAAGB16dAAAcB2EVB19jAABoB1_lAAFkB2DXB2CnAACYAADqAABGB2GjAABoAAA4B2hlB2QTB2PjB2MXAADiB2OVAADeAAAGAAFiB2SdAAAcB2gjB2fVB2eZB2dXB2cbB2bnB2apAAB-AADAAACWAABKAAGYAACQAACyAAFiAADoB3MTB3DdB2wNB2nVAAFMB2pZAAGAB2vXB2sjAABGB2ulAAFSAAAKAAAGB26hB2zVAACeB25XB22jAABGB24lAAFSAAAKAAAGB3CjB29VAAA4B3BlB3AXAABGAAAGAAAKAAFiB3HNB3GjAADaAAHyB3LhB3KjAABoAAHyAAA0B3eNB3dVB3QjAADaB3cdB3bXB3aZB3VhAAAqB3XlAAFmB3ZnAAFAAADqAACAAAA8AAHyAAAyB3uhB3tVB3ijAABoB3sdB3rXB3qZB3nlAAFkB3pnAACYAADqAACAAAA8AAHyAAAyB4AdB3_VB3-jB39ZB38lB37XB36bB35nB34pAAB-AADAAACWAAC-AAA8AADoAACAAAFiAAAyAAA0AAAkB6aLB47PB4eJB4HNAAAIB4dhB4KdAACkB4UTB4TlB4OVAAAyB4QXAAGEB4SnAACYAAHMAABkB4WjAABoB4cXB4bVB4alAAFkAABkAAA4AABGAABUB44hB4tTB4sdB4jVAACeB4ljAABoB4nnAACYB4rXB4qlAAFSAABkAAHMAADcB43dB4yVB4xlAAFkAABkB42XB41jAABoAAIIAAAQAADcB46NAAAIAABUB5dTB5IhB5DdB5AVAACeB5CjAABoAAHEB5HJB5GnAACYAAD0AADcB5cNB5TJB5MVAADUB5SlB5RXB5QjAADWAAHEAAAGAAAKB5bdB5ajB5XVAAA4B5ZXAABGAAAGAAHEAADcAABUB5_dB5oJB5jhB5inAACYAAD0B5nNB5mnAAG2AAD0AABUB5-VB5thB5sjAABoAAHEB59NB58ZB57XB56lB55bB54jB53nB52pAAB-AACSAAD0AAHEAAC-AABkAAA8AACAAABUAAAyB6ZJB6GhB6FVB6EjAABoAAHEAADyB6YNB6XVB6WXB6VZB6UlB6TbB6SjB6RnB6QpAAB-AACSAAD0AAHEAACoAABkAADwAAGaAADyAABUAADcAAAkCK_BCGMhCBJNB8UfB6hLAAAqB6jPAAB0B7dRB7OTB65JB6odAAA0B6qXAAA8B6sVAAICB6uZAAEaB6wjAAGqB6ynAACUB60bAAC-B62lAADoB64pAADAAAB-B7LdB68jAAGqB6-VAACqB7AXAAGYB7CnAACUB7EZAACKB7GbAABKB7IlAADoB7KpAADAAAB-B7NjAAGqAAHyB7QjAAGqB7YdB7TJAAA0B7XVB7WXAAIEAADkAAAyB7cVB7bXAAIEAABGAAA4B73JB7oTB7hVAAICB7jjAAGqB7nlB7mXAAGUAAAGAAAKB7qdAAA0B70VB7tjAAGqB7vlAABOB7zXB7ynAACUAADqAABGB72jAAGqAAA4B8FTB8CdB77VAACqB79jAAGqB8BlB8AXAAFSAAAGAAAKB8EjAAGqAAHyB8TVB8IjAAGqB8SdB8RXB8QZB8NlAABOB8PnAACUAADqAACAAAA8AAHyAAAyB90LB8XjAAEWB9PTB80JB8bVAADMB8tRB8edAAA0B8gPAACiB8iXAAA8B8kZAADOB8mbAAC-B8olAADoB8qnAAHWB8spAADAAAB-B8vPAACiB8zlB8yXAAGUAAAGAAAKB9MdB83VAAHYB85PAACiB9HRB88XAAGYB8-ZAAIGB9AbAABKB9ClAADoB9EnAAHWB9GpAADAAAB-B9LlB9KXAAFSAAAGAAAKB9OPAACiAAHyB9ldB9SJAAA0B9UPAACiB9aRB9ZVB9YXAADuAADkAAAyB9kVB9jXB9iZB9flAAHaB9hnAAHWAADqAACAAAA8AAAyB9nPAACiB9zJB9yVB9rlAAHaB9xXB9uRAADuB9wnAAHWAADqAABGAAA4AAHyB_eRB-xPB-WJB-LTB96dAAA0B98VAAAyB9-jAAFiB-AZAACAB-ClAADoB-EXAAA8B-GbAAC-B-InAACWB-KpAADAAAB-B-NdAAA0B-PjAAFiB-VVB-SlAAAKB-UXAAAGAABGAAA4B-YlAADoB-qTB-pdB-cjAAFiB-eVAACyB-gZAACQB-iXAAGYB-kbAABKB-mnAACWB-opAADAAAB-AAAcB-sjAAFiB-wXB-vVAAAGAADeAADiB_JJB--TB-1XAAA8B-3lAADoB-9VB-6dAAA0B-8nAADmAAB4AABQB_AdAAA0B_IjB_DlAABMB_HVB_GXAAFGAAFSAAAiAAGGB_VTB_UdB_TjB_OXAABGB_QVAAA4B_SlAABMAABQAAGGAAAcB_djB_YlAABMB_cVB_bXAAFGAAFQAAAyAAGGCAKPB_1JB_qTB_jjAAFiB_plB_mVAAAyB_oXAAGUAAD2AABwB_sdAAA0B_ujAAFiB_0XB_zlB_yVAABqAAA4AABwAABGCABTCAAdB_5jAAFiB__lB_8VAABqB_-XAAFSAAD2AABwAAAcCADjAAFiCAJXCAIlCAHVAABqAADeAABwAAA8CAqJCAplCAYTCAPXAAGUCAXVCAWjCATdAAA0CAVnAADmAAB4AAD2AAAGCAadAAA0CAoVCAnjCAmZCAlXCAkbCAjnCAipAAB-AADEAAB4AABsAAF4AACEAAGGAAAiAADsCA2TCA1dCA0jCAvVAAA4CAzlCAyXAABGAAAGAAAKAAGGAAAcCBIdCBHVCBGjCBFZCBElCBDXCBCbCBBnCBApAAB-AADEAAB4AAC-AAA8AADsAACAAAGGAAAyAAAcCDNfCCIPCCHRCBOLAACiCBuJCBjTCBSdAACmCBUVAAAyCBWXAAA8CBYZAACACBalAAGkCBcbAAC-CBejAAGqCBgnAACUCBipAAEIAAB-CBldAACmCBnlAAGkCBpjAAGqCBtXCBsVAAAGAAA4AABGCBwlAAGkCCGdCCBTCB0VAACqCB2ZAACKCB4XAAGeCB6bAAEGCB8jAAGqCB-nAACUCCApAAEIAAB-CCFXCCEVAAAGAAAaAAC6AAGOAAASCCuJCCtRCCcLCCTTCCOjAAGqCCQVAADMCCSXAAA8AAAECCVjAAGqCCXdAAAcCCbVCCaXAADuAABGAAA4CCejAAGqCCmTCCjVCCilAAAUAAFwCClXAAA8AAAECCslCCpdAAGKCCrVAABOAAA4AAFwAAASCC-TCC7dCCyVAACqCC6RCC1jAAGqCC5XCC4lAAFSAAFwAAAEAAASCC9jAAGqAAHyCDMXCDLRCDKVCDDjAAGqCDJdCDGLAADuCDIlAABOAAFwAAHyAAAyAAASAAC6CENLCDuJCDRPAACiCDtRCDYTCDVXAAA8CDXVAADMAAAECDkjCDbdAADGCDhVCDeXAADuCDglAABaAAFSCDjlAABaAAIKCDodCDnlAAGKAAFwCDsXCDrVAADuAAA4AABGAAASCDwPAACiCEGTCD_dCD6VCD1jAAA4CD5RCD4XAADuAAH0AAASCD-XCD9lAAFSAAIKAAAECEFlCEEjCEDRAABaAAASAAHyAAGOCEMXCELRCEKVAADuAAAyAAASAAC6CGLRCFWJCExPCEeTCETXAAA8CEdlCEWVAAAKCEYdAAGKCEaZAACACEcnAADqAAFCAAFICEidCEhlAAGKAAFICEwXCElVAAAGCEvbCEoZAAFWCEujCEtlCEsnAADqAADKAAFIAAA4AAEuAAE0CFHXCE0TAAA8CE4dCE3lAAGKAAFICFGVCFFZCFEjCFDbCFClCFBnCFApAAB-AAEsAAB4AAFIAAEuAAGGAACEAAAiCFVjCFUVCFPTCFMdAAA4CFOlAAAUAAFICFTdCFSlAAEyAAFIAAE0AAAEAAEQCFuPCFjTCFidCFhlCFcVAAAKCFeXAAFSCFgnAADqAAFCAAFIAAAcCFtXCFmVAAAGCFsdCFrlCFqnAADqAAE-AAAaAAAcAAC6CF4TCF3dCF2jCFzVAAA4CF1XAABGAAAEAAGGAAAcCGKdCGJXCGIVCGHZCGGjCGFbCGElCGDnCGCpAAB-AAEsAAB4AAFIAAEAAAGGAACAAAAyAAC6AAAcAAASCJORCJNlCGwfCGRPAAGkCGTjAAGqCGhTCGaJCGXLAADsCGZXAAA8AAA6CGgdCGdVAABOCGfXAAFSAAA6AAHyCGpdCGkJAAGKCGoNCGnVAABOAAAyAAFiCGvNCGuXCGtVAABOAAA4AAA6AAFiCH6JCHPPCHCTCG1VAAAKCG3dAAGKCG5LAACiCG7XAAA8CHBNCG-ZAACACHAnAADqAAEiAAAqCHEdAAGKCHOXCHHVAAAGCHJLAACiCHNNCHMnAADqAADKAAAqAAE4CHfLCHWTCHTXAAA8CHVjAABaAAA6CHYdAAGKCHajAABaCHeXCHdVAADuAAA4AAA6CHnTCHiXAAA8CHmNCHlVAAAUAAE8AAAqCHpdAAGKCH5NCH4VCH3jCH2XCH1ZCH0bCHznCHypAAB-AACaAAB4AACcAACEAAE4AAGGAAAiAAAqCIUPCH9LAACiCIJTCIIdCIBXAAFSCIDVAAAKCIHNCIGnAADqAAEiAAAqAAAcCITXCIMVAAAGCISNCIRdCIQnAADqAAE-AAAcAAAqAAE2CIoTCIhdCIejCIZXAABGCIbVAAA4CIdLAABaAAE8CIgXAAFSAAA6CInNCImLCIljAABaAAHyAAAcAAA0CJENCIzLCIsjAABaCIydCIxXCIwVAADuAAAyAAA6AAHyCJDdCJCXCJBVCJAZCI_bCI-jCI9nCI8pAAB-AACaAAB4AAGGAAEwAACAAAAyAAE2AAAcCJMXCJLLCJKdCJJVAADuAAAyAAA0AAAqAAC6AAFKCK-NCKBfCJ-PCJpJCJUdAACmCJgTCJXLAACiCJZjAAGqCJflCJcVAAAyCJeXAAGoAAA6AAByCJijAAGqCJoXCJnlCJmVAABOAAA4AAByAAA6CJ1TCJ0dCJtjAAGqCJzlCJwVAABOCJyXAAFSAAA6AAByAAFYCJ9dCJ4jAAGqCJ8lCJ7VAABOAAFaAAByAAFYCKAjAAGqAAFcCK9LCKEPAACiCKgJCKfjCKOTCKJdAADGCKLVAADMCKNXAADQAAAGCKQdAADGCKeVCKdlCKcZCKbXCKabCKZnCKYpAAB-AACaAAEYAACcAAE4AAEKAAFKAAEMAAFcCKqTCKpdCKojCKlVAAA4CKnXAABGAAAGAAFcAAFYCK8dCK7VCK6jCK5ZCK4lCK3XCK2bCK1nCK0pAAB-AACaAAEYAAC-AAA8AAFKAACAAAFcAAAyAAFYAABuAAASCSrhCPKNCM_RCLElAADoCMSTCLtJCLcPCLJdAAA0CLLXAAA8CLbfCLOLAAAqCLQZAACACLSVAAAyCLUbAAC-CLWjAAFiCLYnAACWCLapAADAAAB-AABkCLeXAAA8CLiLCLhfAAAqAABkCLsVCLrjCLmdAAA0CLoZAAFqCLqbAAC-AAISAAG6AAAgCMNdCMCPCMBfCLyLAAAqCL0jAAFiCL2VAACyCL4ZAACQCL6XAAGYCL8bAABKCL-nAACWCMApAADAAAB-AABkCMGLCMFfAAAqAABkCMMjCMJXAABGCMLVAAA4AAAgAAG-CMRLCMQfAAAqAABkAAG0CMWLCMVfAAAqAABkCMqPCMhJCMadAAA0CMgXCMdjAAFGCMfVAAAGAAA4AAFSCMpXCMkjAAFGCModCMnVAAAGAAAuAAGcAAC2CM2JCM1fCM0jCMvXAAFGCMzVCMydAAA0AAFSAAAgAAG-AABkCM-fCM9jCM8VCM7XAAFGAAC2AAAsAAG-AABkCODPCNmJCNVTCNEdAAA0CNIfCNHLAAAqAAAkCNKjAAFiCNULCNNVAAAyCNTlCNQXAAGUCNSnAACWAAHMAABkAAAkCNXdAAA0CNbfCNaLAAAqAAAkCNlLCNejAAFiCNkXCNjVCNilAABqAABkAAA4AABGAAAkCOCLCNpfAAAqCN3TCN2dCNtVAACyCNvjAAFiCN1lCNyXAAFSCN0nAACWAAHMAABkAADcCOBdCN8VCN7lAABqAABkCOAXCN_jAAFiAAIIAAAQAADcAAAkCOLfCOIJCOHLAAAqAAAkCOKLAAAqAAAkCPJLCOsJCOZTCOYjCORXAAFsCOXVCOUdAAA0COWnAADmAAD0AAAGAAHECObdAAA0COrVCOqXCOpZCOolCOnbCOmjCOlnCOkpAAB-AACSAAD0AAHEAACoAABkAADwAAGaAADyCO2TCO1dCO0jCOxVAAA4COzXAABGAAAGAAHEAADcCPIdCPHVCPGZCPFXCPElCPDbCPCjCPBnCPApAAB-AACSAAD0AAHEAAC-AABkAAA8AACAAAAyAADcAAAkCQ4fCQ3LCQ2RCQDJCPsTCPjPCPSdAAAcCPUVAAAyCPWjAAGGCPYZAACACPalAADsCPcXAAA8CPebAAC-CPgnAAB4CPipAADEAAB-CPlXAAA8CPnlAADsCPrVCPqjAADeAAFwAAAECP4PCPvdAAAcCPxjAAGGCP3VCP0lAAAKCP2XAAAGAABGAAA4CP6lAADsCQCjCP9XAAD2CQBVCQAdAAAcAAFSAAAEAAFwCQdPCQGlAADsCQcdCQXTCQKVAAAiCQMjAAGGCQOZAACECQQXAAF4CQSbAABsCQUnAAB4CQWpAADEAAB-CQbXCQaVAAAGAAAaAAC6AAGOCQrTCQmdCQhXAAF4CQlVCQkjAAA4AAH0AAAECQqjCQplAABwAAGOAAHyCQ1XCQulAADsCQ0VCQzdCQyjAAD2AAFwAAGOAAAaAAC6AAASAAACCSqLCSpRCRyPCRdJCRKTCQ_VAAAyCRBXAAA8CRDZAACACRJlCRGdAAGKCRInAADqAAHMAABkCROdCRNlAAGKAABkCRcXCRRVAAAGCRbbCRUZAAFWCRajCRZlCRYnAADqAADKAABkAAA4AACoAAGaCRxdCRoTCRnlCRiVAAAKCRkXAAFSCRmnAADqAAHMAABkCRwXCRrVAAAGCRvlCRunAADqAAHgAAAaAAC6AAEqCSMJCSLlCR6TCR3XAAA8CR5VAAAUAAAECR8dAAGKCSKjCSJVCSIZCSHXCSGbCSFnCSEpAAB-AACSAAEeAACoAAGaAAECAAEEAAHGAABkCSodCSXTCSWjCSRVAAA4CSVlCSUXAABGAAAEAABkAAHGCSnVCSmXCSlZCSkjCSjbCSilCShnCSgpAAB-AACSAAEeAABkAAEAAAHGAACAAAC6AAAyAAEqAAASAAACCWNNCUYLCUXfCSyRCSxlAADsAAFKCTgPCTJJCS-TCS3jAAGGCS5VAAAyCS9lCS8XAAFQAAA6AAByCTAdAAAcCTCjAAGGCTIXCTHVCTGlAABQAAByAAA4AAA6CTVTCTUdCTNjAAGGCTTlCTQVAAAiCTSXAAFSAAA6AAByAAFYCTfdCTaVCTZlAABQAAFKCTeXCTdjAAGGAAFaAAAQAAFYCT6JCT5jCToTCTlVAADeCTnXAADiAAAGCTqdAAAcCT4VCT3lCT2ZCT1XCT0bCTznCTypAAB-AACaAAEYAACcAAE4AAEKAAFKAAEMAAFcCUETCUDdCUCjCT_VAAA4CUBXAABGAAAGAAFcAAFYCUWdCUVVCUUjCUTZCUSlCURXCUQbCUPnCUOpAAB-AACaAAEYAAC-AAA8AAFKAACAAAFcAAAyAAFYAABeCWMRCVNPCU0JCUlTCUklCUfVAAAKCUhXAAA8CUjnAADqAAEiAAFKCUpdCUolAAGKAAFKCUzlCUyXCUtVAAAGCUxbCUwnAADqAADKAACcAAE4AAFKCVATCU_lCU-dCU5VAAAKCU7XAAFSCU9nAADqAAEiAAEkAAFKCVMXCVLlCVEVAAAGCVKfCVJdCVInAADqAAHeAAEkAABeAAFKAAC2CVrJCVqlCVXTCVSXAAA8CVWjCVVVAAAUAAAgAAA6CVZdAAGKCVpfCVojCVnVCVmZCVlXCVkbCVjnCVipAAB-AACaAAD-AACcAAE4AAD4AAD6AAG4AABeAAFKCV3TCV2jCV1dCVwVAAA4CV0lCVzXAABGAAAgAAAsAAEkAAG4CWLdCWKfCWJVCWIjCWHXCWGZCWFbCWElCWDnCWCpAAB-AACaAAD-AAFKAAD8AACAAAC2AAG4AAAyAABeAAEkAAAkCWVLCWUfCWTRCWSlAADsAAFKAAASAABeAAACCs-RCk3lCfOXCX3TCWcJAAA8CWedAAFSCXSPCW7fCWiLAADsCWuNCWlhAADoCWrDCWoBAAHQCWqnAADqAAGwCWtnAADqAACYCWwnAADqCW6DCW5BCW0VAAAGCW4bCW3hAABeAAA0AABmAAGwAAG2CXHhCW-NAADoCXAnAADqCXGDCXFBCXELAAGmAAAcAACUAAG2CXJnAADqCXRDCXQBCXPLCXONAAACAAA0AAAcAACUAACYCXmNCXdfCXWLAADsCXYhAADoCXcDCXbBAAHQAACiAACkCXfhAADoCXlBCXkDCXjLAAACAAAcAACkAACmCX2DCXvLCXqfAADsCXuBCXthAAGmAAA0AACmCX1BCX0fCXzhAABeAAA0AAAcAACiAAAICaFPCY0fCX7LAADsCYVNCX-hAADoCYMDCYBBAAHQCYJJCYEdAAGKCYGVAAAGCYInAADqAADKCYLVAAAGAADMCYSdCYPJAAGKCYRnAADqAACYCYUVAAAGAACeCYlJCYYdAAGKCYaVAAAGCYehCYdnAADqAADKCYkBCYjDCYinAADqAADKAACeAAHYCYxDCYuBCYpVAAAGCYrnAADqCYthAABeAADmCYwVAAAGAADMCYzVAAAGAADUCZYhCY3NAADoCZHdCY6JAAGKCY8VAAAGCZGDCZDBCZALAAGmCZCnAADqAAE-CZFnAADqAACUAADUCZVBCZQDCZLLAAGmCZNVAAAGCZPnAADqAADKCZSVAAAGCZUnAADqAADKCZXVAAAGAACqCZ2dCZbJAAGKCZtBCZmDCZfVAAAGCZhnAADqCZlLCZkNAAACAADmAAE-CZoVAAAGCZsLCZrnAADqAACYAAFOCZxLCZwnAADqAACUCZ1DCZ0VAAAGAADMAABeCaADCZ9BCZ6VAAAGCZ8nAADqAADKCZ_VAAAGAACqCaEBCaDVAAAGAACeAABeCbnfCaILAADsCayNCaLhAADoCaPDCaOBAAHQAACiCahdCaSJAAGKCagBCafbCaenCadVCacZCabjCaapAAB-AACaAABoAACAAAAyAACYAACCAACiCaxJCawBCavnCauZCatVCasbCarjCaqpAAB-AACaAABoAACcAACeAACMAACYAACiAACkCbOJCa7hCa2dAAGKCa6BCa5DAABeAAAIAACiCa9dAAGKCbNBCbMDCbLnCbKZCbJVCbIbCbHjCbGpAAB-AACwAAFiAACuAACyAACQAACWAAAIAACiCbUhCbTDCbSBAABeAACiAAAICbmDCblBCbkdCbjnCbiZCbhVCbgbCbfjCbepAAB-AACwAAFiAACCAAAyAACAAACWAAA0AACiAAAICd_LCcUhCbrNAADoCcBJCbwBCbvDAAGmAAAICbydAAGKCcADCb_nCb-ZCb9VCb8bCb7jCb6pAAB-AACSAAGqAACoAACqAACKAACUAAAICcTDCcEBAAGmCcSdCcRbCcQnCcPVCcOZCcNjCcMpAAB-AACSAAGqAACAAAAyAACUAACCAACmAAAICdIdCcXJAAGKCc3NCcoBCcbDAAACCcnbCcmnCclVCckZCcjjCcipAAB-AACaAABoAACAAAAyAACYAACCCc2nCc1DCc0ZCczVCcybCcxjCcwpAAB-AACSAAGqAACCAAAyAACAAABeAACUCdHDCdGBCdFnCdEZCdDVCdCbCdBjCdApAAB-AACwAAFiAACCAAAyAACAAACWAAB0AAAICdsNCdbBCdMDAAACCdaJCdZnCdYZCdXVCdWbCdVjCdUpAAB-AACaAABoAACcAACeAACMAACYAACkCdrDCdqJCdpnCdoZCdnVCdmbCdljCdkpAAB-AACSAAGqAACoAACqAACKAACUAACmAABeCd-DCd9BCd8JCd7nCd6ZCd5VCd4bCd3jCd2pAAB-AACwAAFiAACuAACyAACQAACWAAA0AAB0AAAICeldCeCJAAGKCekBCeVNCeGhAADoCeUDCeTnCeSZCeRVCeQbCePjCeOpAAB-AACsAAGGAACCAAAyAACAAAB4AACgCejDCeinCehjCegZCefpCeeVCedbAAB-AACCAAAyAACsAACAAAGGAAB4AAAIAACiCfNBCe6NCephAADoCe5JCe4DCe3nCe2ZCe1VCe0bCezjCeypAAB-AACsAAGGAACIAAAiAACEAAB4AACgAAAcCfMDCfLJCfKhCfJnCfIZCfHVCfGbCfFjCfEpAAB-AACsAAGGAACIAAAiAACEAAB4AAAqAAAcAAAIAACiCiIPCgdhCfSNAADoCfwJCfffCfWLAADsCfYdAAGKCfcTCfbVAAAKAAAACfenAADqAAEoCfhdAAGKCflTCfkVAAAKAAAACfvBCfqDCfpnAADqAAEoCfuLCftnAADqAAEoAAE0AAGaCgCLCfzfAADsCf5DCf2BAAGmCf4nAADqAACUCgBTCf8nAADqCgAdCf_VAAAKAAAAAAG2AAC6CgWTCgFnAADqCgPDCgKBCgJVAAAKAAAACgOdCgNVAAAKAAAAAAGwCgVdCgUfCgTVAAAKAAAAAAFAAAG2CgcDCgbBCgaVAAAKAAAAAAC2AAC6ChFTCg4fCghLAADsCglJCgkVAAAKAAAACgzDCgsBCgpNAAHQCgrVAAAKAAAACgyjCgvnAADqCgxVAAAKAAAAAABACg3jCg2nAADqAACYAAA6Cg8JCg7VAAAKAAAACg-nAADqChEDChDBChCVAAAKAAAAAACUAACYCh3DChgfChJLAADsChXBChMNAAHQChSdChPJAAGKChRVAAAKAAAAChWjChVnAADqAAEoAABAChfJChadAAGKCheNChdnAADqAAEoAAHoAAC2ChsBChndChkJAAGKChmVAAAKAAAAChrjChqnAADqAAEoAABACh2dChvJAAGKCh1LCh0NChznAADqAACUAAHuAAC2AAGaCiHdCh6JAAGKCiGNCiBLCh-fAADsCiAnAADqAACYCiFjCiEnAADqAACYAAA6AAC6AAE4CkKTCjRLCiMfAADsCighCiPNAADoCifDCiSBAAGmCiWJCiVVAAAUAAAACienCidjCicdCibVAAA4AAAAAACmAABAAACUAAAICjCDCi1BCisJCilNAAACCirjCiodAAEyCiqVAAAUAAAAAABACiuNAAACCi0jCizdCiyVAAA4AAAAAAA0AABACjBjCjAnCi7dCi6VAAA4AAAACi_JCi-VAAAUAAAAAACmAACUAABACjQjCjPnCjIdCjHVAAA4AAAACjONCjNJCjMVAAAUAAAAAACkAAAIAACYAAA6CjtNCjUhAADoCjsBCjjDCjYfAAHQCjcJCjbVAAAUAAAACjijCjhdCjgVAAA4AAAAAAAcAABACjrjCjqVCjndAAA4CjpJAAAUAACkAAAAAAA6AACiCkJDCkIBCj3JCj2jCjzdAAEyCj1VAAAUAAAAAABACkBfCj6hAABeCkAjCj_dCj-VAAA4AAAAAAA0AABACkHjCkGdCkFVAAA4AAAAAAAcAABAAACiAAAICk2JCkNdAAGKCklhCkafCkZjCkSLAABwCkUNAABMCkYBCkXDAABeAAAIAACiAABACkkLCkjBCkijCkfNAABMCkhDAAGmAAAIAABAAAGaAAE6Ck1DCk0NCkvfCkujCkrLAABwCktBAAHQAACiAABACkzBCkyLAAACAAE6AAGaAAHwAAE4AAEmCp5hCngfCl5LCk8NAAAqClSXClDJClATAAA8ClCjAAD2AABIClHPClGjAAD2AABIClRDClQdClLTAAF4ClPVClOnAAFuAAFUAAAmAAGSAAAIClmDClljClWPAAGGClgTClbJClaVAADeAAAAClfdCleVAAA4AAAAAAGSClkJCljdAAAcAAFSAAEmAABAClwJClvPClsTClrVAAAyAAAACludAAAcAAFSAAAICl4TCl3dCl2PCl1VAAAiAAAAAAAIAAGOAAC6CmnJCmMPCmBTCl-XAAA8CmAZAACAAAGyCmLjCmENAAFiCmGdAAHyCmKXCmJVAAAGAAAmAAFSAABICmYXCmTNCmQTAAA8CmSjAAFGAABICmXBCmWDAABeAAAIAACiCmmBCmjNCmcdAAA0CmiTCmhVCmgnAADmAAFUAAAAAAFSCmlDAABeAAAIAACiCnJPCmsNCmrjAAFiAABICm8DCmvBAABeCm3TCm2dCm1VCm0jAAA4AABIAAAmAAG0Cm7XCm6VAAAGAAAmAAC2CnIdCnDTCnCVCnBjAAA4AABIAAAmCnHVCnGXAAAGAAC6AAAaAAGOCnfBCncNCnTXCnSdCnPTAAGYCnRjAAFGAABIAAGSCnbTCnadCnZVCnYjAAA4AABAAAAAAAGSAAEmCneDAABeAAAIAACiCp4BCozPCnmNCnljAAFiAABICoODCn7XCn0JCnrTAAA8CnzjCnuLAACOCnwdAAB8CnyVAAAGAAAmAABICn4LCn3jAACOAABICn6VAAAGAAAmCoNjCn-LAAG4CoGTCoFVCoCJAAAyCoEdAAA4AAAcAAAACoMnCoLJCoKdAADYAAFSAAFQAAFUAABAComJCobXCoSTAAA8CoaLCoZnCoWdAADYCoYVAAAGAAAmAAFUAAFIColLCogTCofZAACAAAGyCokdCojjAAHyAABAAAFSAAFICouTCotdCosjCorVAAA4AAAmAABIAAGOCoyXCoxVAAAGAAAaAAC6Cp3LCpUJCo_XCo4TAAA8Co-jCo7DAACOCo9NAAFGAAAIAABICpJDCpGTCpFVCpEjAAGuAABAAAAACpIdAAEkAAFSCpTNCpQTCpPVCpOnAADmAAFUAAAACpSdAAA0AAFSAAAICpmNCpdXCpcdCpZTAAGYCpbjAAFGAABIAAGSCplTCpkdCpjVCpijAAA4AABAAAAAAAGSAAEmCp2DCpxTCpwdCprXAAH6CpvVCpujAAA4AABAAAAAAAGSCp1XCp0jAACOAABIAAEmAAAIAAFEAABkCs9DCroBCq_PCqcXCqPfCqOjCqBLAAD2CqDNAACGCqLJCqGTAAA8CqIdAAB8CqKVAAAGAAAmCqNVAAAGAAAmAABICqZJCqSTAAA8CqYnCqVdAADYCqXVAAAGAAAmAAFUCqbVAAAGAAAmCq-jCqrTCqqVCqhdAAA4CqjJAAAyCqpNCqmfAAHGCqoLAAACAAAcAAA0AAAACq9nCq0fCqvNAAEeCqzJCqydAADYAAFSAAGUCq4JCq3dAADYAAFSCq8LCq7NAAACAAGUAAFQAAFUAABACrnNCrkfCrRXCrIJCrFTAAA8CrHjAACGAABICrQdCrLTAAH-CrPVCrOnAAHKAAFUAAAmAAGSCrbJCrUdAAEqCraTCrZVCrYnAAHgAAFUAAAAAAFSCrjTCridCrhVCrgjAAA4AABAAAAAAAGSAAEmCrmLAAACAAFEAAHiCsYLCsXfCryPCrvXCrujAAD2AABICrxjAAGGAABACsEJCr7XCr2TAAA8Cr6NCr5jAAD2AABIAAHiCsBTCsAVCr_jAADeAABAAAAACsDdAAAcAAFSCsOTCsNdCsMjCsJXAABGCsLVAAA4AAAAAABIAAGSCsWXCsVNCsUnCsTVAAFuAAAmAAFUAAHiAAEmAABkCs8PCsrJCseTCsdVAAAyAAAmCsidCshjAAHyAABICsqNCspfCsoXCsnVAAAGAAAmAAFSAABkAAHSCszTCsyjCsxdCswVAAA4AAAmAAG0AABICs7NCs6fCs5XCs4VAAAGAAAmAAC2AABkAAHSAACiAAFKC4yPCzxNCv2fCuXJCtWhCtFLAAAqCtHjAAFiCtJnAACWCtVlCtOTCtNXAAGUAABACtQdAAA0CtUXCtTVAABqAAA4AABAAABICt6DCtnLCtajAAGGCtcnAAB4CtmlCthTCtgXAAFQAABACtjdAAAcCtlVAABQAAA4AABICt5BCtqnAAEeCtsjAAHGCt4lCtxTCtwXAAHUAABACtzdAAEqCt3XCt2VAAIMAAA4AABAAABIAAAkCuWjCuDTCt-LAAGGCuAVAAAyCuCXAADkAAAACuFdAAHyCuVVCuILAAGGCuUXCuTbCuSlCuRpCuQZCuPnAAB-AACYAACMAACaAAFKAACcAAE4AACeAABoCvDTCuqjCubhAAFiCuhDCueLAAGGCugBAAHGAAAkCupdCukVAAA4CuolCunXAABGAAAAAAAmAAFYCvCdCu1hCuuVAACyCuwLAAAqCu0XCuzlAAFSAAAmAAAACvBDCu8VCu5LAAAiCu7BAAEEAAAkCvAXCu_lAAFSAAAmAAAAAABoAAFgCv1VCvSLCvHhAAAqCvPDCvKjAAGGCvOXCvNlAABQAABIAAA8CvRjAAGGAABoCv0BCvnjCvWDAAHGCvYhAAFiCvmdCvlZCvknCvjXCvibCvhlCvgpAAB-AACaAAFKAAC-AAA8AACYAAF6AAFYCvzdCvsDCvrlAAIMAABICvyhCvxXCvwlAABqAABIAAA8AABoAAFgAAAkAAFeCyoLCwrhCwMJCwJBCv8jAAFiCv-nAACWCwIlCwDTCwCXAAGUAABACwFdAAA0CwHVAABqAAA4AABICwLnAACWAACUCwgBCwZTCwQjAAFiCwYdCwTVAACyCwXXCwWlAAFSAAAmAAAAAAFgCwfVCwcjAAFiCwelAABqAABIAAFeCwkTCwjjAAFiAAGqCwqdCwpVCwonAACWAACUAAFeAADcCxpDCwuBAAACCxATCw_jCw2dCwzVAAA4Cw1XAABGAAAACw-lCw9JCw6XAADkCw8VAAAyAAAAAADcAABkAAGqCxWdCxFJCxEnAADYAACUCxVVCxUZCxTnCxSjCxRXCxQbCxPlCxOpAAB-AACSAABkAAC-AAA8AAGqAACUAAF6AAFeCxoJCxnXCxmlCxlnCxkZCxjVCxibCxhjCxgpAAB-AACSAAGqAACoAACqAACKAACUAABkAAGaAADcCynlCx-TCx9jCx0dCxvXAABGCxznCxyVAAA4AAAAAACYCx8JCx7nCx4XAADkCx6ZAACAAAGyAACYAAFYAABoCyUdCyDJCyCnAADYAACYCyTXCySBCyRZCyQnCyPVCyObCyNjCyMpAAB-AACaAABoAAC-AAFeAACYAAF6AABeAAA8CymXCylBCykJCyjnCyiZCyhVCygbCyfjCyepAAB-AACaAABoAACcAACeAACMAACYAAFYAABeAAE4AAFKCzwjCzBTCyshAAFiCzAnCy1dCywVAAA4Cy0lCyzXAABGAAAAAAAmCy_BCy-JCy5VAAAyCy9DCy8XAADkAAAAAABuAAAcAAAkAAF0CzZJCzEdAAHyCzYBCzXnCzIhAACWCzWDCzVVCzUXCzTZCzSbCzRlCzQpAAB-AADEAADsAABsAAF2AAF4AAFyAABuAAF0AAAkCzvBCzuVCzdhAAFiCztDCzsdCzrZCzqnCzpXCzobCznlCzmpAAB-AADEAADsAAC-AAA8AAF0AAF6AAAcAABuAAFeAAAkAAGIC4xDC26hC15LC00JC0FfCz4jAAGGCz6nAAB4C0ElCz_TCz-XAAFQAABAC0BdAAAcC0DVAABQAAA4AABIC0XBC0InAAD-C0KjAAG4C0WlC0PTC0OXAAHcAABAC0RdAAEkC0VXC0UVAAIQAAA4AABAAABIC0znC0adAADYC0kTC0dVAAAyC0jlC0iXC0hjAADkAAGqAAAAAAAmC0yjC0xVC0wXC0vZC0ubC0tlC0spAAB-AACSAABkAACoAACKAAGaAACqAAGqAACUC1WTC1DjC04fAAGGC06BAAG4C1CdC09VAAA4C1BlC1AXAABGAAAAAAAmAADcC1VdC1MfC1HVAAAiC1LXC1KlAAFSAAAmAAAAC1UBC1PVAAD6C1TXC1SlAAFSAAAmAAAAAAGqAAFgC14VC1ffC1ajAAGGC1eXC1dlAABQAABIAAA8C1nBC1ijAAG4C1mXC1llAAIQAABIAAA8C13dC12ZC11nC10jC1zXC1ybC1xlC1wpAAB-AACSAABkAAC-AAA8AAGqAACUAAF6AADcAAFeC2BfC1-JC19BAABeAAAkC2ABAABeAAAkC25BC24jC2VTC2MdC2LnC2IVAAA4C2KXAABGAAAAAAF0C2UJC2TnC2QVAAAyC2SXAADkAAAAAAF0AAAcC2nJC2YdAAHyC2mnC2lVC2kXC2jZC2ibC2hlC2gpAAB-AADEAADsAABsAAF2AAF4AAFyAAF0C23VC22dC21ZC20nC2zXC2ybC2xlC2wpAAB-AADEAADsAAC-AAA8AAF0AAF6AAAcAAFeAAGIAAAkC4wjC3jTC3QfC2_LAAGGC3PnC3GdC3DVAAA4C3FXAABGAAAAC3OJC3JVAAAyC3NBC3MXAADkAAAAAAAkAAA0AAHAC3iBC3ZdC3YnC3VVAAA4C3XXAABGAAAAAAHAC3hJC3gnC3dVAAAyC3fXAADkAAAAAAHAAAA0AABUC4NJC3mdAAHyC36LC3pfAAGGC35BC34nC33XC32VC31ZC30bC3zlC3ypAAB-AADAAADoAABKAAHCAAHIAAGYAAHAAABUC4MBC4LfC4KnC4JXC4IVC4HZC4GbC4FlC4EpAAB-AADAAADoAABKAAHCAAHIAAGYAAHAAAAqAAAkC4rBC4qdC4pVC4onC4nZC4eLC4VfAAB4C4dXC4cbC4blC4apAAB-AADAAADoAAC-AAA8C4mlC4lpC4kXC4jbAAB-AAC-AAA8AADAAADoAAF6AAHAAAFeAAA0C4vLC4ufAAGGAABUAAAkAAIOAAASAAAW"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_000 : witnesses000.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses000.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_001 : witnesses001.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses001.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_002 : witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_003 : witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_005 : witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_003
#print axioms checked_004
#print axioms checked_005

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_006 : witnesses006.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses006.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_007 : witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_008 : witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_006
#print axioms checked_007
#print axioms checked_008

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_009 : witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_010 : witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_011 : witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_009
#print axioms checked_010
#print axioms checked_011

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_012 : witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_013 : witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_014 : witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_012
#print axioms checked_013
#print axioms checked_014

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_015 : witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_016 : witnesses016.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses016.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_017 : witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_015
#print axioms checked_016
#print axioms checked_017

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_018 : witnesses018.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses018.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_019 : witnesses019.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses019.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_020 : witnesses020.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses020.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_018
#print axioms checked_019
#print axioms checked_020

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_021 : witnesses021.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses021.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_022 : witnesses022.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses022.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_023 : witnesses023.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses023.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_021
#print axioms checked_022
#print axioms checked_023

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_024 : witnesses024.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses024.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_025 : witnesses025.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses025.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_026 : witnesses026.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses026.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_024
#print axioms checked_025
#print axioms checked_026

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_027 : witnesses027.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses027.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_028 : witnesses028.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses028.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_029 : witnesses029.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses029.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_027
#print axioms checked_028
#print axioms checked_029

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_030 : witnesses030.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses030.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_031 : witnesses031.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses031.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_032 : witnesses032.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses032.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_030
#print axioms checked_031
#print axioms checked_032

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_033 : witnesses033.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses033.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_034 : witnesses034.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses034.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_033
#print axioms checked_034

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207

open Topology HomologyRowCertificate
open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem support_exact :
    cert.blockers.map FirstCoverCocycleBlocker.support = fixedMasks := by
  decide +kernel

theorem denies_at_original_order (actual : StrictOrder 11 rows) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder actual) := by
  have identified : actual = originalOrder := Subsingleton.elim _ _
  subst actual
  apply R865FirstLossMixedThreeRoofPilot.original_denial_of_monochromatic_clause originalOrder cert
    (by decide +kernel)
  · simpa only [cert, List.toList_toArray] using all_fixed_blockers
  · have same : maskClauses cert.facets.length fixedMasks =
          cert.blockers.map (PackedFirstMixedCocycleCertificate.supportedFacets cert.facets.length) := by
      rw [← support_exact]
      simp only [maskClauses, Array.map_map, Function.comp_def] <;> rfl
    exact same ▸ MaskForcesClause.empty_colour_forces forces_000000

#print axioms support_exact
#print axioms denies_at_original_order

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03207
