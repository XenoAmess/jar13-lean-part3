module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel06695MaskWindow011

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [896, 1408, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 552, 560, 580, 584, 592, 1026, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[68, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [40, 80, 528, 544, 1040, 1056], [129], [130], [132], [136], [258], [257]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24588, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540684, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨546836, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨6168, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30930, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨547026, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨805074, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12308, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨541056, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨165, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨396, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨6912, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨264596, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24960, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨264960, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49556, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49920, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨288788, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨31360, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7712, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50720, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3360, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨792, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨3461, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24902, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540998, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9221, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨3395, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨541701, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨199683, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590016, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨590420, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨7185, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602688, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2114304, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3857, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨264216, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590156, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2113560, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49176, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24745, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨561, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨25240, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3081, ⟨[(0,7), (3,7), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589925, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨541336, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3640, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557076, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨544788, ⟨[(2,6), (3,6), (2,7), (4,7), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨623168, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24778, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9376, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨557696, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557605, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3178, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨199776, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨589830, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨135936, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545317, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨289809, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787072, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨265233, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50193, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2114577, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196928, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨176140, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41542, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨660, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨655372, ⟨[(2,7), (3,7), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨594, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557836, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨200722, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12837, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6482, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨196618, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨330, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨13068, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨7282, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656148, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197208, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨176421, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540965, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201280, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655653, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6730, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨289408, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786452, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9873, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨200273, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨197394, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨265760, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2115104, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨200242, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨177440, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨692608, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17696, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9318, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨599136, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨10566, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨600384, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17417, ⟨[(0,7), (3,7), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081368, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145752, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5137, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114712, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33809, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328256, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2163264, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3594240, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17976, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5664, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34336, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114122, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327698, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162706, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43776, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨135192, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨31302, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨547398, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5432, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34104, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨805413, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5234, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328024, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2163032, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114432, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨332896, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨5300, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨547456, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589987, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨327892, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606499, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨541798, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196713, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨558085, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨41137, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327793, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11028, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1573652, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2621460, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6697, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1708052, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573248, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49705, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41600, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328227, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333098, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨5897, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328458, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9609, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨333129, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨542260, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨9780, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨332803, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨135754, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081930, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5699, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541460, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1058080, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨47116, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5765, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49457, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196899, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨787212, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2622220, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1572876, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114898, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2106124, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2163466, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1057801, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114316, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨26385, ⟨[(2,6), (3,6), (0,7), (4,7), (3,8), (4,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12928, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10624, ⟨[(2,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114217, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196812, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨329932, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨329738, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨42761, ⟨[(2,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨265396, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3244, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨43032, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082112, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328326, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196998, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557266, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558240, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨541856, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557233, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540841, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨34569, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨288945, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨159921, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨546993, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9411, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨200916, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199846, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨199877, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1056937, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨18193, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1573033, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨136201, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨136364, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨332997, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332966, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨10904, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24869, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨330048, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨354310, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨330019, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2171212, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨557464, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393240, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105752, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602456, ⟨[(3,7), (4,7), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602130, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12696, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393521, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34437, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2163334, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17580, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨600355, ⟨[(0,7), (1,7), (0,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨622705, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2687089, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606528, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨602225, ⟨[(0,7), (4,7), (0,8), (1,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1638691, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨622610, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1451025, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2106385, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1058115, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25923, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨664899, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨795665, ⟨[(0,7), (4,7), (0,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨599043, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2162900, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17797, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114502, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33972, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨264745, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6548, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35220, ⟨[(2,7), (4,7), (2,8), (3,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨135721, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330118, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201350, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606218, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨43561, ⟨[(2,6), (4,6), (0,7), (3,7), (0,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨289317, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1122310, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨201251, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41509, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606313, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10252, ⟨[(2,7), (3,7), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2106482, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42098, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨795762, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨664864, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨606808, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1147456, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590482, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨558380, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9)], [132]⟩⟩,
  .edge ⟨9516, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨2170886, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨49490, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590218, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1122900, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [132]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BnwJApJHALyTAAFRAAAwAGlVACgBAAJLAABWAAhFAAanAANdAAACAAVhAAQDAAB0AASPAACKAAUbAAA4AAAeAAXbAAA4AAZPAACKAAAeAAcbAAA4AAePAACKAAgdAADOAAAUABrhABADAAlNAACOAAnXAABaAApdAADOAAxbAAsnAAHcAAupAADmAAwPAAC0AAAUAA_PAA0ZAADUAA2fAADYAA4lAADoAA6pAADmAA8jAACaAA-rAADqAADeAAAeABCdAADOABmNABFXAABaABVPABIbAAC0ABKfAADYABMjAACkABOlAADaABQpAADWABSZAADUABUrAADcAADeABXpAADWABZjAACkABlnABkbABdZAABGABffAABmABhlAADaABjrAADcAADeAAAeAAAUABqbABpPAAC0AAASAAA0AB9bABuPAAC0ABwXAABaABydAADOAB4NAB1DAACOAB3pAAFYAAHiAB8nAB7pAAFYAAEAAAAUAB_dAADOACRDACCNAACOACEXAABaACQPACPnACIfAABsACOjACLZAADUACNlAAB8AAGmAACEAADMAAAeACTXAABaACfNACePACXZAADUACZfAADYACdlACcnAAB8AAB0AAGoAAAeAAA0AE-LADnPACkFAACKACmdAADgADINAC7hACqDAACOACsXAABgACufAADkACwZAADiACylAADaAC0pAADWAC2bAABqAC4jAACkAC6rAADcAADeAC9DAACOAC_XAABgADBbAABqADDfAADkADHlADGnAAB8AAB0AAGoADKXAABgADchADZDADOfAADkADQZAADiADSlAADoADUpAADmADWjAACaADYrAADqAADeADbbAABqAAA0ADebAABqADmDADlnADifAABsADklAAB8AAGmAADMAAA0AENNAD2hADrDAACOADtdAADgAD1nADwFAABCADyXAABgAD0bAADIAAAeAAAUAD4XAABgAD6dAADgAD8DAACOAECFAEBnAEAbAAE2AAAeAAAUAEMbAELnAEKjAEHZAADiAEJlAAGwAAHuAAF4AAAUAAAeAEPdAADgAERXAABgAEthAEmDAElnAEWFAAB0AEYZAADiAEafAADkAEkbAEdjAACaAEfpAADmAEhlAADoAEjrAADqAADeAAAeAAAUAEsFAErnAEqbAAE2AAAeAAAUAAASAE9nAEyFAExbAAE2AAAeAE8DAE7jAE2ZAADiAE6bAE5lAAGwAAGmAAAeAACEAAASAAAUAFshAFZFAFGnAFDNAABCAFFDAAB0AAAGAFIPAACKAFUDAFLNAACOAFPbAFOpAADmAAEiAFTdAFSpAADmAAEiAAAUAFYNAFXpAADWAAEiAAAGAFjDAFcNAACOAFiPAFfnAAIOAFhjAACaAACsAAAWAFrNAFqPAFnnAABAAFpjAACkAACsAAAWAAAGAGEFAF9nAFwdAAACAFyPAACKAF0jAACMAF8NAF7bAF4XAAIAAF6DAACOAAFKAAAeAACEAF_PAACKAGDDAGCNAACOAABAAAEIAGkPAGfnAGWbAGJdAABYAGLfAABsAGNXAAGiAGTNAGQDAACOAGSlAAB8AAGqAGVlAAB8AAGmAGcDAGZNAACOAGbdAABeAAGkAGedAABeAAGkAGjDAGiNAACOAABcAAB0AAAWAJXhAHeNAG3nAGqFAABCAGsDAACOAGuPAABAAG0LAGxBAABWAGzdAAIKAAHgAG2dAAIKAADEAHLPAG6FAACKAG8DAACOAHELAG_BAABWAHDbAHCfAAEmAAESAAA4AHIbAHHdAABYAADEAHKjAACkAAIIAHVLAHOBAABWAHQDAACOAHUdAHTpAADWAAEiAAAUAHddAHcbAHZDAACOAHbfAABSAAF8AABqAAAUAIiDAHtnAHiFAAB0AHkPAAIOAHqLAHnBAABWAHpdAAHyAAHgAHsdAAHyAADEAIDPAH6bAHxFAACKAHzXAAGiAH5LAH2BAABWAH4dAABYAAA8AAAuAIALAH9BAABWAH_FAACKAAA4AICjAACaAAIIAIZLAIGBAABWAIQFAILbAIKpAADmAAEiAIPdAIOpAADmAAEiAAAUAIYdAIXXAIUlAABMAIWfAABSAAESAAAyAAAUAIhdAIgbAIdFAAAAAIffAABSAAF8AABqAAAUAJGFAI3bAImPAACKAIwnAIpdAAAAAIrXAAIAAIvLAIuBAABWAAA6AAAuAIyXAAIAAI2LAI1BAABWAAA6AAAuAI9nAI6dAAACAI8PAACKAAAeAJDLAJABAABWAJCPAACKAAGMAJFPAACKAABqAJWPAJRbAJKdAABYAJQLAJNBAABWAJPXAAGiAAA6AADEAJVBAJULAABWAADGAAA4AAASAKFFAJsnAJbdAAACAJdPAACKAJrbAJgXAAIAAJqLAJjjAACMAJlBAABWAJpNAJoDAACOAAA-AACEAAAuAAAeAJybAJvPAACKAJxdAAAAAAAUAKALAJ9NAJ2PAACKAJ8dAJ5BAABWAJ7DAACOAAHcAAAUAJ_PAACKAABAAKENAKDPAACKAABqAADIAKxPAKebAKJdAABYAKdLAKMBAABWAKcnAKPXAAGiAKZNAKSfAABsAKUZAAFeAKWlAAB8AKYDAACOAAE4AKblAAB8AAGmAAA8AADEAKiLAKhBAABWAAA4AKqNAKlDAACOAKpnAKodAABeAADEAAB0AKwnAKvDAKudAABeAADEAADGAADIALRLAK0BAABWALEDAK3NAACOALDXALCdAK7fAABSALBnAK-ZAAAIALAlAABMAAGeAABAAAHgAAAyALQNALPXALOnALNbALKZAAAIALMlAABMAAE4AAA4AAB0AAAyAAASALjDALUNAACOALinALhXALgbALfdALafAABSALcZAAAIALelAABMAAECAADEAABqAAAuAABAALxBALwbALvnALuXALtjALqZAAAIALslAABMAAGgAAF4AAAuAAB0AABqAAAWAZCRAP1FAL2PAAAYANinAMfhAL6DAAB0AMMVAMDBAL-dAAACAMAbAAA4AMCfAABiAAEmAMFNAABOAMLLAMIbAAISAMKfAABiAAEmAAAGAMONAABOAMaZAMRdAAACAMTbAAAQAMZLAMWjAACMAMYfAABiAAEmAABqAMeLAMdBAACYAAE-AADiAM9VAMoBAMjdAAACAMlbAAA4AMnZAADUAAFeAM2bAMrLAAISAMtdAAAAAMvZAAAQAMxlAACyAM1NAM0DAACcAAEoAADaAM8ZAM5dAAACAM7fAABiAAEmAAFeAM_dAAACANdLANCjAACMANQbANFXAAIAANLNANIBAACYANKDAACcAAA-ANNpAAFQANPZAAAQAACqANYNANVXANUZAAAIAAFeANXfAABiAAEmANcZANbfAABiAAEmAACqANhZANgfAABiAAAsAADiAOgVAODbANmBAAA4ANoLAAISAN-hAN1DANsNAACcANuXAAIAANwpAADmANyZAAAQAN0dAAAAAAEGAN9NAN4XAAIAAN6rAAD-AN8lAAD8AAB8AAAGAOCNAOBDAACcAAEIAABAAOfZAOGBAADUAOWhAONDAOKNAACcAOMlAADoAAB8AOVfAOQLAAD0AOUNAOTlAAD8AAB8AAAGAABsAOefAOZLAAD0AOdNAOcDAACcAAEIAABAAABsAAFeAPUhAPHbAO0DAOlNAACcAOnXAAIAAOxLAOqjAACaAOsdAAAAAOupAADmAOwZAAAQAAEGAOzZAAAQAAAqAPALAO5NAO4lAAD8AAB8AO7ZAAAQAO9dAAAAAO_XAAIAAAEGAPGfAPDXAAFyAPFZAAAQAAAqAABsAPTLAPSlAPLNAAD8APNDAADoAPRfAPQBAACYAAGMAABsAAB8AABqAPsLAPrNAPebAPZXAAIAAPbdAAAAAPdZAAAQAAEGAPqfAPhdAABSAPpZAPolAPlBAACYAPnDAACcAAHcAAB8AAFeAABsAABAAP0fAPzbAPwXAAFyAPyZAAAQAAAqAABqAABsAVdVAR0BAP5LAACYARHhAQYDAP9NAACcAP_ZAADUAQBdAADOAQJbAQEXAABaAQGnAAHcAQIPAAEwAAEGAQLXAABaAQXPAQOfAADYAQQpAADmAQSjAACaAQUlAADoAQWrAADqAADeAAAoAQwbAQbPAAEwAQdXAABaAQvNAQgdAADOAQiZAADUAQkpAAEAAQmlAAD8AQunAQprAAD-AQrfAADYAQtjAACEAADeAAB8AAASAQyZAADUAQ0dAADOARENARDPAQ4lAAD8AQ6pAAEAAQ8fAADYAQ-XAABaARAjAACEARCrAAD-AADeAAFeARGXAABaAADwARbbARKPAAEwARUNARNDAACcARTlARQXAABMARSrAAHSAAG-AAF2ARWfAADYARanARZlAAHaAADaAABAARdZAADUARzPARgfAADYARsNARjDAACcARldAADOARnXAABaARrpARqnAAEiAAB0AAH4ARynARvdAAAUARxpAAEiAAIMAABGAAFeAT-LATLhASaNAR5DAACcASPPAR8nAABAAR-bAABqASAXAAAuASCZAAD0ASEdAADEASGpAAEAASIjAACEASKfAAD2ASMlAAD8ASOrAAD-AADeASRXAAAuASTZAAD0ASVdAADEASZbASYnAADIAAEGAAAoAS0PASdbAABqASxDASgnAAIYASiZAAD0ASklAADoASmdAADEASopAADmASqXAAAuASsfAAD2ASujAACaASwrAADqAADeASzfAAD2AACIATKDAS3ZAAD0AS5fAAD2AS7lAADoATJbATInAS_dAADEATBpAADmATDjAACaATFXAAAuATHrAADqAADeAABsAAEmAAASATjPATObAABqATQfAAD2ATcNATTDAACcATVdAADEATXXAAAuATbpATanAAEiAAB0AAH4ATinATfdAAAUAThpAAEiAAIMAABmATzNATmDAACcATwbATpfAAD2ATvnATsZAAD0ATujAAIIAAHwAABsATyZAAD0AAFeAT1fAAD2AT9nAT8bAT5ZAAD0AT7jAAIIAACqAAEmAABAAU0hAUbDAUaPAUDnAAIYAUFNAACcAUNbAUIXAAFgAUKdAAAeAUMZAAG4AAB4AUZZAUQjAACSAUYfAUTXAAAIAUVdAABSAUXlAADoAAD4AABuAACUAAAWAUzNAUyPAUfnAABAAUnbAUiXAAFgAUkdAAAeAUmZAAG4AAB4AUxfAUqlAAD8AUsdAABSAUwZAUvXAAAIAAD4AAB4AABuAAAWAAAGAVcPAVPbAVINAU5dAAAeAU7ZAAG4AVHnAU-fAAGuAVADAACcAVGlAVDXAABMAVFjAAGwAAH6AAEoAAB4AVOnAVLfAAGuAVNrAAGyAADcAABcAVXNAVSDAACcAVWnAVVfAAGuAAH8AAB0AVbnAVafAAGuAAH8AABcAAAWAXfhAWaLAVhBAACYAV7DAVuPAVlnAAIYAVnNAACcAVtbAVqXAAFgAVsdAAAeAAA8AAA4AV6fAVxNAACcAV5ZAV0jAACSAV2nAAHOAV4lAADoAAB8AAFGAAG8AWLPAWGNAV_nAABAAWFbAWCXAAFgAWEdAAAeAAA8AAA4AWKbAWJZAAG4AAE-AAA4AWZNAWYfAWPlAAD8AWXZAWSdAABSAWWbAWVnAAG0AAA8AAA4AAFGAAG8AAASAXIPAWtDAWenAAIYAWsZAWhNAACcAWrfAWkXAAAIAWmjAACSAWodAABSAWqrAADqAAC8AADkAADiAXBNAWwnAABAAXAfAW5XAW0bAAFgAW2lAABMAW4ZAAAIAADiAW7dAABSAW_ZAW-lAAD8AAC6AAAqAADkAXHbAXEdAAAeAXGZAAG4AADiAADGAXefAXTDAXSZAXNNAACcAXPlAADoAXRnAAHOAAB8AADiAXdNAXcZAXXlAAD8AXZdAABSAXbXAAAIAAC6AADiAAASAADkAYNPAYALAXjBAACYAX_bAX8nAXndAAAUAXpZAAG4AX1NAXsfAAGuAXuXAAFgAXwDAACcAX0jAXzlAAGwAAE4AAA-AX3fAAGuAX7lAX6pAAEiAAIMAADaAX-dAAAeAAA8AAA4AYMfAYLZAYEbAAG4AYGnAAGuAYKDAYJNAACcAADIAAB0AADiAADkAYpLAYQBAACYAYcDAYbfAYUNAACcAYaZAYXXAAAIAYZjAADuAAGSAAFGAAG8AYoNAYnbAYmfAYlZAYiXAAAIAYkjAADuAAA-AAFGAAG8AAA4AAASAZBfAY2DAY1ZAYuNAACcAYwXAAAIAY0lAYzjAADuAAByAAC6AADiAZAZAY_NAY-lAY7XAAAIAY9jAADuAAGQAAF2AAASAADiAADkAgkdAaxFAZGnAAACAZIbAAAAAauPAZ1VAZMBAADOAZghAZZXAZQLAAFwAZSlAABMAZYjAZVDAACaAZXNAAFmAAAGAAFkAZdjAZcZAADuAAAaAZffAABSAADsAZsNAZjLAAHAAZlDAAASAZrXAZqjAZplAABMAAEoAAFKAAHCAZ0XAZvLAAFwAZzjAZyfAABSAABmAACEAADMAaThAaIjAZ5NAAFmAZ7DAACaAaDXAZ-ZAAAIAaCLAaBBAAAWAAE-AADiAaHLAaGBAAAWAAA6AAAuAaSLAaRlAaMNAAEKAaODAADoAaQBAAAWAAHYAAFkAAIIAanNAagLAadXAaYZAAAIAaaBAAAWAacDAAASAAHcAaffAABSAADsAamXAaljAakZAAAIAADiAAIIAAAuAatLAasXAarZAAAIAABGAADMAADIAawfAABSAABsAclBAa0VAADOAbghAbbLAbOPAa5nAAGCAa_DAa8jAACaAa-lAADoAAFkAbBbAABUAbLXAbEfAABSAbKNAbHjAAEQAbJlAABMAAFkAACIAbNfAABSAADsAbUDAbRlAADoAbTnAAHyAAB8AbWfAABSAbaNAbZnAAH-AABsAAASAbfXAbefAABSAADkAAAuAcCPAb5LAbuNAblbAABUAbnfAABSAbtXAbqDAAAGAbsnAAGCAAB0AADsAbwfAABSAb4pAbzbAABUAb3XAb2nAAGCAABmAADsAAEAAcBXAb-NAb9fAABSAADkAcAfAABSAADkAAAuAcONAcFfAABSAcNLAcIDAAAGAcMlAcLjAAGwAAF4AAF2AADkAcQfAABSAcknAcdXAccDAcVZAAAIAcbjAcapAcZlAABMAADaAAEAAAB2AAASAcjbAcilAchjAAGwAACEAAAgAADsAABAAeXhAdIDAcpfAABSAdDPAc4LAczXAculAABMAcwZAAAIAcyjAACaAAB2Ac1jAACaAc3lAADoAAAgAc-ZAc7jAACSAc9nAAHyAABuAdCVAdBjAACaAAB2AADiAdHVAdGnAAHyAABsAAG8AdKfAABSAd6VAdxPAdcLAdZXAdWjAdRNAAByAdTZAAAIAdVbAABqAACIAdYZAAAIAAB2AdbbAABqAADsAdwbAdrjAdoXAdhZAAAIAdjlAABMAdnNAdmnAABAAABuAAAGAdqZAADuAAAaAdvnAduNAABAAAAGAABuAAH8Ad5bAd4nAd3LAd2NAADIAAASAAAWAABsAAEmAeWLAeVPAeIXAd_ZAAAIAeHNAeGjAeDlAABMAeFnAABAAAESAAB2AAE-AeUNAeTZAeSbAeNjAADuAeRlAeQnAABAAAESAAAgAAA4AAAaAAA6AAG8AADkAf1NAfUPAfJLAesDAenXAeeVAABwAegfAABSAeiZAAAIAeklAABMAembAABoAAA4AepfAABSAerbAABoAADsAeufAABSAe8VAe5XAeyZAAAIAe0bAABqAe4pAe3rAABQAAIUAAF0Ae7bAABqAADsAfCXAe_ZAAAIAfBlAABMAAE4AfIbAfHjAfGZAADuAAAaAAA-AAA4AfLfAABSAfTbAfODAABoAfSjAfRlAAGwAAEoAAFKAAH8AfiDAfXfAABSAfhVAfgLAfbXAABwAffbAfeZAAD6AAAaAADsAAAWAAG8Af0LAflfAABSAftXAfoZAAAIAfsjAfrlAABMAAF2AAB2AfzbAfylAfxjAAGwAAF4AAAgAADsAAAWAgTDAf4fAABSAgSnAgDXAf8ZAAAIAgCjAgBpAgAlAABMAADaAAEAAAB2AgJVAgIlAgHjAAGwAACEAAAgAgRLAgQPAgPlAgOjAAGwAACEAAAgAAAyAAAuAABmAgjPAgiLAgdbAgYfAABSAgcjAgblAAGwAADaAACEAghXAggfAABSAACIAADKAAAGAAASAliVAilXAgoBAABaAhQFAhDhAg8PAgzDAguNAAASAgwlAABMAgyjAACaAAFkAg1LAAFwAg7NAg4lAABMAg6jAAFmAAFkAAAGAhCnAg_DAAB0AhBbAAIAAAAeAAAUAhHnAhGfAABiAAAkAhPPAhONAhLLAAFwAhNDAAASAAEMAAHIAAAUAh6hAhhDAhcLAhVlAABMAhbfAhYNAABwAhajAACaAAFkAAAkAhgnAhffAAHOAAAkAACoAhzLAhuPAhtfAhmbAABqAhsNAhpjAAByAhrZAAAIAAB2AAA0AAAkAhyfAhxbAAFyAAAeAAAkAh5nAh4bAh3fAAFyAAAkAAGkAACoAiSNAiLLAh-DAABwAiGPAiFfAiCbAABqAiEpAADQAAH4AAAkAiKfAiJbAAFyAAAeAAAkAiRnAiQbAiPfAAFyAAAkAAGkAACoAiknAijjAiYbAiXfAAFyAAAkAiiDAihfAicZAAAIAigLAifPAAF8AAAeAACUAAAkAAA0AACEAAHIAkHbAjmnAi3FAiqBAAA4AiwhAitDAAB0AivZAAAQAAAaAiyjAACMAi2NAi1fAABiAAAkAACEAjRhAi-BAi7DAAHcAi9fAADYAAAkAjCDAjBZAAG2AAAaAjKLAjJfAjGPAABqAjINAADIAAASAAAkAjQZAjPNAjOPAABAAAAWAAAGAAAaAjllAjUBAAHaAjWjAAGwAjkNAjfDAjaLAAIGAjefAjdPAAF6AAAWAAAkAjjPAjiLAABqAAFKAAF4AACEAAAgAj4hAj3ZAjqBAADUAjsFAAAQAj2LAjzDAjwjAACSAjylAADoAAAgAj1PAABqAAAUAACoAAAaAkGNAkFPAj-BAj9ZAADUAAAaAkALAABqAkEFAkDDAAASAAEMAACoAAAUAAHIAlhPAk0hAkdFAkcfAkNnAABiAkbZAkQjAADuAkalAkTLAAEEAkVBAADUAkXDAADoAkZNAAEKAAAGAAAgAAAaAAAkAkzfAkoDAkhBAADYAknLAkkjAACaAkmlAADoAAAgAAGkAkyNAkrBAADYAkxLAkwZAkvlAAECAAAgAAAaAAGkAAA0AAAkAlONAlNfAlAFAk5nAABiAk7LAAHkAk9BAADYAk_DAAASAAEMAlCBAADYAlMLAlHDAlGZAAD6AAAaAlLlAlKpAADQAAH4AAAgAAGkAAAkAlgnAlTFAlSfAABiAAAkAlffAlelAldZAlYBAADUAlcDAlbjAADuAACEAAA0AAAaAAAgAAAkAADMAAAeApILAoNPAnChAmHFAluNAlpnAABAAlrjAAFmAltlAAEKAAFkAmADAlxnAAB0Al5XAl0lAABMAl2bAAIAAl4jAACaAAFkAl7jAACaAl9pAADmAl_lAADoAAAgAmCBAAAWAmGXAmFbAAIAAAHWAAA6AmZDAmSBAmRfAmMnAAEIAmOjAACaAmQlAADoAAFkAAAkAmYfAmVjAACaAmXlAADoAAFkAAAkAmpBAmkNAmjfAmenAABAAmgjAAEQAmilAAEWAAFkAAAkAmofAmnbAAEUAAA0AAAkAm7NAm6fAmxXAmuZAAAIAmwbAAFyAAA4Am5ZAm0jAADuAm4lAm3nAABAAAA8AAAgAAAaAAAkAnBbAnAXAm_fAAFyAAAkAAA6AAA0An4NAnZFAnYfAnHnAABiAnPXAnKbAAFyAnMBAAAWAnODAAASAAHcAnRBAAAWAnXZAnUjAADuAnWDAAASAAA-AAAaAAAkAn3fAniBAndpAADQAnfDAAAGAnhbAAEUAAH4AnmXAnlbAAFyAAA4AnwDAnvZAnqjAADuAnulAntnAAF6AAA8AAAgAAAaAn2bAn1jAn0ZAADuAAAaAAA-AAA4AAAkAoMnAn9FAn8pAAFQAAEAAoLpAoCXAoBfAADQAAAkAoKlAoFBAAGYAoJDAoIjAAGwAACEAAA6AAAgAAEAAAHIApHnAoiFAohbAoYhAoTDAAB0AoVZAAAQAoXXAAIAAAAaAoajAACMAocXAAIAAogNAofZAAAQAAAaAACEAAAeAoyhAoxbAowBAorDAooZAAG2AoqfAAHOAAAkAovNAoufAAHEAAAkAAASAAHgAAAeApGbApBNAo4XAo3fAAFyAAAkApABAo7DAAAGAo_lAo-jAAGwAAF4AAAgAAAyApFjApElAAGwAADaAACEAAAeAAAUAADEBHDFAyITAuhRAq6nApPPAACKAqNBApwVApTLAABWApVdAAA8ApdhApYDAAB0ApaNAABCApcbAAA4AABoApfXAABKAphfAABiApjbAAA4ApljAACiApvDApoZAADUApqlAACyApspAAEaApurAAEcAADeAACaAp-hApzNAABCAp1DAAB0Ap3LAABWAp5dAAFAAp9bAp8XAAEYAABwAABoAqALAABWAqCdAAFAAqEjAACiAqMDAqJXAqIbAAEYAABqAqLNAACOAAByAACaAqbhAqQNAABCAqSDAAB0AqUdAAFAAqaVAqZLAqYbAAE2AABoAAAGAADOAqddAAFAAq5VAqyLAqhbAAE2AqjXAAAuAqljAACiAqxDAqofAABiAqqZAADiAqslAACyAqupAAEaAqwrAAEcAADeAACaAq0jAACiAq4DAq3NAACOAAEQAACaAADOAs6VArzBAq-LAABWArAPAACKArCXAABKArshArXDArGNAACOArIbAAA4ArKdAAGWArMZAADUArOfAADYArQjAAC4ArSlAADoArUpAAFSArWrAADqAADeArZdAAGWArpNArcjAACEArepAAEAArgbAAA4AriZAADUArkfAADYArmlAADaArorAADcAADeArrbAAA4AABoArudAAGWAryDArxNAACOAABAAAHyAsnLAr2PAACKAr4XAAAuAsghAsLNAr8DAACOAr-ZAADiAsAdAADEAsCpAAEAAsEjAACEAsGfAADkAsIlAADaAsKrAADcAADeAsNdAADEAsdDAsQbAAE2AsSjAAC4AsUfAADkAsWZAADiAsYlAADoAsapAAFSAscrAADqAADeAsfbAAE2AABoAsidAADEAsmDAslNAACOAABAAAHyAspPAACKAs1hAswNAstDAACOAsvpAAEAAAGYAs0DAszpAAFSAAGYAAAGAs5DAs4NAACOAABAAAEIAs8PAACKAuKhAtdDAtANAACOAtSBAtDLAABWAtRbAtGXAAEYAtIjAAC4AtKpAAFSAtMrAADqAtQdAtPfAAAkAAF8AAF-AABqAtWbAtVXAAEYAABaAtcLAtZjAAC4AtbpAAFSAAFYAABqAt7NAtuBAthLAABWAttbAtkXAAEYAtmpAAEAAtojAACEAtsdAtrfAAAkAAF8AAF-AABqAtwpAAEAAt6LAt5XAt0lAAAgAt2ZAAAaAt4bAAEYAAFYAABaAAGYAuDBAt-LAABWAuCXAuBbAAEYAABqAABwAuJLAuIbAuHXAAEYAABaAAGMAAAGAuWBAuNLAABWAuVNAuQDAACOAuUdAuTfAAAkAAF8AAF-AABAAuaDAuZNAACOAABAAugLAufXAuebAAEYAAHcAABaAAEIAwTVAvWBAulPAACKAuznAuoLAABWAuuhAurDAAB0AutNAABCAACcAuwbAAA4AuydAAA8AAAeAvRhAu2bAAA4Au4LAABWAvQdAvFDAu8ZAADUAu-fAACAAvArAACCAvEXAvDjAAA-AADCAAFgAvPNAvIfAACAAvOXAvLZAABEAvNjAAC2AADCAAFgAACcAAAUAvVNAvUDAACOAAIYAABAAwSLAvZPAACKAvtnAvkNAvdhAABCAvfDAACOAvhdAAE0AvjbAAE2AAAeAvsDAvnhAAB0AvpdAAE0AvrbAAE2AAAeAACcAwNhAv-NAvxDAACOAvzZAADiAv9dAv2fAAAsAv4bAAE2Av8XAv7jAAByAADCAAFgAAAUAwAbAAE2AwMdAwLDAwKXAwFZAAAqAwHfAAAsAwJjAAC-AADCAAFgAACcAAAUAwRNAwQDAACOAAIYAABAAACYAxHhAwWPAACKAwcnAwZNAABCAwbDAAB0AACcAw0LAwfBAABWAwzbAwuDAwjNAACOAwtdAwmZAAAQAwsXAwplAAAmAwrpAAH4AAEiAABaAAAUAwyNAwxpAAIaAAEiAACcAAEwAxGbAxFdAxADAw5NAACOAw_XAw8lAAAmAw-pAAH4AAEiAAAuAxENAxDpAAIaAAEiAACcAAAUAABqAx5nAxeBAxLLAABWAxNPAACKAxdbAxWNAxRDAACOAxTZAAAQAxVlAACyAAEqAxcXAxZZAAAQAxblAACyAAECAAAuAABqAxsDAxhPAACKAxrbAxkNAACOAxqLAxnZAAAQAxplAACyAAEyAACYAAEwAx4NAxvPAACKAx3bAx2XAxzZAAAQAx1lAACyAAE4AABaAAEwAACcAx7PAACKAyBLAyADAx_NAACOAABAAAIYAyHBAyGNAyFDAACOAAIYAABAAACYBAeRA5fPA24VAzhBAyOLAAAWAysnAyRdAAAUAydhAyUDAAB0AyWXAAAyAyYNAABAAyafAABiAycZAADUAACuAyfXAAAyAyhfAABiAypNAykbAAA4AymDAAASAyopAAEiAADmAyrpAAEiAAIMAyuXAAAyAzYhAzDDAyyNAAASAy0bAAA4Ay2dAAHgAy4ZAADUAy6fAADYAy8jAAF4Ay-lAADoAzApAAHiAzCrAADqAADeAzVNAzGdAAHgAzIZAADUAzKbAAA4AzMfAADYAzOjAACEAzQlAAEKAzSpAAEAAzUrAAHeAADeAzXZAADUAACuAzeNAzbDAAASAzddAAHgAAHyAzgfAADYAABmA0_LA0CnAzxNAzmDAAASAzohAABAAzqdAAAUAzsXAAAuAzufAABiAzwpAAEiAADmAzzfAABiAz9hAz2DAAB0Az4dAAAUAz6XAAAuAz8ZAAEEAACuAz_dAAAUA0BpAAEiAAIMA0uhA0ZDA0GNAAASA0IXAAAuA0KbAABqA0MZAAEEA0OdAADEA0QfAAHkA0SjAAF4A0UlAADoA0WpAAHiA0YrAADqAADeA0bXAAAuA0rNA0eZAAEEA0gdAADEA0ipAAEAA0kfAAHkA0mjAACEA0olAAEKA0qrAAHeAADeA0tZAAEEAACuA02NA0xDAAASA0zXAAAuA01dAADEAAHyA04XAAAuA06ZAAEEA0-DA09fAAHkAABmAACuA13hA1eDA1DnAAB0A1RXA1GNAAASA1IlAAAcA1KbAAFgA1MZAAHoA1OfAAHqA1QjAAF4AAHsA1TNAAASA1dZA1WbAAAQA1cfA1ZjAACSA1blAADoAAHmAAH0AAEeA12NA1hnAABAA1rXA1klAAAcA1mZAAHoA1ofAAHqA1qjAACEAAHsA11ZA1ubAAAQA10fA1xjAACEA1zlAAEKAAHmAAH0AAEeAAAGA2bNA16DAAASA2OXA2BnA1-ZAAHoA2AlAAAcAAEoA2NdA2EbAAAeA2GZAAHoA2MjA2JfAAAiA2LlAAAcAAEoAACaAAHyA2alA2RnAACyA2ZZA2YdA2VbAAAQA2XfAAAiAAH0AAHyAAEeAAEoA2rnA2iZA2fXAAHoA2hlAACyAADaA2qjA2pXA2mfAABiA2opAAEiAAFiAAEeAACqA23DA2wXA2vfAAHqAABmA22ZA21fA20dAAAiAAH-AABmAAEeAAAGA4UhA3hDA28nAAB0A3OXA2_NAAASA3BbAAFgA3DlAAAcA3LLA3GBAAAWA3IZAAHoA3KjAAF4AAGaA3NfAAHqAADkA3SLA3RBAAAWAABaA3gZA3VNAAASA3XbAAAQA3fBA3efA3bjAACSA3dlAADoAAC6AADkAABaAAAqA4HNA3knAABAA3yXA3nlAAAcA3pZAAHoA3xLA3sBAAAWA3ubAAFgA3wjAACEAAGaAADiA32LA31BAAAWAABaA4GZA4FBA3-dA37bAAAQA39fAAAiAADkA4EfA4BjAACEA4DlAAEKAAC6AAAsAABaAAAqA4PLA4KBAAAWA4OZA4NXAAHoAABaAAE-A4TXA4SZAAHoAADiAABwA4qLA4XBAAAWA4bnA4adAAAUAADOA4lDA4eNAAASA4kXA4hbAAFgA4jZAAHoAABGAABaA4pXA4obAAFgAAHcAABaA46XA43NA4ydA4vDAAASA4xZAAHoAADiA40DAAASA42fAAHqAAAsA45ZAAHoAADiA5QNA5PBA5IdA4_nAAAUA5BDAAASA5HZA5EbAAAQA5GfAAAiAADkAAAqA5KDAAASA5OnA5NfAABiAAAsAAHyAABaA5eBA5dZA5WnA5VfAABiAADkA5cfA5bDA5abAAAQAADIAABwAABmAAAqAABaA8jnA6cBA5vVA5kbAAA4A5mdAAA8A5shA5pDAAB0A5rfAABiAAEmA5ufAABiAAEmA6PLA5-hA5zDAAB0A51NAABcA53dAACoA59bA56ZAAAQA58jAACsAAE6AABoA6AdAACoA6GNA6DDAAAGA6FjAACsAACaA6IjAACsA6ODA6NZA6MlAACyAADaAACqAACaA6bZA6YhA6TDAAB0A6VdAABkA6XfAABiAAAsA6afAABiAADkAADiA7aDA6fhAAB0A7DLA62VA6pNA6kbAADGA6mdAAA2A6oZAAD6AAFeA6vbA6sZAAAQA6ulAACyAADaA61ZA6ydAABkA60fAABiAAEmAAFeA66ZA65dAABkAADOA6-NA69dAAA2AADOA7CbA7BlAACyAADaAAFeA7JZA7GdAABkA7IbAAAQAABUA7ZVA7SNA7RbA7OdAAA0A7QXAADKAAEeAAFeA7YbA7XjA7WlAACyAADaAACqAAFeAADiA8QLA8BVA7qbA7lhA7gNAADIA7iZAAAQA7kXAAAuAACuA7nZAAAQA7pjAAIIAACaA78NA71hA7udAADEA7wXAAAuA70ZA7zlAACyAACwAAAoA73XAAAuA75dAADEA77lAACyAACwA8AZA7_dAABkAABoAAFeA8FZA8EdAABkAADOA8PNA8MhA8LbA8KXAADMAABaAAFeA8OlAACyAAE4AAE-A8WZA8TbAAAQA8VdAABkAABUA8iVA8hNA8ehA8dbA8cXAADMAAEeAAFeA8glAACyAAEoAAAGAADiA-HVA8wBA8nbAAA4A8rhA8qZAADUAAFeA8vNA8ufAADYAABsAABAA9cLA9JNA84DA81bAADGA83ZAAD6AAFeA9GhA87XAAAuA9BbA8-ZAAAQA9AdAADEAAEGA9FZA9ElAAECAAB8AAFeA9IdAADEAAHyA9bhA9UbA9PDA9OlAADoAAB8A9RZAAAQA9TXAAAuAACuA9YDA9XlAADoAAB8A9adAADEAABoAABAA96hA9rbA9iDA9hlAADoAAB8A9qNA9lZAAAQA9pXA9olAAGmAAB8AAEeAAAGA95dA94fA93ZA9yDA9xlAADoAAB8A92pA91NAAEAAAAGAAGUAAFeAABsAABUA-GNA-FDA-AbA9_dAAA0AAGCA-EdA-DfAAIWAABsAABUAAEIAABAA_tLA_KhA-fDA-WbA-PBA-OlAADoAAB8A-VXA-SNAADKA-UlAADoAAB8AABaA-aBA-ZlAADoAAB8A-eZA-dlAADoAAB8AAFeA-3BA-kNA-jlAAEWAAB8A-ybA-nZAAAQA-pdAAGkA-xXA-wfA-vjA-ulAAG6AAB8AAE6AABsAACuA-2fA-1dAAFIAABoAABsA_FNA--bA-9XA-8lAAGmAAB8AABaA_EXA_DfA_ClAAGmAAB8AABsAABaA_JZA_IbAAAQAAGMAAE-A_sNA_bDA_SbA_PBAAAGA_RXAADKAABaA_UBAAAGA_aZA_ZfA_YXAACWAABaAABsAAFeA_jBA_idA_fbAAGkA_hfAAFIAABsAAHyA_rbA_qXA_pdA_olAAAmAAB8AADOAABaAAHcAABABAHBBAGfA_5hA_4ZA_1DA_0bAAAQAABqA_3bAAAQAABqAADiBAFNBAEdA_9DAAIWBADZBAClBABbAAAQAABqAAB8AADiAAF-AABAAABsBAVhBAUdBATbBAQDBAPXBAOlAAAmAAB8AABaBASZAAAQAADiAABqAADOBAdNBAcdBAbDBAabAAA0AABqAAEIAADOAABABDsVBBtBBA4nBAjfAABiBAlbAAA4BAnZAADUBA3PBAuhBArNAABABAtDAAB0AACcBA0NBAxDAAASBAzlAACyAAEuBA2lAACyAADaAAEmBBePBBPhBA8ZAADUBBEDBA_bAAA4BBDXBBCjAAA-AAB2AAAaBBONBBHlAAEKBBJfAADYBBNXBBMjAAGSAAB2AAAaAACcBBbNBBSDAAASBBalBBVbAAA4BBXfAADYBBZXAAB-AADsAAEuBBdfAADYAABmBBkhBBhbAAA4BBjfAADYAABsBBsNBBnbAAA4BBrdBBqfAACAAABsAAAUAABABC_hBCKPBCJLBB8DBBznAAB0BB1ZAAEEBB3bAABqBB7XBB6jAAGQAAB2AAAaBCINBB_nAABABCBZAAEEBCHXBCElAAEKBCGjAAByAAB2AAAaAACcAACYBCanBCNDAAB0BCTZBCQbAAAQBCSdAABkAAAeBCZbBCYLBCXNAADIAACcAACYAAFeBCwbBCjDBCiLBCfZAAAQBChlAADoAAB8AACYBCvLBCmZAAAQBCuXBCtjBCsdBCrNAAByAACcAAAUAAB2AAAaAACYBC-dBC9LBC8ZBC7fBC6lBC3DAADoBC5NAAECAACcAAB8AABsAAFeAACYAAAUBDdNBDcLBDNDBDEPAAASBDGbAADGBDKnBDJZAAD6AAFeBDMZAAD6AAFeBDXPBDWlBDRnAACyBDTZAAEEBDVXAAFuAAAaAAEuBDbnBDalAACyAAEuAAIYAACYBDjnBDiLBDhlAACyAADaAACYBDrLBDqPBDpDBDofAAHkAABmAACcAABAAACYBFuLBEthBEUBBD1nBDyDAAB0BD0NAABcAACcBD3PAAAWBEHbBD8DBD7lAADoAAB8BD-ZAAAQBEGXBEFfBEElBEDNAAEWAACcAAB8AABsAAAaBETdBESfBERlBEMDAADoBEQZBEPNAAEWAACcAAFeAAB8AABsAAAUBEsZBEXbAAAQBErPBEqfBEbnAABiBEhDBEelAADoBEgjAACSAAFkBEpNBEklAAEKBEoXBEnjAAGOAAFkAAAgAACcAAFsAAEwAAEsBFJNBE6BBExPAAAWBE3nBE0DAAAGBE2lAACyAAEuBE5DAAAGAAIYBFIZBE_nBE-fAABiAAGEBFFDBFCPAAASBFEbAAAQAAEwBFHbAAAQAAHcAAEsBFVnBFOBBFNlAACyAADaBFUZBFTDBFSfAABiAAGEAACcAAEsBFtDBFsPBFZBAAAWBFrZBFqfBFpXBFodBFnlBFgbAAAQBFmpBFljBFkrAADeAADcAACEAAEAAADaAADOAABaAABmAAEsAABAAACcBHCBBGVhBF4nBF3ZBF0DAAB0BF2dAABkAADEAADiBGOPBGNZBGCDBF9bAAAQBGBdBGAjAACSAAIIAADEBGMNBGLdBGGlAAEKBGKXBGJjAAGOAAFkAAAgAADEAACcAADiBGUdBGTbBGSZAAAQAADiAABqAAAUBGxNBGwdBGvZBGanAABkBGsPBGdDAAASBGrlBGgbAAAQBGqpBGpjBGoXBGnfBGmrAADeAAFWAADkAAAuAACaAADmAAEuBGubAAAQAABqAADiAADEBG3nBG2ZBG1dAABkAADEAADiBHBPBHAXBG_dBG-ZBG9bAAAQAADIAADiAADEAAAuAABAAACYBZzBBQaDBKjVBIOTBHJLAABWBHhRBHMdAAGWBHUhBHPNAACOBHTbBHSnAAHcAAACAAAABHWXAABKBHgbBHZPAAC0BHbNAACOBHfnBHelAAHaAAFoAAACAAAABH3hBHonBHlbAAHcBHnPAAIOAAAYBH2PBHrbAAC0BHtZAADUBH1dBHwfAACABH0XBHzjAAA-AACGAAFEAAAAAAAYBH5NAACOBINPBH8bAAC0BIMnBILXBIAZAABEBICfAABsBIKjBIFlAAB8BIJdBIIrAACCAAGsAAAAAACEAAIAAABOAAAYBJ-RBJJbBIsNBITLAAAGBIpnBIWhAAHcBIYdAAHWBIaXAAA6BIcPAAGMBIejAAHYBIgZAADUBIifAADYBIklAAHaBImpAAHUBIorAAHSAADeBIrdAAHWAAACBI4hBIvnAAHcBI3dBIyLAADEBI0lAADoBI2PAAAeAAB8AAACBJEPBI7LAABqBJBnBI-dAAAUBJAlAAHaAADaBJDdAAAeAAACBJInBJHlAAHaAADaAABABJthBJenBJRLBJONAAAGBJQdAADEAAAABJdXBJUNAAA6BJWZAABEBJYfAADYBJcPBJbdAAAUAAAAAAEmAAIABJsXBJhZAABEBJjLAAAuBJrdBJmfAACABJqPBJpjAAA-AACGAABsAAAAAAIABJxNBJwXAAA6AAIABJ7PBJ2nBJ1dAAAUAAAABJ6dBJ5fAACAAABmAAAABJ9fAADYAAEmBKWnBKTbBKChAAHcBKQNBKFLAAAGBKHlAAHaBKJfAADYBKLZAADUBKPXBKOPAAGMAAAYAAAaBKSlAAHaAADaBKVZAADUAACeBKgbBKfPBKaNAAGMBKehBKdlAADoAAFMAABOAAAYBKiZAADUAACeBMdLBLShBLHnBLCRBKpNAAAGBKrTAABWBKtPAAEIBK_bBKwjAAFKBKyXAAHCBK0dAAEMBK2ZAAG2BK4fAAHOBK6lAADoBK8pAAHMBK-rAADqAADeBLBdAAEMAAAABLETAABWBLGPAAEIAAAYBLJTAABWBLNRBLMjAAFKAACMBLRPBLQlAADoAAFMAAAYBLUNAAAGBL4RBLXTAABWBLrPBLinBLbdAAAUBLhbBLefAAEUBLgpAAEiAAIMAAAABLmbBLldAAAeAAACBLqdBLpfAAFIAABmAAAABL3nBLybBLxjBLwlAAG6AADaAAFmBL2fBL1dAAFIAAAAAAEmAABABL6TAABWBMcnBMRbBMQPBL_fAAEUBMPpBMOjBMNdBMIXBMFZAAGIBMHlAAGGAADaBMMlBMLZAAGIAAAaAAAgAAAkAACEAAEAAAAYBMbPBMaXBMZrBMYZBMXdAAGKAAAAAACeAADcAAIAAAAYAABOBPHRBNYTBMxhBMunBMjPAAIOBMlNAACOBMnjAAC4BMtbBMsXBMrZAAAaAAGcAAFwAABqBMwjAAC4AACMBNLPBNCnBM1dAAAUBNBbBM4fAABsBM6XAAFgBM8ZAAFeBM-lAAB8BNANAACOAAECAAAABNGbBNFdAAAeAAACBNKdBNJNAACOAADIAAAABNNNAACOBNXnBNWXBNRZAAAaBNVjBNUlAAAgAAECAAFmAAFwAABABOaPBN1nBNkhBNdNAABABNjZBNgdAAAUBNifAAHOAAAsAADiBNmdAAAUBN0fBNpNAAF6BNzZBNuXBNtbAAFgAAAABNybBNxjAADCAAByAAAAAADiAAAsBOJhBOIdBODXBN8NBN7ZAACWAADiBN-bAAAeBOCZBOBjAACSAACMAADiBOHZBOGjAACSAACMAAAqAAACBOVNBOUdBOPXBOOZAACWAADiBOTZBOSbAAAeAAIAAAAqAAACBOZbBOYdAAAeAAACAADIBO6nBOhhBOgbBOfZAAG2AADiAABqBOpNBOobBOnXBOmZAACWAADiAAFwAABqBO5XBO4ZBO3dBO2fBO1jBO0lBOzpBOyrAADeAADcAAFaAADaAAFmAADkAAHAAADiAAFwBPGdBPFfBO-NAAIWBPEhBPDZBPClAADoAAB8AADiAABAAABsAAACBPpTBPoPBPXnBPMhAAIOBPWbBPPNAACOBPVXBPSZAAFeBPUlAAB8AAECAAAuAAISBPnbBPkhBPjdBPcNAACOBPiXBPfZAAAoBPhfAAEmAAIQAAAuAAACBPmNAACOAABOAAISAAAYBQHnBQGbBPvhBPuZAAG2AADiBQFXBQEdBP3NBP2PBP1ZAAAKAADiAAAYBQDjBQCpBQBZBQAfBP_lBP-rAADeAADcAADaAADkAADiAAEAAACEAADEAAAuAAISBQZPBQYfBQXbBQWlBQNhAADoBQVdBQUNBQTZBQSXAAAKAAAuAADiAABOAAACAAFMAAISAACQAAAYBWKRBSBTBQ-VBQfdAAGWBQ9bBQiXAABKBQ8nBQlPAAC0BQ3hBQ2NBQpLAABWBQrZAABGBQtfAABmBQvlAADaBQxrAADcBQzjAACEBQ1pAAEAAADeAAASBQ7jBQ6lAAFkAAFqAACaAAACAAAABRkhBRNNBRKnBRDPAABABRFLAABWBRJXBRIbAADMAABqAAFwBRMjAACEAACMBRjPBRabBRRdAAAeBRZnBRUfAABsBRWXAAFgBRYLAABWAABwAAACBRenBRddAAAUAAAABRidBRhLAABWAADGAAAAAAASBRyPBRxnBRubBRpfAABsBRrXAAFgBRtlAAB8AAFqBRwdAAAUAAAAAAB0BR0LAABWBSAXBR_nBR-bBR9jBR6ZAAAaBR8lAAAgAAGgAACaAABqAAB0AAFwBUnhBTIVBSvbBSmnBSLLBSINAADIBSKPAABqAAASBSdNBSOXAADMBSQdAAHIBSSpAAEABSUZAADUBSWfAADYBSYjAACEBSalAAHaBScrAAHSAADeBSlPBSgdAAAUBSiZAADUBSkXAAFgAACuAAASBSudBSpLAADEBSrPAAAeBStfAACAAABsAAACBTDNBS0nBSzdAAHIAAAABTCdBS3fAACABTBXBS6LAAAuBTAPBS9ZAABEBS_jAACEAACGAABsAAIAAAAABTHdBTGfAACAAACIAAAABUGLBTvNBTinBTNPAABABTfbBTQlAAEWBTSdAAHIBTUXAADMBTWZAAHKBTYfAAHEBTajAACEBTcpAAEABTerAAHGAADeBThdAAHIAAAABTqbBTnPBTmdAAAeAAACBTplAAEWAAB8BTudBTtjAACEAACMAAAABUFPBT8bBT5nBT0dAAAUBT2fAAEUBT4pAAEiAAE8BT7dAAAeAAACBUAnBT_fAAGAAACIBUEdBUDfAAFIAACIAAAAAAASBUaPBUVNBUKnAABABUUdBUPXBUOjAACEAACMBUTZBUSbAAAeAAIAAAAqAAACBUZXBUYbAAFgAADGAABwBUmNBUldBUenAAHIBUkfBUjXBUijAACEAACMAAFwAABsAAHAAAASBVXPBVWnBU3VBU0bBUtLAABqBUvdAAAUBUxXAAFgBUzlAAHaAAFqBU2dAAAUAAAABVNbBVALBU7dAAAUBU9fAAEUBU_pAAEiAADmBVCXAAFgBVMNBVFdAAAUBVLZBVKfBVJjAADCAACaAAAsAAAqAABwBVRLBVQpAAEiAADmBVVNBVUdAAAUAAAAAADGAAB0BWJNBVkVBVfbBVenBVdlAAHaAAF2AAB0BVjdBVifAACAAAEmAAAABV0LBVznBVsbBVrjBVqlAAG6AAF2AACaBVyXBVxjBVwlAAG6AAF2AACaAAIAAAB0BWInBWHbBWGXBWFZBWEdBWDfBWCjBWBlBWApBV_rAADeAAG-AADmAAF2AACaAADkAAHAAADiAAFwAABqAAB0AAASBYKhBWzTBWiVBWhNBWQLAABWBWgPBWTbAAC0BWVnAABABWfdBWYfAACABWeXBWbZAABEBWdjAAC2AACGAAIAAAAAAAAYAACcBWkLAABWBWyPBWxbBWqnBWpNAABAAACcBWwNBWvdBWufAAEmAAIQAAACAACcAAISAAAYBXzbBXUnBXFVBXENBW5LAADIBW7lAAHaBW9ZAADUBW_fAADYBXDXBXCPAABAAAAYAAAaAACcBXLLBXKNBXJPAABAAAAYAACcBXTXBXSdBXRNBXQPAABAAAAYAACcAADEAAAuBXaVBXZdBXYfAACAAACQAAACBXgLBXfPBXefAAEUAACQAAAYBXydBXxfBXwXBXvPBXujBXtZBXslBXrpBXqrAADeAAFOAAFQAAFMAADiAACMAAAYAAAuAACQAAACBYJPBX-VBX3fAADYBX9XBX8NBX7nAABAAACQAACIAADsBYILBYHNBYCnAABABYGdBYFlAAEWAAFMAAAAAACcAAISAAAYBY2TBY1PBYabBYPVAAC0BYZnBYSLAABWBYYXBYVZAAFeBYXlAAB8AAEqAAAuAAB0BY0nBYxVBYefAABsBYwXBYhZAABEBYvNBYklAAB8BYudBYnLAABWBYtjBYspBYrrAACCAAIUAADmAACGAAAAAACcAAIABYzLAABWAAISAAB0AAAYBZyNBZxPBZwnBZDVBY-bBY9lAAHaAAEuBZCXBZBZAABEAACeAAIABZdLBZSbBZHfAAEUBZRlBZQdBZLXAAGGBZPZBZOjAAGIAACaAAAaAAAkAAEuBZcXBZbrBZapBZZZBZYdAAGKAAAAAACeAADmAAFUAAIABZvbBZuXBZtdBZsZBZrfBZqjBZplBZopBZnrAADeAAFWAADmAAEuAACaAADkAADiAADEAAAuAAISAAB0AAAYAACcBi9RBdKTBbhhBaaNBaLnBZ6PAABABaGVBaFLBZ-DAACOBaAXAAAuBaCdAADEBaEbAADIAAAAAAAWBaKbBaJXAADMAABaAAA4BaVVBaSLBaPXAAAuBaRdAADEAAACBaUjAACEAACMBaZdBaYjAACEAACMAAACBbEVBa1LBaedAADEBa0bBahPAABqBazDBakjAAC4BamXAAAuBaynBapfAADkBarZAADiBatpAAFCBavlAADoBaxrAADqAADeAAACAAASAAAABbDPBa6nBa5DAAIOAAAGBa-bBa9dAAAeAAACBbCDBbBjAAC4AACMAAAGAAAWBbSPBbNnBbMbBbJDAAIOBbLXAAFgAABaAAA4BbRdBbQbAAAeAAA4AAACBbgDBbfdBbWjAAC4BbebBbdnBbcXBbbZAAAaAAGaAABaAACMAAA4AADOAAASBchVBb2LBbldAADEBb1bBb0nBbpPAABqBbrXAAAuBbxDBbuNAACOBbwjAAIIAAFmBbzjAAIIAACaAAACAAAABcgPBcXnBcQbBb7fAABsBb9dAAAUBb_XAAFgBcLDBcCNAACOBcKjBcFZAAB2BcHlAAB8BcJpAAEiAAFiAAEQBcPjBcOlAAB8AAFqAACaBcUDBcTdAAAUAAAABcWpAAEiAADmBcfDBcedBcbbAAAeBcdNAACOAABcAAACAAB0AAAWBctPBconBcnbBcmXAAFgAABaAAA4BcsbBcrdAAAeAAACAAA4BdJLBc8DBc7dBcyNAACOBc6XBc5jBc2ZAAAaBc4lAAAgAAGeAAFmAABaAADOBdIbBdHnBdGXBdFjBdCZAAAaBdElAAAgAAE4AACaAABaAAB0AAA4AAAWBhILBfNVBeMhBd1nBdmbBdRNAADIBdTPAABqBdlDBdWZAAG2BdYXAAAuBdadAADEBdcfAAHOBdejAAIIBdglAADoBdipAAFCBdkrAADqAADeAAASBdsNBdpPAABABdrXAAAuAAIABdwPBdvdAAAUAAAABd0DBdzXAAAuAAIAAAASBeJbBeCNBd9DBd6XAAAuBd8dAADEAAACBd_PAABqBeBpAAEAAAFQBeEPAABqBeIDBeHdAADEAAACAAASBeLdAADEAAAABecPBePbAABqBeTnBeSdAAAUAAAABebDBeYNBeXdAADEAAAABeadAADEAAAAAAB0BfADBe3NBe0bBexnBeiZAAD6BekdAADEBemXAAAuBeofAAIEBeqjAAIIBeslAAIGBeupAAFCBewrAAICAADeBezdAADEAAACBe2XAAAuAAIABe_nBe8bBe7jAAIIAAFmBe-XAAAuAAIAAABABfMNBfHbBfGnBfFjAAIIAACaAAB0BfLnBfKXAAAuAAIAAAB0AAASBf5hBfknBfjbBfWNBfTPAABABfVXAADMAABaBfeDBfbPBfadAAAUAADOBfdZAAG2AAFGBfiPBfhdAAAUAADOAAASAAA4Bf4dBf3bBfoPAAAeBf2fBfxDBfwjBftNAACEBfvZAACSAAFGAACMBf1NBf0jAACEAACMAAASAABsAAA4AAACBgpDBgGPBgBnBgAbBf_dAAAUAADOAAA4BgFdBgEbAAAeAAA4AAACBgUNBgTbBgOnBgNZBgMXAACWAABaAAFGBgSdBgRfAAIWAABsAAACAAA4BgonBgnbBgmZBglXBgkfBgjdBgijBghlBggpBgfrAADeAADcAAFaAADaAAFmAADOAAG8AABaAAFGAAA4AABABgxPBgwnBgvbBguXAAFgAABaAAA4AAB0BhHNBhGbBhFnBhEZBhDXBhCdBhBfBhAjBg_lBg-pBg9rAADeAAG-AADmAAF2AACaAAG8AADOAABaAAFGAAB0AAA4AAASBi8PBiTnBhghBhXbBhONAABABhWDBhRZAAG2BhVVBhUXAAFgAAEeAADiAAAGBhfVBhaNAABABheDBhdfAAHOAAH8AAAGAAA4BiAbBh1NBhkdAAAUBh0VBhrDBhoXAAFgBhqfAAF6AAEkBhtXAAFgBhzlBhyZBhxpAAEiAADmAAEeAAEoAADOBh_DBh8VBh5dAAAUBh7pAAEiAAFiBh-XAAFgAABaAAAGBiSVBiLDBiKfBiFNAAF6BiJZBiIdAAAUAAAAAACUAAH8BiRNBiQXBiPpAAEiAADmAAIAAAAGAAA4BixhBisVBiZbBiYdAAAeAAACBirfBiqdBipZBiiDBifNAAIWBihjAACSAACMBioNBinXBimjAACEAACMAAIAAAAGAACUAAAAAABuBiwdBivbAAAeAAA4AAACBi7NBi6dBi1bAAAeBi5DBi4fAAIWAABuAAB0AAACAABcAAAWBk5TBk4PBj5nBjeVBjdLBjKhBjFNAABABjHfAABsBjJDAAIOAACcBjMbAABqBjYDBjPfAABsBjRNAACOBjXXBjUZAAAqBjWdAAF-AAAAAAIABjcXBjbdAAF-AAAAAAIAAACYBj4bBjlhBjiNAABABjkDAAIOAACcBjvDBjoNAACOBjuLBjrZAAFeBjtlAAB8AAEyAACYBj3XBjyZAAFeBj2LBj1lAAB8AAE4AACYAABaAAA4Bk3LBkeVBkZhBkKNBj_ZAADiBkBbAABqBkJdBkEfAAAsBkIXBkHjAAByAACGAAFEAAAABkMbAABqBkYdBkXXBkWDBkRZAAAqBkTfAAAsBkVjAAC-AACGAACcAAIAAAAABkdDBkcNAACOAABOAAB0Bk2bBkvhBkudBknNBkkZAAFeBkmfAAEmAAESBktDBkqZAAFeBksfAAEmAAESAACcAAACBk1dBk0DBkzNAACOAABOAAB0AAACAAA4AACYAAAYBnvLBmMVBltnBlSbBlHhBlEDBlBNAADIBlDPAABqAAAYBlGNAADIAACcBlPDBlMNBlLPAABqAAAYBlOPAABqAAAYBlRPAABqAAAYBlsPBlhDBlWfAAF8BlgZBlZNAAD6BldhBlcdAAF-AAAABlfdAAF-AAAAAACeBlrNBlkhAABABlqXBlprBlodAAF-AAAAAAFUAAIAAACcAAAYBl_hBl-PBlxbAABqBl9ZBl2DBl1lAADoAAFMBl8dBl7NBl6lAAECAAFMAACcAAAAAACeAAAYBmLNBmKDBmFbBmEPAABqAAAYBmJPBmIZAAD6AACeAAAYAAB0AABOBnubBnLnBmYhBmXZBmSDAAG2BmWPBmVNAABAAACcAAAYAAEsBm2DBmjNBmiPBmhZBmgdBmfXAAAKAABaAADOAAEsAAAYBm1PBm0ZBmzfBmylBmxdBmwXBmvjBmupBmtrAADeAADcAAEAAACEAABaAADOAADaAAGEAAEsAAAYBnKNBnJPBnIXBnHZBnGdBnFfBnEjBnDlBnCpBnBrAADeAAFWAADmAAEuAACaAAGEAADOAAEsAABaAAAYAACcBntPBnghBnfdBnefBndZBnclBnTDAADoBnbXBnajBnZpBnYrAADeAAFOAAFQAACMAABaAAFMAAEsAACQAAACBnsNBnrdBnqDBnpfBnoZBnnXAAAKAABaAAEsAACQAAB0AAACAABOAAAYAAA4AACYCmYHCIfFB1wBBsnRBqsTBn3LAACYBpbVBn6bAAA4BoenBn9PAAAYBoLhBoANAABOBoCdAAACBoEDAAB0BoGfAACQBoIZAAEsBoKXAABaAAAKBoNdAAACBoPfAACQBoRZAAEsBoTlAAFMBodDBoWXAABaBoYjAACMBoapAAFQBocrAAFOAADeAADoBpShBo1DBoiNAACcBokPAAAYBomXAABaBooZAAEsBoqdAADOBosfAAGEBoujAACaBowlAAEuBoypAADmBo0rAAFWAADeBpJNBo4PAAAYBo6ZAAEsBo8fAAGEBo-lAADaBpAdAADOBpCXAABaBpEjAACEBpGpAAEABpIrAADcAADeBpLPAAAYBpNZAAEsBpPdAADOBpRXAABaAAAKBpUZAAEsBpaDBpXPAAAYBpZNAACcAABAAAG2Bp7nBpqhBpfNAABOBphDAAB0BpnbBpkPAAAYBpmZAACeAAD6BppPAAAYAABqBpsPAAAYBp6bBpvZAACeBp3DBpydAAAABp0NAACcBp2lAAFMAAECBp5lAAFMAADoAABqBqXbBp-PAAAYBqKDBqBNAACcBqJhBqEXAAIABqGrAAFUBqIdAAAAAAF-AABABqWfBqNZAACeBqVNBqShBqRdAAAAAAF-BqUdAAAAAAF-AAD6AAF8BqjhBqcDBqbPAAAYAABqBqgNBqfPAAAYAABqBqiPAAAYAABqBqnDBqmNAACcAADIBqrNBqqPAAAYAABqAADIBquPAAAYBrunBqxLAACYBrLVBq0bAAA4Bq8hBq3dAAACBq5DAAB0Bq7NAABOAACOBq-dAAACBrGNBrBDAACcBrFZBrEfAAESAAEmAAFeBrKZBrJfAAESAAEmAAFeBrRhBrODAAB0BrQNAABOAACOBrhNBrgbBrVdAAAABrXXAAIABrZDAACcBrfZBrefBrdjAACGAAC-AAAsAAAqAABqBrtZBrsbBrldAAAABrrfBroXAAFEBrqjAACGAAByAAAsAABqAADiBsKVBrxbAAA4BsFhBr8DBr1XAABaBr7ZBr4LAACYBr6lAAE4AAB8AAFeBsENBr_LAACYBsDZBsClAAEyAAB8AAFeAACOBsJNBsIDAACcAAIOAABABsMLAACYBsghBsfbBsUDBsRXAAIABsTdAAAAAAF-BsefBsdNBsYXAAIABscZBsbdAAAAAAF-AAAqAACOAABsAABqBsmNBslfBskDAACcAAIOAABsAABABybTBueLBsrPAAAWBtVnBs4hBsvNAABcBsxdAAACBs3bBs0DAAB0Bs2fAABuAAIWAAAeBs-VBs7dAAACBs9bAAA4AAAeBtSbBtBfAABuBtDdAAAABtFZAACUBtNDBtINAAAGBtKXAAIABtMjAACMAACEBtRNBtQjAACMAACSAAIWBtUdAAACAAAeBuJhBtqbBtZVAAA4BthDBtcNAAAGBteXAAIABtgpAADmAAEiBtjfAAH8BtpNBtmZAACUBtodAAAAAAAUAAF6Bt2NBttDAAAGBtxVBtwXAABaAAFgBt1dBt0pAAFiAAEiAAAUBuIdBt5VAADOBuDDBuCXBt9lAAEoBt_ZAAEeBuBpAADmAAEiAAFgBuHXBuGfAAEkAAF6AAFgAAAUBuTbBuMVAAA4BuSNBuPDAAAGBuRfAAH8AAHOAABABudNBuWDAAAGBucZBuZVAADiBubXAAEeAAFgAAG2AABABwaVBvvhBvADBu5PBukNAAASBumbAAA4BuonAAB0BuqZAAFGBusXAABaBuudAADOBuwfAAG8BuyjAACaBu0lAAF2Bu2pAADmBu4rAAG-AADeBu7nAAB0Bu9bAAA4Bu_XAABaAAFgBvkPBvXNBvEnAABABvGbAAA4BvIZAAFGBvKXAABaBvMfAAG8BvOdAADOBvQjAAFmBvSlAADaBvUpAAFaBvWrAADcAADeBvZbAAA4BvfnBvcdAAACBvefAABsAAIWBvhZAAFGBvjXAABaAACWBvqnBvndAAACBvpbAAA4AAAeBvsbAAA4BvudAADOAAAUBwFnBvydAAACBv0bAAA4BwEPBv3fAABsBv9DBv6NAAASBv8jAACMAACEBv_jAACMBwDNBwCZAAFGAACSAACEAAAeBwHbAAA4BwVNBwODBwLPAAASBwNdAADOAAAUBwSPBwRZAAFGAAG2BwUdAADOAAAUBwZPBwYXAABaAADMAABABxchBxNPBwqDBwfNAAASBwlbBwinAAB0BwkXAAIAAAAuBwnnAAB0BwpjAACaAAIIBw0NBwtnAABABwxbBwwXAAIAAAAuBwzjAAFmAAIIBw4bBw3XAAIAAAAuBw8nBw7dAAACAADEBxMZBxLdBxKXBxJfBxIjBxHlBxGpBxFrAADeAAICAAFCAAIGAAIIAAIEAAAuAADEAAD6BxbbBxYnBxRDAAB0BxVNBxUdAAAAAADEBxXdAAAAAADEBxadAAAAAAAUAABqBx0nBxhbBxgdAAAAAADEBxpNBxoPBxlDAAASBxndAAACAADEAABqBxvDBxuPBxtpAAFQAAEAAABqBxzXBxydAAACAADEAAAuByEbBx_NBx8PBx5DAAASBx7XAAIAAAAuBx-dAAAAAAAUByDPByCXAAIAAAAuAABAByaNByZPByIDAAASByYZByXXByWdByVfByUjByTlBySpByRrAADeAADqAAFCAADoAAIIAAHOAADEAAAuAAG2AABqAADIB0FhBzGVBy7PBygLAAAWByuDByjbAAA4BylnAAB0BynXAABaBypjAACaBytZByslAAE4AAAgAAAaBywdAADOBy6NByzXAABaBy1jAAFmBy5ZBy4lAAGeAAAgAAAaAACOBzBnBy-bAAA4BzAdAAACAAAeBzDbAAA4BzFXAABaAAFgBzyLBzJPAAAWBzTnBzMDAAB0BzOdAAACBzSbBzRNAABcAACOAAAeBzbbBzYDBzXpAADmAAEiBzadAAAAAAAUBzxfBzwdBzvXBzkDBzhjAACaBzjlAAFqAAB8BzuNBznjAAEQBztZBzslBzrpAAFiAAEiAAB8AAB2AACOAAFgAAAUAABsB0EdBz1bAAAABz3nAAACB0DPB0CXBz9DBz8jAACaAAIIB0BNB0AjAAFmAAIIAACOAAAuAABqAADEB1NNB0kVB0XPB0KDAAASB0MdAADOB0WjB0PbAAA4B0RnAACMB0TXAABaB0VZAAGaAAAaAAC4B0dnB0adAAACB0cbAAA4AAAeB0fbAAA4B0jDB0iXAABaAAFgAAIOB00LB0nPAAAWB0xnB0ubB0rDAAAGB0tjAACMAAC4B0wdAAACAAAeB0zDAAAGAAIOB1MdB03bAAAAB1LPB06DAAASB1KjB1JXB0-nAAACB1IfB1HZB1GpB1FlB1ErAADeAADqAADoAAFCAADiAADkAAAuAAC4AABqAADEB1dnB1UVB1RdAAACB1TjAACMAACEB1YLB1XjAACMAACEB1cXB1bdAAACAADEAAAuB1vPB1kVB1hbAAA4B1jXAABaAADMB1mLAAAWB1uDB1tXB1sdB1rbAAAAAADIAADEAAAuAACOAABAB_KDB5bRB3chB2xTB12NAACcB14PAAAYB16nAAB0B2oVB2PLB1-bAAISB2AXAAAuB2CdAADEB2EZAADiB2GfAADkB2IjAACaB2KlAAEuB2MpAADmB2OrAAFWAADeB2bbB2SXAAIAB2UrAAFUB2WpAADmB2YZAACeB2adAAAAAAGKB2nfB2elAAEuB2gdAAAkB2mXB2jZAAAaB2ljAACaAAGIAAGGAAEUB2ubB2rXAAIAB2tZAACeAABEB2wlAAEuAAHaB2zPAAAYB3PbB22nAAB0B26VB25LAAISAABWB3OfB29XAAIAB3NZB3ANAACcB3MlB3DdAAAAB3LLB3GjAACGB3IpAADmB3KrAAIUAACCAABWAAB8AABEAABsB3bVB3SnAAB0B3aLB3VXAAAuB3ZZB3YlAAEqAAB8AAFeAABWAAC0B40TB31bB3gPAAAYB3sVB3jLAAISB3lNAACcB3rnB3odAAAAB3qlAAFMAAEWAABAB30fB3vXAADsB3xNAACIB3znAACQAABAAADYB4VnB4QVB4LLB36dAAACB38fAACQB3-XAAAuB4APAAAYB4CjAACMB4EZAADiB4GlAAFMB4IpAAFQB4KrAAFOAADeB4NPAAAYB4PfAACQAAEUB4SdAAACB4UfAACQAACAB4lVB4gLB4ZXAAAuB4bdAADEB4dNAACcB4fPAAAYAABAB4iNAACcB4kPAAAYAABAB4nNAACcB4zLB4ylB4xZB4wfB4tXAAAaB4vPAAAYAABAAADYAADUAAHaAADIB5GVB5FLB44PAAAYB46bAAISB5CnB49NAACcB4_dAAACB5BfAAIQAAEmB5ENAACcAABAAABWB5INAACcB5aLB5LPAAAYB5ZbB5YnB5PdAAAAB5XfB5SXAAIAB5WZB5VjAACGAAC2AABEAACAAABAAAC0AABWB9lTB7AhB6RPB5gNAAASB6GVB53LB5knAAB0B5mbAABqB5oXAAFwB5qZAADiB5sdAAHAB5ufAADkB5wjAACaB5ylAAF2B50pAADmB52rAAG-AADeB55nAAB0B6BbB58XAAIAB5-jAACaB6AlAAF2AAG6B6DjAACaB6FlAAF2AAG6B6MbB6JdAAAAB6LfAAEmAACAB6OnAAB0B6QlAAF2AAHaB6TnAAB0B6zVB6ebB6bLB6YNAADGB6adAAAAAAAUB6dpAADmAAEiB6sLB6rXB6iNAABwB6qdB6lZAAAqB6nfAAAsB6pjAACaAADCAAAUAAFgB6ydB6xfB6wpAADmAAEiAAEUAAAUB63bB62dAAAAAAAUB6_LB6-dB69XB68lAAFqAAHaAAFgAAAUAABqB8gVB7jLB7QPB7FNAAASB7HdAAHAB7PnB7KfAABsB7MXAAFwB7OjAACMAACEAAHIB7WNB7TXAABwB7VbAADGAAFgB7inB7ZdAAACB7fXB7cZAAAqB7ebAAIAAAAeB7hjAACMAACEAABAB77NB7mPAAASB7wbB7tnB7qdAAAAB7sfAACIAAFIB7vfAACIAAGAB70nB7zdAAACAAAeB76dB75fB74pAAE8AAEiAAEUAAAUB8JnB8CbB7_dAAAAB8BjAACMAACEB8GPB8FlAAB8AAEWB8IdAAACAAAeB8fPB8ObB8NdAAAAAAHIB8elB8ddB8cXB8bZB8afB8ZjB8YpB8XrAADeAAHGAAEAAACEAAHEAAHKAADMAAHIAAEWAABAB86bB8nNB8kdAAAAB8mfAACIAACAB83nB8qdAAAAB82fB8tXAAIAB81LB8wPAABsB80ZB8zjAACGAACEAABEAAAuAACAB85dAAAAAAHIB9EnB89dAAACB9DLB9CPB9BfAABsAACAAAAeAADEB9gLB9PNB9IPAAASB9OdB9NZB9MXAACuAAFgAADUAAAUB9fXB9edB9dpB9cZB9bfB9ajB9ZlB9YrAADeAAHSAAHaAACEAADYAADUAAEAAAHIAADMB9kNB9jPAAASAABqAADIB-pVB-EhB93PB92LB9rXAAFwB9tnAAB0B9vbAABqB9xjAACaB91ZB90lAAGgAAAgAAAaAABWB95nAAB0B99bB98dAAAAAAAUB-DfB-CXB-BlAAFqAAB8AAFgAABsB-cNB-HPAAASB-RbB-OnB-LdAAAAB-NLAADGAABWB-QdAAAAAAAUB-bdB-UnAAACB-afB-ZXB-YLAABwAABWAAFgAABsAAAeB-gnB-fjAACMAACEB-oPB-nLB-kXAAFwB-mbAABqAADMAABWAABAB_JdB-sbAAAAB_IXB-vnAAACB_HPB-2hB-zjAACaB-1lAAFqAAFkB-4NAAASB_GLB_FZB_EfB_DlB_CrB_BjB_ApAADeAAEAAACEAADcAADaAABmAABGAABWAAC0AABKAAGWCFCVCDJLCAgRB__TB_inB_RPAAAYB_TfAACQB_VbAAISB_XlAAFMB_hhB_adAAACB_cNAABOB_eZAADiB_gXAAAuAAAKAADoB_kbAAISB_8hB_nXAAAuB_pdAADEB_3NB_sjAACEB_upAAEAB_wZAADiB_yfAADkB_0lAADaB_2rAADcAADeB_5PAAAYB_7ZAADiAAAKB_-ZAADiAAG2CABPAAAYCATnCAEbAAISCAIhCAHNAABOAACOCAKdAAACCASNCANXAAAuCARZCAQfAAIQAAEmAAAoAACOCAfhCAWbAAISCAeNCAZXAAAuCAdZCAclAAECAAB8AAFeAACOAAIOCCQTCBPPCAwnCAldAAACCAnfAABsCAvNCAqhAABACAsZAADiCAulAAB8AADoAAIWCBKhCBDNCA0XAAFwCA2ZAADiCA4dAAHACA6fAADkCA8jAAFmCA-lAADaCBApAAFaCBCrAADcAADeCBFbAABqCBHXAAFwCBJZAADiAACWCBMbAABqCBOZAADiAAG2CB1nCBihCBXNCBUbAADICBWdAAACAAAeCBZdAAACCBfXCBcZAAAqCBebAAIAAAAeCBhZAADiAACWCBkdAAACCBqXCBnZAAAqCBpjAACMAACSCByNCBxbCBuZAADiCBwjAACMAACSAAAeCB0ZAADiAACWCCHhCCGdCB5fAAAsCCFNCB8ZAADiCCCXCB_bAAAACCBjAAByAADCCCEbAAAAAAFgAAF6AAAUCCPNCCKZAADiCCOdCCNfAAAsAAHOAAAUAABACC4hCCfPCCeNCCVnAABACCXXAAFwCCdZCCajAAFmCCclAAECAAAgAAAaAACOCCpnCCmbCCjdAAAACClNAADIAACOCCodAAACAAAeCC3dCCsbAAAACC2fCC1XCC0ZCCzlCCyNAAECAACOAAB8AAFeAAFgAABsAAAUCC8nCC7jAACMAAC4CDIPCDHNCDGjCDBbAABqCDDXAAFwCDFZAAGcAAAaAAC4AACOAAIOCEVhCEUNCDxRCDwTCDPnAABOCDbbCDSPAAAYCDUXAAIACDWrAADcCDYZAACeCDadAAAAAAGKCDdPAAAYCDvfCDgpAAEACDijAACECDkdAAAkCDqXCDnlAAAgCDpZAAAaAAGICDuZCDtlAADaAAGGAAGIAAEUAABWCETTCEAPCD1nAABACD7bCD4fAAEmCD6dAAAAAAFICD9jAAFmCD_lAADaAAG6CEKnCEHbCEEdAAAACEGfAABmAAFICEJdAAACAAAeCESdCENbAAAACERfCEQpAAIMAAEiAAEUAAAUAABWAAAGCEhnCEgTCEdRCEaPAAAYCEclAAFMAADoCEfjAACMAAFKAABWCEnRCEmTCElPAAAYAAEIAABWCFBNCFATCE_PCEubCEtdAAAAAAEMCE-jCE9XCE8dCE7ZCE6fCE5lCE4pCE3rAADeAADqAAHMAADoAAHOAAG2AAEMAAHCAAFKAAEIAABWAAAGCHYTCFpRCFSnCFJbCFIZAACeAADUCFLPAAAYCFRNCFOhAABOCFQlAAFMAADoAAGMCFWbCFVZAACeAADUCFohCFbNCFalAADaAAHaCFnLCFmlCFlfCFkZCFhXAAAaCFjPAAAYAAGMAADUAADYAAHaAAAGAAHcCGfbCF8hCF5NCFwPCFvfAAEmAADYCF2nCFzdAAAACF1fAABmAACACF4dAAAAAAAUCF7XAAIAAAA6CGMnCF_XAAIACGLZCGKLCGDdAAAACGJfCGGPAABsCGIjAACGAAA-AACAAAAuAABECGaLCGPXAAIACGZNCGYZCGXfCGUPAAEmCGWdAAAAAAAUAADYAABEAAA6CGeNCGddAAAAAADEAAAGCG9NCGyhCGnPCGknAABACGmlAADaAAHaCGxLCGsnCGrdAAACAAAeCGwdCGvlAADaAAHaAAAUAABqCG8nCG1dAAACCG7LCG6lCG5PAAB8AAAeAADoAADEAAHcCHXLCHCnCHBdAAACAAHWCHWhCHVdCHUXCHTPCHSjCHRZCHQfCHPlCHOpCHNrAADeAAHSAAHUAAHaAADYAADUAAHYAAGMAAA6AAHWAAHcAAAGCIeLCIHRCHyhCHxNCHePAAAYCHwbCHhnAABOCHjXAAIACHvZCHufCHnjAACECHtlCHqdAAAACHsrAAGsAACCAAB8AABsAABEAAC0AACOCICnCH1PAAAYCIBbCIAZCH5dAAAACH_fCH8XAAFECH-jAACGAAA-AACAAADUAAC0CIGbCIFPAAAYAAIOAAHcCIddCIWhCIVXCIMbAAAACIUPCITNCIQnAAACCISlAAFoAAHaAACOAAC0AABKCIcNCIZbAAAACIbnAAACAAHcAACOAAGWAABWCdbTCPGRCL5VCJ4LCIlBAACYCJThCI4NCIznCIqPAABACIsXAAAuCIudAADECIwZAADiCIybAADIAAAQCI1ZAADiCI3dAADEAABkCI6dAADECI8ZAADiCJSnCJBPCJAbAABqAAAQCJRDCJElAAEuCJQbCJHpAADmCJJjAACaCJLXAAAuCJNfAADkCJPrAAFWAADeAAAQAAASAABkCJxnCJcPCJXdAAAUCJZbAABqCJbZAADiAAAQCJeZAADiCJqDCJhNAACcCJjdAADECJplCJmXAAAgCJojAAFkAAGOAAEKCJwbCJtdAADECJvjAAIIAACSAAAQCJzZAADiCJ3DCJ2dAADEAABkAAB0CK6hCKfNCKUnCJ9DAACcCJ_PAABACKTBCKCZAAEsCKEfAABmCKGXAABaCKIdAADOCKKlAADaCKSbCKNpAAEACKPjAACECKRrAADcAADeAAAQAAAWCKcBCKXZAAEsCKZDAACcCKbfAAGEAABiCKelAADaAACyCKvBCKiZAAEsCKsnCKnDCKmbAAHcAAAQCKrPCKqbAAEwAAAQAAASCKufAAGEAABiCK5PCK0nCKzDAAIYAAAGCK4DCK3lAAEuAACyAAAGAAAWCLUBCK9ZAAEsCLTbCLAPAAEwCLCfAAFsCLSnCLNDCLGNAACcCLMlCLJXAAAgCLLjAAFkAAGOAAEKCLRlCLQjAAFkAACSAADoAABiAAAQCL0nCLzPCLkbCLZdAAAUCLbfAABsCLdlAAB8CLjDCLgZAAFeCLiNAACcAAEWAADoCLwDCLvZCLoXAAAaCLqfAABsCLslAAB8CLuNAACcAAEWAAAQCLylAAB8AADoAAAWCL4DCL3NAACcAABcAAB0CN5BCMohCMLNCMGnCL_LAACYCMBPAABACMDDAACcCMFfAABmAAHkCMILAACYCMKlAADaAACyCMNLAACYCMdDCMUPCMRnAAIYCMTlAAEuAACyCMWlAAEuCMcnCMbZCMaXAAAaAAFuAAEEAACyCMnPCMmbCMjnCMiZAAFeAAD6CMlZAAFeAAD6AADGAAASCNePCNPnCM6bCMtdAAAUCMvLAACYCMxZAAFeCMzfAABsCM1lAAB8CM5DCM4NAACcAAECAADoCNIDCM9LAACYCNHZCNAXAAAaCNCjAAB2CNEdAAAUCNGNAACcAAByAAAQCNKLAACYCNOZCNNlAAB8AADoAAAQCNdDCNYZCNTbAAFeCNVLAACYCNXNAACcAADICNcbCNbdAAAeAABkAAAQAAB0CNgLAACYCNuDCNjNAACcCNtnCNsZCNnXAAAaCNrlCNqjAAB2AAByAAEKAAEEAABACN4nCN3ZCN2bCNzXAAAaCN1jAAB2AAGQAABqAAEEAAB0COvnCOKPCOFhCN-NAABACOEbCOBdAAAUCODfAABsAACAAAA4COJbCOIfAABsAADYAAA4COahCOPNCOOfAABmAADYCOZDCOSlAAEuCOYbCOXfCOWXAADsAAB-AADYAAA4AAASCOuZCOnDCOeNAACcCOmlCOlfCOiXAAAaCOkjAAB2AAGSAADYAAEKCOtbCOqXAAAaCOsjAAB2AAA-AAA4AADUCPFfCPEbCPDZCO0PAAEmCO-hCO5NCO4lAADaAACyCO9DCO8lAAEuAACyAAASCPCNCPBDAACcAAB0AABAAADUAAA4AABiCWGPCTDnCRgVCP7LCPiBCPVhCPONAABACPQdAADOCPSDAAEICPUbAABqAAA0CPXdAADOCPZbAABqCPdDCPcZAADiAAAQCPfXAABaCPhlAAB8AAAmCPkfAABsCPyhCPnNAABACPpdAAF-CPxDCPsZAADiCPulAAB8CPwbAABqAAAQAAIWCP0ZAADiCP4DCP3bAABqAAAQCP6bAABqAAAQCQfhCP-NAABACQQDCQJBCQCbAAHcCQEXAABaCQGdAADOCQIlAAB8AAAmCQLdAAHyCQPbCQOfAABsAAFIAAGkCQabCQZBCQUZAAFeCQWfAABsCQYXAABaAACWAAAGCQeBCQdXAABaAADKAAAGCRLDCQ0BCQnNCQkZAAE-CQmbAAGMAAAQCQvbCQqXAABaCQsfAABsCQulAAB8AAGmCQxXAABaCQzlAAB8AAGmCRINCQ7bCQ4fAABsCQ6dAABoAAFICRHZCRGdCQ_XAACuCRBfAABsCRDjAAE6CRFlAAB8AAG6AAGkAAAQCRKlAAB8AAEWCRVbCRSBCRPZAAFeCRRlAAB8AADoCRUlAAB8AADoCRdBCRYXAABaCRcNCRblAAB8AADoAADKCRflAAB8AADoCS4BCSNLCRwhCRlNAABACRnDAAEICRtbCRqdAABUCRsfAABsAAIWCRvdAAGCAAA0CSAbCRzdAABUCR1fAABsCR3ZAAFeCR9DCR6pAAGUCR8NAAAGAAEACR_lAAB8AADoCSKDCSDNAAAGCSJZCSGXAAEeCSIlAAB8AAGmAAAQCSMlAAB8AADoCShNCSQhAABACSYbCSVDCSUdAABoAADECSXlAAB8AADoCSeDCSdZCScXAACuAAAuAAAQCSglAAB8AADoCSzDCSmhCSldAAHyAADECSyXCStbCSqZAAFeCSslAAB8AAECCSxZCSwdAAEGAADEAAAQAAAuCS3bCS2ZAAFeAAD6AADGCTCbCS_hCS8NAABACS-fAABsAADYCTBZAAFeAADUAAA4CVLBCUODCTZLCTUZCTJVAADiCTLNAAAGCTPhCTOlAAEoAACyCTRbAAFeCTTXAAEeAADMCTYbCTXdAABUAABkAAAQCTpVCTmZCTdNAAE-CThhCTglAAE4AACyCTjbAAFeCTlXAABaAADMCTodAADOAABkCUBbCTwNCTtZAAFeCTvdAABoAABkCT4hCT3XCT2dCT1lAACwAACyAADEAAAuCUAdCT_XCT8ZAAAoCT-lAACwAACyAAAuAADECUHhCUGZCUFjAACaAAIIAAAQCUNNCUMZCULXAACuAAAuAAAQAADICVKhCUnLCUiZCUTVAADiCUbNCUWbAAFeCUYjAACqCUalAADaAACyCUdbAAFeCUhdCUgXAAEeAADKAAA0CUmdCUlbAABUAAAQAABkCU1VCUyZCUvNCUsbAAFeCUulAADaAACyCUxdAADOAAA2CU0dAADOAABkCVDNCU-bCU5ZAAFeCU9dCU8fAAEmAABiAABkCVCZCVBlAADaAACyAAAQCVJbCVIdCVHZAAFeAAD6AAA2AADGAAB0CV5VCVaLCVPZAADiCVThCVSfAADkAABiCVZDCVYdCVXfAAAsAABiAABkAAB0CVshCVrdCVmNCVljCVgDAACaCViZAACqCVklAADaAACyAACsCVqDCVpjAACaAACsAAAGAACoCV4DCV3NCV2dCVxbAABoCV1ZCV0jAAE6AACsAAAQAACoAABcAAB0CWFbCWEdCV_hCV-fAAEmAABiCWDDCWCfAAEmAABiAAB0AAA8AAA4CYuVCXThCW-LCWvXCWaNCWNBAABaCWPZAAAqCWXnCWSfAABmCWUDAABwCWWbAADIAAAQCWZfAADkAABiCWcBAABaCWkdCWjDCWgnAAHyCWifAAAsAABiAAASCWunCWtDCWoZAAAqCWsbCWrfAADkAAAiAAAQAAASAAAUCWzNCWyZAADiAAHoCW5dCW4DCW3fAAAsAAHqAAASCW9DCW8ZAADiAAHoAAASCXSBCXPnCXGDCXDXAABaCXFbAAHcAAFgCXONCXJXAABaCXNbCXMZAABGAAHoAAFgAAASCXRdAADOAAAUAAAWCYHDCXiNCXbLCXYXAABwCXaZAADiAAHoCXhBCXeZAAE-CXgXAABaAAHoAAAWCYGnCX5XCX2LCXnZAAAqCXpBAABaCXxdCXsfAAAsCXwjCXvlAAC6AAEKAACECX1bCX0fAADkAAAiAAAQCX4BAABaAAAWCYFlCYEZCX9LAADiCYDBCYCbCYBjAAGaAACEAAFgAAAWAAHoAAAcAABACYtnCYcXCYZLCYMZAAAqCYYNCYXbCYQBAABaCYSfAADkCYWjCYVlAAC6AADoAACSAAAQAAASCYbBAABaAAAWCYsNCYrbCYqlCYjLCYifAADkAAHqCYpBCYoZCYnjAAGaAAF4AAHoAAAWAAAcAAFgAAASAAB0CcGBCapLCZyhCZPNCZAnCY1DAAAGCY9XCY4ZAAEeCY6fAABmCY8dAAH-AAAiCY_fAABmAAHqCZKZCZDjAACqCZFXAAEeCZJfCZIpAAFiAAEiAABiCZOXCZNlAADaAACyAAHoCZxDCZeXCZTlAAEoCZdnCZWZAAEeCZYdAAHyCZcbCZbfAAH0AAAiAAAQAACyCZsnCZhdAAHyCZrbCZqZCZljAACaCZpfCZolAAEoAAAcAAAiAAHoAAAeCZwZCZvlAAEoAAAcAAHoAAASCaMDCZ1NAAAGCaLnCaCXCZ5ZAAEeCaBbCZ8fAAH0CaAjCZ_lAAHmAAEKAACEAAAQCaKlCaJZCaIfCaHjAAHsAACEAAHqAAHoAAAcAABACaonCabXCaaNCaRZAAEeCaZbCaUfAAH0CaYjCaXlAAHmAADoAACSAAAQAAASCanNCamlCalbCakZCajfCaijAAHsAAF4AAHqAAHoAAFgAAAcAAASAAB0CbnnCa8hCa1NCa0XCazZCawDAACuCayfAABmAAHkAAEEAAAuCa7DCa6XCa5dAAHyAADEAAAuAAASCbSDCbRXCbCNCbBZAACuAAEECbQZCbPdCbOpCbNfCbMjCbLlCbKrAADeAAHeAAEKAACEAAHkAAEAAADEAAEEAAAuCbmNCblXCbkbCbjZCbidCbhfCbgjCbflCbepCbdrAADeAADqAAHiAADoAAF4AAHkAADEAAEEAABqAAAuAAASCb5NCb4fCbvhCbudCbtpAAIMAAEiAAAUCb3DCb2dCb1XCb0ZAACuAAEEAAAuAAAUAAB0AABiCcFDCcEhCcDdCcCXCcBfCcApAADmAAEiAABiAAAuAAAUAABAAAASCdaLCc9nCc8XCcThCcONCcNfAABmAADYCcSDCcRdAAHyAAHgAAASCcpDCcYNCcXZAACuAADUCcodCcnZCcmbCclfCckjCcjlCcipCchrAADeAAHeAAEAAAEKAACEAADYAAA4AADUAAHgCc7NCc6bCc5dCc4ZCc3fCc2jCc1lCc0pCczrAADeAADqAAHiAADoAAF4AADYAADUAAHgAAA4AAASAAAyCdZdCdOhCdNXCdMfCdFNCdEpAAIMAAEiCdLbCdKDCdJpAADmAAEiAAASAAA4AABiAAAyCdYDCdXXCdWNCdVfCdUZAACuAADUAABiAABAAAAyAAB0AAAUAAAWChDRCfSVCefhCdunCdtPCdoLCdjBAACYCdlNAABACdnDAAIYAACOCdqDAAIYCdsNAABAAACOAACKCeKBCd9DCdyNAACcCd8PCd1bAAEwCd3XAABaCd7ZCd6lAAE4AACyAAAQAACKCeJPCeAbAAEwCeINCeDLAACYCeHZCeGlAAEyAACyAAAQAACOAACKCeeLCedPCeObAABqCeWNCeRXAAAuCeVZCeUlAAECAACyAAAQCecDCebZCealAAEqAACyAAAQAACOAACKAABWCfRPCfMnCe1LCekbAABqCemdAAAUCesDCepNAACcCerpAAEiAAIaCe0NCevXAAAuCezlCeypAAEiAAH4AAAmAACOCfLBCe4bAAEwCe-DCe7NAACcCe9pAAEiAAIaCfKNCfBdAAAUCfJZCfEXAABaCfIlCfHpAAEiAAH4AAAmAAAQAACOAABWCfQNCfPDAACcAAB0AABCAACKCgQBCfVLAACYCgPPCf8nCfdhCfaNAABACfcDAAIYAACOCftNCfsbCfhdAAAUCfjDAACcCflXAAFgCfrZCfqfCfpjAADCAAC-AAAsAAAqAAE2Cf7DCf6ZCfxdAAAUCf5fCf4bCf1XAAFgCf3jAADCAAByAAE2AAAsAADiAACOCgGNCf_DAACcCgFhCgEdCgDbAAAeAAE2AAE0AAB0CgOhCgNDCgMdCgLbAAAeAAE2AAE0AACOAABCAACKChCPCg1nCgYhCgVNAABACgXDAAIYAACOCg0bCgzLCgcdAAAUCgoDCgfNAACcCgnfCgiXAAFgCgmZCgljAADCAAC2AABEAACACgyZCgxfCgwrCgtXAAFgCgvjAADCAAA-AACCAACAAADUAABWAAA4ChBLCg8hCg7bCg6dAAAeAAA8AAA4ChADCg_NAACcAABCAAB0AABWAACKCkrnCisVCirPChehChTBChQDChLLAAEIChNXAABaChPbAAHcAAEYChSNAABAAACOChdLChWNAABAChcDChZdAAF-ChbfAAF8AAAkAACOAABWCiMDChvNChoBChjLAAAGChlbAAGMChnXAABaAAEYChuLChrXAABwChtbAABqAAEYAABWCh9BCh8pChzLAAGYCh1XAABaCh7lCh6ZCh5bAAFYAAEYAAAaAAAgAAEACiLLCiAbAABqCiKXCiJpCiIjCiFdAAF-CiHfAAF8AAAkAACEAAEAAAEYAABWCiqNCiZBCiWbCiRLAABqCiVjCiUpAAFYAAFSAAC4CiYXAABaAAEYCipLCicbAABqCioXCinjCimpCilrCiidAAF-CikfAAF8AAAkAADqAAFSAAC4AAEYAABWAACOAACKCj0BCjBLCjAPCi1hCiyDAAEICi0NAABAAACOCi7NCi4DAAAGCi6pAAGYAAFSCi_DCi-pAAGYAAEAAACOAACKCjzPCjyXCjLhCjKdCjHDAAHyCjJNAABAAACOAADECjhNCjgdCjRDCjQbAABoAAE2CjfbCjejCjdfCjcZCjblCjapCjZrAADeAADqAAFSAADoAADiAADkAAC4AAE2AADECjxDCjwZCjvdCjupCjtjCjsfCjrlCjqrAADeAADcAADaAADkAACEAAEAAADEAADiAACOAAAuAACKCkqLCkpPCkoXCj_hCj-dCj7DAAHyCj9NAABAAACOAAGWCkVDCkUdCkFNCkEbAABoAAA4CkTjCkSpCkRbCkQZCkPfCkOlCkNrAADeAADcAADaAADYAADUAAA4AAEAAACEAAGWCknNCkmbCkldCkkZCkjfCkijCkhlCkgpCkfrAADeAADqAAFSAADoAAC4AADYAADUAAGWAAA4AACOAABKAACKAABWCmXPClaBClNhClMdCkxVAADOCk5LCk4jCk1DAACaCk3NAAEQAACOAACiClLbClKXClJjCk-DAACaClIfClHZClGlClFpClErAADeAAEcAAEaAACyAADiAABiAACiAAAuAAE2AAFAClZNClYDClXdClSVAADOClULAAAGClWbAABoAAE2AAFAAAB0AABCCl4VClrhClqLClpdClojClhDAACaCllXClkNAAByAACOClnbAABqAAEYAACiAAFAAABWCl3NCl2DCl1LCl0dClxbAABoClzXAABwAAEYAAFAAABWAAB0AABCCmWLCmVdCmOhCmNXCmMfCmLbCmKjCmBDAACaCmJZCmIlCmHpCmGrAADeAAEcAAEaAACyAADUAACiAAA4AABiAABKCmUDCmTNCmSbAABoAAA4AABCAAB0AAA8AABWAACKDDwTC2hRCvAdCqDVCmeLAADECnaPCmhnAAAUCnHFCm4hCmlbAAAeCmrNCmojAACECmqlAADaAAGwCm1XCmuBAAAyCm0DCmxlAAAgCmzjAAF4AAGwAAAGCm3fAAAkAAFyCm6bAAAeCm8BAAHgCnCDCm_NAAASCnBfAAAkAAHECnGZCnFfAAAkAAHOAAG2CnJbAAAeCnThCnSjCnRXCnONAACECnQZAAAaAAAQAAIAAACMCnZDCnYZCnXXAAAaAAIAAAAQAAB0ComhCnxNCnenAAHICnuFCnhpAAEACnrXCnklAAAgCnqBCnnDAAA6CnpjAACEAAGwAAGYCntfAAAkAADQCnwpAAEAAAFQCoRFCn0fAAAkCoKBCoHXCn-DCn5bAAA4Cn7jAAA-Cn9ZAAAaAADuCoAZAAAaCoGjCoDlAAAgCoFnAAA8AAF6AADuCoJbAAA4AAFyCoQpCoPDCoObAAH4AAEUAAAGAADQCoTfAAAkColnCoeXCodBCoYZAAAaCocjCobDAAA-AAASAADuAAAWCokbCojBCoiDAAHcAAASAAAWAAFyAABiCpiFCpRDCpCBCoxNCosbAAA0CouXAAA6CowfAAAkAAFyCozfAAAkCo9XCo2ZAAAaCo8jCo5lAAAgCo7nAAA8AABAAADuCpBZCpAbAAA4AAFyAAAICpINCpFfAAAkCpHbAAA0AAEUCpKfAAAkCpQnCpPjCpOlAAFkAAEWAAEQAABACpZBCpUfAAAkCpYjCpXlAAFkAADoAACaCpbfAAAkCphnCpgjCpflAAFkAADoAACaAAEICp8NCprDCpqBCpnXAAA6CppbAAHWAAIAAAAWCp7nCp0XCpzjCpypCpxlAAAgAADoAADmAACaCp6lCp5bCp4jAAFkAACaAAIAAABMAAB0CqCnCqBjCqAlAAFkAAEKAAFmAABACtBXCrgbCqHPAAAeCq1hCqcNCqLnAADMCqZFCqOfAAAkCqQlAAAgCqSZAAAaCqYBCqVDAAA0CqXjAACEAADuAADUCqbfAAAkAABiCqefAAAkCqsFCqrBCqiLAAGkCqoDCqllAAAgCqnpAAH4AADQCqqZAAAaAAD6AADYCq0nCqzLCqyBCqxDAAEMAAASAADYAAHkAABiCrNFCq4fAAAkCrEDCq7NAAA0CrDBCq-LAAGkCrAZAAAaCrClAAAgAAECAADYCrMBCrHLAAGkCrLjCrKlAAAgAADoAACaAADYCrPfAAAkCrfnCrSZAAAaCrejCrVlAAAgCrdLCrcBCrbDCraNAAAGAAEKAADoAADUAAEEAADuAABiCsCnCrxhCrkNAAHICrmPAAAUCruBCrtLCrqFAACoCrsDAAEMAAASAABqCrwZAAAaAADUCrzZAAAaCsBBCsAFCr3LAACoCr7DCr6PAAAUAABqCr_jCr-lAAAgAADoAACSAAAQAADUCsyFCsZhCsGlAAAgCsYBCsXjCsKNAACECsQDCsNPAAF4CsPLAAFKAABqCsWLCsTfAAAkCsVPAAAWAAF6AAIGAAGwAAHaCstBCsqDCsjLCseZAAAaCsgNAAAGCsiPAAAWAABACslfAAAkCspPCsoNAAASAADIAABqCssZAAAaAAG2CsxDCswfAAAkAADYAAHcCtABCs7hCs6jCs3NAACECs5fAAAkAABiAACMCs_DCs-ZAAAaAAAQAAB0AAA4Cu_BCuYFCtvhCtYNCtHnAAHICtJjAACECtVbCtMDAAA0CtOfAAAkCtUZCtRLAACUCtTPAAAeAAF8AAAICtXfAAAkAAFyCtgLCtbnAACoCtdbAAGkCtffAAAkAAFyCtuDCtnPCtkfAAAkCtmbAAAeAAFyCtpfAAAkCttbCtspAAH4AADQAABqAABwCuJDCt4LCtznAACoCt1bAAGkCt3fAAAkAAFyCt-PCt7fAAAkCt9bAAAeAAFyCuAfAAAkCuIbCuDNAAA0CuHjCuGZAAB2AAAIAAByAABqCuPLCuMnAACoCuOfAAAkAAHOCuXlCuSfAAAkCuWNCuVjAAFkAACaAABwAABMCumhCujnCucPAAAUCueNAAHICuiLCuhDAAEMAAASAAFwCulfAAAkAABiCuuPCupnAAAUCutDCusbAAAeAAIAAAB0Cu4DCu3LCuyNAAAGCu2lCu1jAAFkAAFmAABMAAFwCu-NCu9lCu8jAAFkAACaAABMAAASAABaC00FCzBBCxQhCvzNCvWDCvHPAAASCvJLAAAGCvPbCvMXAADKCvOfAACIAABSCvVfCvSjAACECvUlAADaAAGwAABSCvyfCvZnAABmCvpXCvkVCvdLAAAuCvfPAAAyCvhlAAAgCvjjAACEAAGwCvmlAAAgCvojAACEAAGwCvxZCvsjAAB2CvupAAEACvwlAADaAABMAAAIAABSCwVPCwIDCv3LAAAWCwHfCwAXCv7bAADsCv9lAAAgCv_jAAF4AAGwCwGZCwDjAAB2CwFlAAF2AABMAAAIAABSCwUfCwLVAAG8CwNLAAAWCwTXCwQbAADsCwSZAAAaAAD6AABwAABSCwhLCwgfCwZbAAH8CwfDCwcjAAFKCwelAAEoAAGwAABoAABSCw_DCw-fCwxVCwsXCwnbAAA4CwpjAAA-CwrZAAAaAADuCwwZCwvlAAE4AABMAAAICw1XCw0bAADsAABqCw9ZCw8bCw5pAAF0Cw7rAAIUAABQAABqAAAIAABSCxFXCxEfCxDbAADsAABoAABSCxPVCxOfCxNZCxMlCxLbAAA4AABoAABMAAAIAABSAABwCygDCyffCxwVCxVLAADkCxXPAAG8CxlXCxaNAAA6CxcZAAAaCxebAAA4CxkjCxhlAAAgCxjnAAESAABAAADuCxvZCxoNAAE-CxqjAAB2CxulCxtnAAESAABAAABMAAAICx6PCxzbAAEmCx1nAABsCx3LAAAWCx5NAAASAADICyQLCx9bAAH8CyDjCyAnAABuCyCNAAAGAABACyHXCyGZAAAaAADuCyPZCyOlCyLNAAAGCyNnAABuAABAAABMAAAICyUXCyTbAADsAABqCyYjCyXZAAB2AAAICyeNCydZCycbAACIAABqAAAIAAByAABSCzAfCynPCykVAAG8CymnAABsAAHyCyzLCyuZCyrVAADiCytjAAB2AACaCyyjCyxnAABuAAHyAACSCy5XCy4jCy3lAAAgAADoAACaCy_lCy-ZCy9jAAB2AACaAAAIAABMAABSC0zVC0IhCznPCzcNCzbfCzInAABACzQXCzLbAADsCzNlAAAgCzPjAACEAAGwCzSDAAASCzaZCzVjAAB2CzXpAAEACzZlAADaAABMAAAIAABSCzmfCzfLAADkCzlDCzilAAF2CzkjAAF4AAGwAAAGAABSCzxLCzqXAAAuCzuNCztfAADkAABSCzwfAADkAABSCz9NCz8fCz1pAAEACz7bCz4XAADsCz6nAABmAAGCAABUAABSC0HbC0GfC0BXAADsC0FDC0EnAAB0AAGCAAAGAABSAABUC0OLC0LXAAAuC0NfAADkAABSC0cPC0XDC0WfC0TNAAASC0VnAABsAAH-AABSC0blC0anAAB8AAHyAADoC0ynC0tDC0sbC0jXC0ifAADsAABSC0rfC0mNAACIC0qjC0plAAFkAABMAAEQAABSAABUC0xjC0wlAAFkAADoAACaAAGCAADOC2gnC2fbC06PC05fAABsAABSC10VC1XhC1ENC0_LAADIC1BXAADMC1DZAABGAAAIC1MLC1HXAAAuC1JjAAIIC1LZAADiAAAIC1QXC1PfAADsAABSC1WZC1VBC1UDAAHcAAASAAAWAAAIC1jjC1aLAAIIC1clAAFkC1iNC1hDC1gBAAHYAAAWAADoAAEKC1zNC1yDC1rXC1oLAAAuC1qBAAA6AAAWC1xZC1uLAADiC1wBAAE-AAAWAAAIAACaAAFmC2eBC2LhC2ANC15XAADMC1_LC18jAACEC1-fAABmAABSAAFwC2KLC2JDC2EXAAHCC2GjAAFKC2IlAAEoAABMAAASAAHAC2TXC2QjC2PfAADsAABSC2SZAAAaAADuC2dLC2clC2XjAAFkC2bDC2aNAAAGAAFmAACaAABMAAFwAADOAAAAAAACC_vFC6IVC4HhC3aPC2_LC2ofAADkC20DC2rZAADiC2tNAAASC2vlAAF2C2zXC2yjAAGQAADuAAAIC22ZAADiC2-NC29XC26lAAC6C28jAAByAADuAAAIAACcC3ZBC3ODC3DNAAASC3FbAAA4C3HfAAG8C3JZAAFGC3NXC3MjAAA-AADuAAAIC3QfAAG8C3YNC3TZAAFGC3XXC3WjAAGSAADuAAAIAACcAACYC3oLC3dfAADkC3fZAADiC3nbC3mnC3jDAAB0C3lNAADIAACcAAGuAAG4C4GBC3rbAAA4C3vnC3udAAA8AAAeC4FdC4EZC35NC34fC31lAADaC33pAAIMAAEiAAGuC4DfC4CXC4BDC3-jAAA-C4AlAAE4AAGwAACcAAFgAAGuAAG4AAAUAACYC5NLC4gPC4LfAADkC4XDC4ONAAASC4QZAADiC4WlC4VdC4UXAAC6AAAIAABSAAD8C4ZZAADiC4fNC4elC4dnAAB8AAHOAADoAACcC48DC4pNC4kbAADGC4odC4nZAADiAAG4AAAeC47nC4sfAADkC40XC4zdC4wZAAAqC4ylAAC6AAD8AABSC46bC45lC44ZAADiAAAIAABMAAFgAABAC5MnC4_ZAADiC5LNC5CfAADkC5KXC5JjC5IdC5HrAAC8AADqAABSAACSAAAIAACcAAIYC6HBC5uDC5fPC5SNAAASC5UfAAG8C5elC5XZAAFGC5ddC5abAAA4C5cnAAA8AAG0AABSAAD8C5lNC5ibAAA4C5kZAAE-AAG4C5tnC5obAAA4C5sXC5rdAAA8AAAeAAFgAABAC58PC5xfAAG8C57NC50ZAAFGC56jC55nC54lAAB8AADoAAHOAACSAACcC6GnC6FNC6AbAAA4C6EXC6DdAAA8AAAeAAFgAACcAAIYAACYC9yBC7pLC60hC6NPAAAWC6bbC6UNC6RnAABcC6TfAAH8AAGuC6aDC6XnAAB0C6ZfAAH8AAGuAACcC6jNC6enAABcC6ifC6hrAADcAAGyAAGuC6zdC6yZC6nnAAB4C6xfC6wDC6rlAAEoC6vXC6ujAAH6AAGwAABMAACcAAGuAAG4AAAeC7ODC63NAAAGC65PAAAWC7NnC7GbC69fAABuC7FlC7EdC7BZAAB4C7DXAAD4AAAIAABSAAD8C7MXC7LdC7KZAAB4AAG4AAAeAAFgAABAC7QPAAAWC7onC7nNC7gbC7VZAACUC7fjC7YfAABuC7eXC7ddC7clAAD4AADoAABSAAAIAACSC7mXC7ldC7kZAAB4AAG4AAAeAAFgAACcAAIYC8dhC8GPC73NC72fC7vnAABAC7xbAAEmC71ZC70jAACqAAIIAAD0AAD2C8FDC78bC77ZAAFeAAD0C8EfC7_nAABsC8DZC8CjAAHwAAIIAAD0AAD2AACcC8cbC8bfC8QNC8LnAABmC8PdC8OpAAIMAAEiAAAUC8aDC8ZdC8YXC8VpAAH4C8XnAAB0AAEiAAAuAADEAACcAAD2AABqC9PNC82PC8hDAAASC81ZC80fC8zlC8mbAAEmC8onAABsC8ydC8xpC8wjC8vXC8urAADeAADqAAAuAACaAADmAADEAADoAAD2AAD0C9ObC87DC86fAACIAAD2C9NnC9MZC9LlC9KdC9JpC9IXC9HfC9GjC9FrAADeAADqAACaAAD2AAAuAADmAADEAADoAAD0AAIYAABqC9xDC9cPC9bXC9aZC9ZdC9WbAAAoC9YnAAEGAADIAADEAAD0AAAuC9wnC9vbC9uXC9tZC9sdC9rpC9qjC9pfC9olC9nrAADeAAD-AAD8AAD2AACEAAEAAADEAAD0AAAuAABqAABAAACcC_uLC-hhC-ObC-NZC94PAAFeC-MfC-BNC98nAABGC-AdC9_pAAIMAAEiAAAUC-LDC-KdC-JXC-GpAAH4C-InAAB0AAEiAABaAADOAACcAADYAADUC-gPC-XNC-WfC-TnAABAC-VlAADaAAHaAADYC-fDC-alAAF2C-eXC-drAAG-AAHSAABMAACcAAEwC_RDC-6bC-5ZC-4dC-pNC-oXAADwAABaC-rPAAFeC-3lC-2pC-1fC-0XC-zjC-yrAADeAAD-AACEAABaAADYAAEAAAD8AADOAADUC_QPC_PXC--NAAASC_OdC_NZC_MpC_LlC_EnAAB8C_KrC_JfC_IjAADeAACEAADYAAD-AAD8AAEAAADUAADOAABaAAEwC_tNC_sZC_rdC_kbC_jXC_YPAAAoC_ifC_hpC_gjC_flC_erAADeAADqAADoAACaAADmAADYAABaC_qXC_pnC_oPAAEGAAEwAAHcAABaAADOAADUAACcAACYDDvPDCEnDBHVDAUhC_9LC_2fAABsC_4bAABqC_8XC_7ZAAAqAAAQAAFyC__NAABADANbDACfAABsDAMdDAFZAAFeDAHlAAB8DALBDAKDAAHcAACcAACYAABSDATXDASdDARZAAEGAAAQAAAAAAIADAibDAXLAABqDAZlAAB8DAhNDAgDDAdfAABsDAfBAAGMAACYAADoAAD8DA2DDArLDAmfAABsDAqXDApZAAAqAAAQAAFyDAzNDAyZDAxdDAwXAAEGAAIAAAAAAAAQDA1lAAB8AAD8DBGNDBFXDA8LDA7ZAAAqAAAQDBEjDBDdDBCpDBBZAAEGAAAQAADmAAAAAACaAAIAAACcDBlbDBKZAAFeDBkBDBVhDBOfAABsDBULDBRNAABADBTDAAEIAACcAAD0DBfDDBYfAABsDBeLDBbNAAAGDBdlAAB8AAD8AAD0DBjNDBilAAB8AADoAACcAADUDCDBDCCLDBthDBqNAABADBsDAAEIAACcDB3DDBwNAAAGDB2XDB1rDB0lAAB8AAD8AAD-AAIADCBNDCAXDB_pDB-ZDB9dAAEGAAAAAAAQAADmAAIAAACcAAISAAA4DDIhDCrVDCqdDCNLDCKZAADiDCMfAAAsAABiDCpjDCcbDCVNDCSZAACqDCUfAAEmAABiDCZXDCYfAAEmAABiDCbZAAFeAAAIDCoXDCjNDCipDChZAACqAAAQAAFQDCnBDCmDAAA-AACcAACYAAIAAACMAAACDDBBDC0bDCvZAAFeDCzdDCyfAAEmAABiAAACDDALDC_dDC-ZDC9lDC6NAADaDC8DAAEoAACcAACyAAAQAAAAAAISDDHdDDGbDDFZAAFeAADUAAA4AAACDDuDDDdVDDcNDDRZDDOLAADiDDQBAAE-AACYDDbdDDabDDVLAABqDDZjDDYfAAEmAABiAACMAAAQAAACAABODDnBDDmNDDhLAAAGDDlbDDkfAAEmAABiAAISAABODDtdDDsbDDrfAAEmAABiAAA4AAACAAB0AAAYDPeRDI_VDGOhDFhFDE2PDEXLDEGDDD5BAAAWDD7bAABqDD9nAAB0DD_XAAAuDEBjAAF4DEFZDEElAAGgAABMAAAIDEWNDEJnAABADELXAAAuDENbAABqDEPdAADEDEVfDEUZDETlAAECAABMAAAIAABSAACODE1BDEmDDEbNAAASDEdXAAAyDEfnAAB0DEhbAAA4DElZDEklAAE4AABMAAAIDE0NDEpXAAAyDErdAAHgDEzfDEunAABADEyZDExlAAGeAABMAAAIAABSAACOAABWDFKbDFHLDFANDE7nAADIDE9DAADGDE_dAADEAABeDFGDDFDnAAB0DFFdAADEAABeAACODFJBAAA4AABWDFgdDFNLAADEDFfBDFQnAAA8DFeXDFVNDFUlAAGmAAB8DFdfDFcZDFblDFaDAAE4AACOAAB8AAFeAABsAAGiAABWAABYDF7nDF2bDFpLDFmNAADIDFoPAABqAACKDFtNDFsPAABAAACKDF1PDFwdAAAUDF0BDFzDAAHcAACOAABWAACKDF6PDF5dAAAUAAAAAACKDGNdDGMPDF_bAAAeDGLXDGCLAAAuDGKjDGJBDGGNAACEDGIDAAA-AACOAABWAACMAAIAAACKAAACDIINDHFDDGiFDGTPAAASDGZbDGWBAAA4DGYLAADGAABWDGhdDGcLAADEDGgBDGfXAAA6AAGiAABWAABYDGybDGtnDGoLDGnPAABqAACKDGsBDGrPAAGMAACKAABWDGxdDGwPAAAeAACKAAACDHEPDG7nDG6XDG3LAAAuDG5BAAA6AABWAAIADHDdDHCXDG_LAAAuDHBBAAA6AABWAAIAAAAAAACKDH7nDHmPDHRLDHKdAAAUDHMbAABqDHQFDHPfAAF8AABSAAAADHlBDHcFDHVdAAAUDHXXAAAyDHblDHafAAESAABSAABMDHibDHfdAAAUDHhpAAEiAADmDHkpAAEiAADmAABWDHwbDHrLDHqjAAIIAACaDHvBDHuFAAA4AACKAABWDH6FDH5XDH0LAAAuDH4BDH3dAAA8AABYAABWAAGiAACKDIHFDIGPDIBLDIAdAADEAAHyDIFBDIEdAAHgAAHyAABWAAIOAAB0DIwnDIdPDIULDINdAAAUDIPbAABqDITDDISfAAF8AABSAACODIcBDIbDDIYdAAAUDIapAAEiAADWAACOAABWDIvFDIuDDInLDIkbDIjjAAIIAACkDImdAADEAABYDItBDIqbAAA4DIsfAAESAAEmAABWAACOAACKDI-FDI9DDI8PDI3LDI2dAADEAAIKDI7BDI6dAAHgAAIKAABWAABAAACOAABCDNFBDKoLDJ7hDJkFDJFPAAAWDJLnDJIDAAB0DJKNAABcAACODJVbDJQDDJPdAAGkAABeDJUNDJTdAAGkAABeAACODJjdDJifDJhXDJcNDJblAAGmAAB8DJgDDJflAAGqAAB8AACOAAGiAABsAABYDJsnDJrPDJoDAAEIDJqNAABAAACOAACKDJ6dDJ5PDJ4jDJxNAACEDJzbAAAeDJ3XDJ2DAAFKAACOAAIAAACMAACKAAACDKPFDKGDDJ_NAAAGDKBPAAAWDKFnDKEjAACsAACkAABADKONDKJPAAAWDKNnDKMjAACsAACaAAIOAACODKjnDKiPDKXDDKUNAAAGDKWpAAEiAADWDKhNDKebDKbdAAAUDKdpAAEiAADmDKgpAAEiAADmAACOAACKDKnNDKmDAAAGAAB0AABCDMAPDLbNDLadDLZXDK-hDKvnAAAUDK7FDKyDAAASDK0jAACEDK6ZDK3bAAAeDK5lAAGmAAGwAADiDK9bAAAeAAE2DLGDDLBFAAASDLDnAAAUDLFbAAAeAAE2DLInAAAUDLYFDLXZDLWfDLNbAAAeDLVjDLUpDLTlDLSrAADeAADqAADoAADmAACaAADkAADiAAB0AABgAADgDLzhDLyXDLxdDLwDDLrFDLibAAAeDLknAAAUDLmjAAF4DLqZDLplAAHuAAGwAADiDLtnAAAUDLvbAAAeAAE2AACOAADgAABgDL_DDL-dDL3nAAAUDL9FDL8XDL7bAAAeAADIAABgAABCAADgAACODNEFDNDdDMiNDMhXDMQhDMPbDMIDAAA0DMKnAADMDMOfDMNlAAGmAAB8AABsAABqDMUDDMTbAAA0AABqDMgfDMfZDMelDMdpDMcjDMbrAADeAADqAACaAADmAADoAADiAADkAABgDMwhDMvDDMuXDMtbDMsfDMplAAGoDMrnAAB0AAB8AADkAABqAABgAACODNCDDNBXDNAfDM_ZDM-lDM9pDM8bDM7jDM6rAADeAADcAACkAABqAADWAADaAADiAADkAABgAACOAADgAACKDPdLDPGFDN9hDNsbDNrdDNaDDNZXDNONAAA0DNQPAAAeDNYZDNXfDNUlAAGoDNWnAAB0AAB8AADYAADUAABaDNqNDNpXDNePAAAeDNgnAADMDNofDNjjAACEDNnZDNmlAAGmAAB8AADUAABsAABaAACOAADODN8PDN7XDN6dDN1NDNynAAAUDN0pAAEAAAFYDN5DDN4pAAHiAAFYAACOAADOAABaAAC0DOpDDOodDOFNDOCbAAA0DOEPAAASAAC0DOnXDOYPDOXpDOWjDOLnAAAUDONbAAAeDOVZDOUfDOTlDOSrAADeAADcAADaAABmAABGAACkAADWDOmbDOlfDOkjDOjlDOipDOhZDOgrAADeAADcAADUAADWAADaAACkAADYAAC0AABaAADODPFNDPEXDPDdDO8bDOvPAAAeDO7ZDO6fDO5lDO4pDO3jDO2rAADeAADqAACaAADmAADoAADYAADUDPCnDPBpDPAPAAAUAAC0AADmAAHcAADOAABaAACODPOnDPNbDPMPDPLdAAAUAADOAACKAAA4DPcdDPVhDPUbDPTPAAAeAACKAAA4DPbDDPaPDPZbAAAeAAA4AACKAAB0AAACAABWAAAw"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 6, 9), (2, 6, 10), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06695
