module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel13537MaskWindow006

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1984, 1984, 2016, 2016, 1920, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 168, 176, 257, 258, 260, 296, 304, 513, 552, 560, 578, 580, 584, 592, 1025, 1064, 1072, 1090, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088], [129], [68, 516, 1028], [130], [513], [257], [132]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24582, ⟨[(1,6), (2,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105350, ⟨[(1,6), (2,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3145734, ⟨[(1,6), (2,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081354, ⟨[(1,6), (3,6), (1,7), (3,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41065, ⟨[(1,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081449, ⟨[(1,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨49164, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 516, 1028]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49321, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨4210857, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨4210700, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨24768, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1065152, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4210890, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨4211072, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨4202506, ⟨[(1,6), (3,6), (1,7), (3,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5242890, ⟨[(1,6), (3,6), (1,7), (3,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨330, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨41280, ⟨[(1,6), (3,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4202816, ⟨[(1,6), (3,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨50464, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨297, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨4212000, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨50185, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨41350, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49536, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨4212756, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨4213318, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨17510, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2228326, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130304, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17413, ⟨[(0,7), (2,7), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨42272, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41993, ⟨[(1,6), (3,6), (0,7), (3,7), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1188864, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨81948, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨42257, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8405020, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨198, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨586, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨18444, ⟨[(2,7), (3,7), (2,9), (3,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨20492, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨2245632, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨1212704, ⟨[(1,6), (3,6), (0,8), (3,8), (0,10), (1,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1212425, ⟨[(1,6), (3,6), (0,7), (3,7), (0,10), (1,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1179744, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2130089, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 516, 1028]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2129932, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨82130, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨8405202, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨338, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨82816, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨8405888, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨17603, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1212588, ⟨[(1,6), (3,6), (2,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2130213, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨4325664, ⟨[(0,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4325548, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5243200, ⟨[(1,6), (3,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2106528, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨82758, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨8405830, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨18758, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [68, 516, 1028]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4211014, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨20806, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨2228229, ⟨[(0,7), (2,7), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33964, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨18816, ⟨[(2,8), (3,8), (2,9), (3,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨20864, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨2228419, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨396, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34080, ⟨[(0,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49445, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨1114138, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9437210, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3081, ⟨[(0,7), (3,7), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5129, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1179651, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨66585, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393225, ⟨[(0,7), (3,7), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4325385, ⟨[(0,7), (3,7), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8396826, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655369, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8519705, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9219, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨33801, ⟨[(0,7), (3,7), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨13473792, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6291732, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨6291749, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨4203808, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨40970, ⟨[(1,6), (3,6), (1,7), (3,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨82725, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨8405797, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨1589541, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (4,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨26917, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,9), (3,9)], [68, 516, 1028]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1327397, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨28965, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨4210981, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨1327488, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨1589632, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,10), (4,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨12608, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10560, ⟨[(1,8), (3,8), (1,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨652, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8397632, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨74560, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1573184, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1311040, ⟨[(1,8), (3,8), (1,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24677, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4472852, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨9312, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨2105445, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49800, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨8520480, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393504, ⟨[(0,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3360, ⟨[(0,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655648, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨67360, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5408, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨43121, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,8), (1,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2105536, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨43584, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨561, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨3616, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨43220, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4333664, ⟨[(1,6), (3,6), (0,8), (1,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4359168, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨3089, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34065, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25226, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10250, ⟨[(1,7), (3,7), (1,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12298, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1196192, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9514, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨4325765, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4333765, ⟨[(1,6), (3,6), (0,7), (2,7), (1,8), (2,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3461, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4202787, ⟨[(1,6), (3,6), (0,7), (1,7), (0,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41251, ⟨[(1,6), (3,6), (0,7), (1,7), (0,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41234, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17801, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨43026, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8406041, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2376713, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2638857, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (2,9), (2,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4211721, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24739, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨410636, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨672780, ⟨[(3,5), (4,5), (2,7), (3,7), (0,9), (2,9), (0,10), (4,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨1179814, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨17568, ⟨[(0,8), (2,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3244, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5292, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨66748, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8519868, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393388, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655532, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8519984, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨66864, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25900, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1327116, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨1589260, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,10), (4,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨1066080, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1082464, ⟨[(1,6), (3,6), (0,8), (1,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨9437520, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2106668, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1310924, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9437404, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573068, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5243084, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1320108, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8398012, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1582252, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4203692, ⟨[(1,6), (3,6), (2,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨74064, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1319945, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1582089, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (1,9), (1,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8397849, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨51410, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨4203529, ⟨[(1,6), (3,6), (0,7), (3,7), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9545, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨402752, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨664896, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8397136, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12492, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨402636, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨73948, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨664780, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8397020, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10444, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4202700, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41164, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9413, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨4203793, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49354, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨18634, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨20682, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,9), (4,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨2228384, ⟨[(0,8), (2,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2106373, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5509, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨75653, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (2,8), (3,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1582469, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8398725, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (2,8), (3,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1320325, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4203909, ⟨[(1,6), (3,6), (0,7), (2,7), (2,8), (3,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨42373, ⟨[(1,6), (3,6), (0,7), (2,7), (2,8), (3,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4202770, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4202886, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2105738, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨402442, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨664586, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (1,9), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨73754, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4464658, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9382, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨2621642, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,10), (4,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨10485978, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [68, 516, 1028]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2359498, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨5226, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162906, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨3178, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130122, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨655466, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8519802, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393322, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨66682, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33898, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4202601, ⟨[(1,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49478, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨24908, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081734, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082371, ⟨[(1,6), (3,6), (0,7), (1,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨655749, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8520581, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393605, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨67461, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨34181, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5243270, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨50499, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655683, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8520515, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393539, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨67395, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5443, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3395, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨34115, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4325699, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2132178, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨6291658, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 516, 1028]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4325482, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2621824, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨10486160, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨2359680, ⟨[(2,8), (3,8), (2,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨6291840, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨404, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨1212805, ⟨[(1,6), (3,6), (0,7), (2,7), (2,8), (3,8), (0,10), (1,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17708, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AzGRATHPAGUFAAFHAACOACzBABADAAJNAABOAALLAAAwAAzVAAObAACqAAQdAABAAAmjAATfAAHWAAVrAACEAAXXAAEQAAlTAAatAAEMAAcZAAGOAAehAAHUAAglAAHSAAinAAHOAAkvAAHQAACuAADyAAofAAHWAAsrAArtAAH4AAD6AAuXAAEQAAytAAxpAAHYAABcAAD6AA3dAA2bAAAAAADcAA7jAA6pAACcAAFEAA_pAA-rAAAEAABWAABcACabABfVABELAAAwABGNAAGAABOjABJfAAGaABLtAAEMABNpAABGAAAGABQJAAH6ABepABTdAABAABVrAAGMABdTABYfAAGaABahAAGQABclAAGWAAG-AABQAABcACBNABidAAAWABkrAADwACAjABntAAAmAB_pABqLAAAwABsJAAH6ABufAAAkABwlAADWABynAADUAB8TAB1vAADQAB3XAADMAB5ZAADKAB7hAADSAACuAB-XAADMAAD2AAAgAABWACDLAAAwACPjACIdACHfAAA0AAHCACOpACLrAACEACNfAAH8AAHCAAFEACTdACStAAAcAAHwACZpACYrACXtAAH4AAHwAABWAABcACcLAAAwACiVACfJAAH6AChfAAHWAAC2ACyNACtpACmdAAAYACqjACptAAB2AAAeACstAAB2AAAeACxjACwtAAEMAAAeAABGAADcAEhDADEdAC3NAABOAC_VAC6LAAEsAC8tAAAcAC-bAAAAAAHEADBbAAAAADDfAAA0AABEAEKVADvLADIbAAGqADkjADLpAAEqADNrAAGKADPJAAH6ADRXAADmADTfAACQADVNAABOADjTADYZAADsADahAADqADclAADkADenAADoADgtAAByADivAADiAACuAADyADmJAAH6ADspADpfAACQADrtAAHYAACiADufAACQAABaADxNAABOAD_bAD0rAAACAD2fAAAyAD6jAD5pAABGAAAKAD-pAD9tAAGeAACiAAAKAEJfAEItAEDrAAA-AEFjAAD8AEHpAAHKAABcAAHEAAAIAEQbAENNAABOAEPfAAAyAAAuAEgfAETrAAA-AEfjAEWpAAHKAEYJAAH6AEcLAEblAADkAAEeAEeNAABOAADcAABWAAAuAFxVAFILAE7bAEmNAADcAEwjAEpdAAEsAErrAAB4AEtfAABCAEvpAABGAAAGAEydAAEsAE0fAABCAE6pAE3rAAB4AE5tAAC0AACiAAAGAE9dAAEsAFBjAFAfAACQAAC2AFDJAAH6AFHpAFGfAACQAAC2AACcAFwNAFdbAFUpAFNdAAAWAFPJAAH6AFRjAABGAFTtAAAmAACiAFWJAAH6AFcjAFZdAAAWAFbfAAAkAAAGAACcAFlpAFgdAAAYAFiJAAH6AFktAAB2AAAeAFnJAAH6AFvfAFutAFrdAAAcAFtjAAD8AACcAAAeAAAGAAAMAGTbAF4NAF1dAAAWAF3fAAAkAAAuAGSLAGJjAGAdAF9pAAEIAF_fAAA0AAAGAGCrAAGKAGIfAGFJAAH6AGHtAAByAAEiAAAuAGNdAGMfAAA0AACsAGRfAGQrAAA-AABWAAAuAAAMAACqAL-dAIDNAGYbAAAWAHGDAGbHAAAiAGrBAGeVAABsAGojAGhpAAAYAGjrAACMAGlLAAAMAGnfAAA0AABgAGqpAAAYAABGAG9VAGuLAAEsAGwpAAAYAG4rAGzJAABmAG1jAABWAG3fAAA0AABaAG8jAG7fAAA0AABgAACEAG_pAAAYAHFjAHCJAABmAHEfAAA0AABEAABGAHIpAAAYAH4HAHbVAHMBAAEYAHOLAAEsAHarAHRfAAA0AHTtAAAcAHXJAHWjAABWAACcAHZXAACIAAEaAAACAH3rAH2BAHfLAAAqAHhfAAA0AHjtAAAcAH1jAHmlAACgAH0JAHpvAACoAHrnAACmAHtXAACIAHzTAHwZAACKAHyhAABoAACuAAD2AAGoAABGAACqAAACAH8VAH7fAAA0AAAGAICBAIBrAIAtAAAcAAAeAAACAACqAJtLAIGVAAEsAI-HAIJBAAAqAInjAIMrAAGKAIkDAIjbAIQfAAA0AIStAAAcAIUXAACIAIiJAIXvAACkAIZpAAEIAIbZAACKAIdhAAGmAIflAADkAIhnAADoAACuAAD-AAGMAImpAAEIAAAEAI1DAIubAIrfAAA0AIttAAAcAAD8AI0rAIxfAAA0AIztAAAcAAD8AACEAI9rAI4fAAA0AI8pAI7tAAAcAAD8AACcAACEAJgBAJLDAJGjAJDrAAGKAJFfAAA0AABgAJIfAAA0AJKtAAAcAAD8AJRjAJOrAAGKAJQpAAEIAAAEAJdbAJYrAJVfAAA0AJXtAAAcAAD8AJcpAJbfAAA0AABgAAAEAJffAAA0AAC2AJkjAJjfAAA0AACsAJobAJnfAAA0AACsAJsDAJrfAAA0AABEAACqALFHAKaBAJxVAAEYAKZbAJ8DAJ1fAAA0AJ3tAAAcAJ7pAJ6jAACcAAD8AAFGAKSjAJ_fAAA0AKBtAAAcAKRpAKElAACgAKGnAACmAKIXAACIAKQTAKLvAABqAKNZAACKAKPhAABoAACuAAD2AAFGAKYrAKVfAAA0AKXtAAAcAAD8AAA8AADcALEDAK5bAKefAAA0AKgtAAAcAKirAAGgAKkTAAECAKmXAACIAK4VAK3jAK2JAKrpAABGAKtZAACKAKvhAAGmAKxlAAGiAKznAAGkAK1vAACkAACuAAD0AACEAAD2ALDrAK8fAAA0AK-tAAAcALCVALBjAABWAAD6AADcAADeAAAMALlDALYBALJfAAA0ALXrALMtAAAcALSVALPjAABWALRbAACqAAD6ALWpALVjAACcAAD8AAFGAABgALafAAA0ALkVALfjALerAABWAABgALjrALitAAAcAACiAABgAACsAL5bALwjALtVALqpAABGALsrAABWAAAEALvfAAA0AAHCAL4BAL3pAL2rAL1tAAAcAAHwAAA8AABcAAAMAL9BAL8fAAA0AAC2AAAMAQmHAOnDAMCNAAAiANGbAMpVAMGBAACqAMILAAEKAMgJAMLrAAGgAMNfAAC2AMPtAAAeAMfjAMSpAABGAMUXAAEEAMWZAAEGAMYhAAGmAMalAAGiAMcnAAGkAMevAACkAACuAACEAMirAAGgAMojAMltAAAeAMnXAAEEAAA2AACEAM5JAMsfAAC2AMutAAAeAM4jAMzLAMyBAAAqAABAAM3pAM2BAACcAABAAAFEAAD8ANFBAM8LAAAqAM-tAAAeANAfAAC2ANEjANDpAACcAAFEAAD8AABAAN2LANJBAAAqAN1VANgjANNfAACQANPrAAGKANRXAADmANTtAAByANfJANWhAAE8ANYvAAE6ANaZAADsANclAADkANenAADoAACuAAA2AN0rANjfAAA-ANlXAADmANntAAH4ANzJANqhAAE8ANsvAAH0ANuZAADsANwlAAH2ANynAAHyAACuAAA2AACEAABAAOmBAOlVAN6fAACsAOgjAObJAN-XAACYAOApAACcAOOrAODlAACgAOFnAACmAOHtAACiAOJvAACoAOLZAACaAONhAACeAACuAOQZAACaAOShAACeAOUlAACgAOWnAACmAOYtAACiAOavAACoAACuAOdtAACiAOfXAACYAAA2AOktAOjpAAAgAABcAAD6AADcAADYAQlbAPUNAO1VAOsBAAFoAOuLAADcAOwrAADwAO0pAOzjAABGAACEAAAEAO3rAADwAPTjAPSBAO7LAAAqAPRpAO-tAAAmAPOJAPBvAACoAPDfAAAkAPFlAACgAPHnAACmAPJXAADMAPLhAAFcAPNZAADKAACuAPQlAACgAADaAAAEAABAAABWAQaVAQDBAPYLAAAqAPafAABEAPctAAFmAQAJAPvjAPgXAACYAPivAACoAPkpAABGAPurAPnlAACgAPpnAACmAPrZAACaAPthAACeAACuAAAEAP_rAPyXAACYAP0vAAFiAP-pAP3lAAFeAP5nAAFgAP7ZAACaAP9hAACeAACuAABcAAA8AQCXAACYAAA2AQZLAQGrAAB4AQYjAQJtAAByAQLXAADmAQNfAABCAQXJAQWTAQRhAADqAQTvAADiAQVpAABGAAAEAAA4AAA2AACEAAAMAQkLAQfjAQeBAAAqAABAAQjrAQiBAAAqAABAAABWAAA6AAAAASKVARdbAQyNAQrLAADcAQvJAQufAAAkAAAOAQxtAAAmAAAUAQ2LAQ1fAABCAAAOARIDAQ7JAQ6fAAEWAAAOAQ9BAACqARDjARCfARBtAAD8AAAUAAAOARHtARGrAAH4AACEAAAUARQjARLpAABGARPfAROtAAD8AAAUAAAGARcBARVJARUfAABKAAAOARbpARatARZrAAH4AAA8AAAUAABcAAAMASJDARqLARjjARifAACQAAAOARnBARmfAACQAAAOARpfAACQAAAOAR8BARvNARufAAHoAAAOAR7fARyJAAEAAR6tAR1pAAHMAR3rAAA-AR5jAAD8AABcAAAUAAAOASINAR_JAABmASHtASCrAAH4ASGjASFfAAD8AAAOAACEAAAUAADYAAAAATGBAStDASgNASTjASQLAAAMASStAAHqAAAUASZbASWJAABmASYtAAAmAAAUASfrAScJAABmASetAAH4AAAUAABWASojASlLASktAAByAAAUASnpAACcAAFEASsrASrtAAH4AAAUAABWATFbAS2NASzpASytAAAmAAAUAS1rAADwAAAEATELAS_jAS6rAAGKAS-pAS9fAABYAAAOAAAEATDrATCtAAH4AAAUAABWAAA6AAAAAABAAkHNAYmLAVbVATMbAADcAUYDATPHAAAiATRBAAAMAUBjATkdATVFAAA6ATXpAABcATZfAAAoATjTATcXAADmATetAAAsATgJAABmATirAABWAABgAADOAT8FATnpAABcATpJAABmATrfAACQAT7TATuXAADmATwZAADsATyhAADqAT0lAADkAT2nAADoAT4tAAByAT6vAADiAACuAADgAT-pAABcAUAfAACQAAAOAUJdAUEFAAA6AUGpAAFEAUIfAAAoAABaAUVFAUSpAUNJAABmAUPfAACQAURlAADWAACgAUUfAACQAABaAUXfAACQAAAOAVUHAUbBAAAqAUldAUeFAAH-AUgpAAFEAUkjAUjrAABWAAACAACcAU9jAUopAABcAU8FAUrfAACQAUtXAADmAU7JAUwhAAE8AUytAAByAU0vAAE6AU2ZAADsAU4lAADkAU6nAADoAACuAAEaAAAAAVTpAVSFAVBfAACQAVDXAADmAVRJAVGhAAE8AVItAAB2AVKZAADsAVMlAADWAVOnAADUAVQvAAFIAACuAAEaAAAAAACcAVYpAVXfAACQAAC2AVafAACQAAAGAWjBAWCbAVfDAAAMAVhHAAAqAVtFAVktAAAmAVspAVndAADYAVpjAABcAVrfAAAkAAD8AAAgAV7pAVwjAABcAV4dAV3TAV0fAAAkAV2tAAAmAAD8AADOAV6fAAAkAAAOAV_dAV-fAAAkAAAGAWBfAAAkAAAGAWEDAAAMAWGHAAAqAWSFAWNjAWKpAABcAWMtAAByAAAeAWRpAWQtAAB2AAAeAABGAWidAWZpAWWjAABcAWYtAAB2AAAeAWhjAWeJAWdtAAByAAAeAWgtAAByAAAeAABGAAAAAXRHAWmDAAAiAXQbAW5jAWqpAABcAWstAAAmAWwFAWvfAAAkAAHMAW2JAWzvAAE6AW1fAAAkAAHMAW4XAADMAAD-AXDFAW8dAAHIAXCpAW_tAAAmAXBfAAAkAAD8AACcAXPpAXGtAAAmAXMJAXJvAAFIAXLfAAAkAAD8AXOXAADMAAD-AACcAACqAX1bAXijAXVtAAAmAXhdAXeDAXZFAAAAAXbJAABmAXdXAADMAACYAXgpAABcAAAgAAEiAXwdAXrDAXmFAAAAAXoJAABmAXqfAAAkAACsAXvpAXutAAAmAACiAACcAX0FAXzfAAAkAAAuAABAAYlDAYUjAYHFAX-dAX7pAABcAX9tAAByAAFmAYApAABcAYCJAABmAYGfAYFtAAByAAEiAAAuAYTdAYKpAABcAYMJAABmAYSfAYRXAYQlAADkAAFeAACYAABEAABAAYedAYZFAYYtAACAAACiAYdpAYctAAB2AACiAABGAYkFAYjpAYitAAB2AACiAABGAABAAACqAdmbAbRHAYqDAAAiAZ-BAYtVAAFoAZzjAYyFAYxdAAHIAAEsAY0tAAAmAZSJAY3vAACoAZFpAY6fAAAkAY8lAACgAY-nAACmAZAXAADMAZChAAFcAZEZAADKAACuAZHXAADMAZJhAAFcAZLZAADKAZNfAAAkAZPlAACgAZRnAACmAACuAZUXAADMAZydAZxTAZkpAZZfAAAkAZblAACgAZdnAACmAZfZAADKAZhhAADSAZjvAADQAACuAZmZAADKAZofAAAkAZqhAADSAZslAACgAZunAACmAZwvAADQAACuAAD2AAA2AZ9dAZ2FAAHIAZ8pAZ5tAAAmAZ7fAAAkAAD8AAEqAAEsAbQFAaBdAAHIAappAaoVAaFjAABGAaHtAAAmAaXJAaKvAAFIAaMfAAAkAaOhAAFcAaQXAADMAaSZAADKAaUlAADWAaWnAADUAACuAanTAaafAAAkAacXAADMAaeZAADKAaghAADSAailAADWAaknAADUAamvAADQAACuAAD0AAEsAbPjAbOVAatfAAAkAa9JAawhAAFcAaytAAAmAa0vAAFuAa2XAADMAa4ZAADKAa6lAAFqAa8nAAFsAACuAbNTAbAXAADMAbCZAADKAbEhAADSAbGlAAFqAbInAAFsAbKtAAAmAbMvAADQAACuAAD0AAEsAACcAAAwAc7FAcUBAbZDAbWVAACqAbYdAAAAAAEsAb5VAbqJAbdfAAAkAbppAbgtAAAmAbijAABGAbkvAAFIAbmXAADMAborAAGMAAGKAAAGAbypAbtjAABGAbvtAAAmAbxrAAGMAAGKAb2jAb1fAAAkAAAGAb4fAAAkAAAGAcRpAb8tAAAmAb-fAAAkAcQjAcNTAcCvAADQAcEhAADSAcGXAADMAcIZAADKAcKlAADWAcMnAADUAACuAcPXAADMAAD2AAD8AcTfAAAkAAAGAcwdAcXDAAAAAcnpAceVAcbjAABGAcdtAAAmAACiAckJAchtAAAmAcjfAAAkAACsAcmXAADMAACYAcvjAcsVAcrfAAAkAAAGAcufAAAkAAAGAACcAc6VAc1jAc0fAAAkAAAQAc5pAc4tAAAmAAASAAEIAAEsAdlBAdQVAc_DAACqAdLpAdCjAABGAdIJAdFfAAAkAdHtAAAmAAB0AdKtAAAmAAB0AdPjAdOfAAAkAAAGAAEqAdkdAdhjAdaDAdVJAABmAdZTAdYfAAAkAACGAADOAdepAddXAADMAAEuAdgfAAAkAAAGAdjfAAAkAACGAAEsAAAwAgkHAdpDAAAiAfpBAfKVAePdAduFAABAAd0jAdxfAAAuAdzrAABWAAACAeOrAd3fAAAuAeNpAeIJAd7XAACYAd9lAADWAd_nAADUAeBtAAB2AeDvAAEcAeFZAACaAeHhAACeAACuAeKlAADWAeMtAAB2AAGoAAEqAAACAetjAekJAeTfAACsAejFAeWXAACYAeYtAACiAealAACgAecnAACmAeevAACoAegZAACaAeihAACeAACuAAAAAemtAACiAesFAepfAACsAerlAACgAAGoAAAAAfJpAfCJAexfAACsAezXAACYAfBFAe2tAAB2Ae4ZAACaAe6hAACeAe8lAADWAe-nAADUAfAvAAFIAACuAAAAAfIFAfFfAACsAfHXAACYAAEaAAAAAAEIAfoFAfndAfgjAfPtAAAUAfdpAfSlAACgAfcJAfVnAACmAfXvAABMAfZfAAAOAfbrAACEAAB4AAGoAffrAACEAAB4AfmpAfjtAAAUAflfAAAOAAD8AABGAAEsAAGqAgjFAgidAgHpAgAJAfvtAAAUAf_VAfylAADWAf0nAADUAf2vAABMAf4fAAAOAf6XAABSAf8ZAABUAf-hAABIAACuAACqAgGVAgDlAADWAgFtAAAUAAGoAACqAghVAggjAgbJAgMtAAAUAgOfAAAOAgQXAABSAgSZAABUAgUhAABIAgWlAAEmAgYnAAEoAgavAABMAACuAgdfAAAOAgfXAABSAAEaAACcAACqAAEkAAAwAiuDAiPBAhiFAhLVAgqdAABAAhCjAgtpAACcAgvfAAHoAhBTAgyJAABmAg0XAAHmAg2ZAAHkAg4hAAHiAg6lAAHgAg8nAAHcAg-tAAHqAhAvAAHeAACuAADgAhKpAhFfAAHMAhHJAABmAhJrAAAEAAGKAAEIAhhdAhajAhPtAACAAhRpAACcAhXTAhUvAAB8AhWrAACEAAB4AhZXAAB-AAD2AhgpAhdtAAB2AhfrAAAEAAB4AABGAAEsAiAVAhxjAhudAhnfAAHaAhppAACcAhtTAhsrAABWAABgAADOAhwfAAHoAAAOAh7dAh0fAAHaAh6pAh3JAABmAh5lAADWAAE2AABuAh_pAh-fAAHMAAAOAAEIAiIjAiHdAiEpAACcAiGlAAHgAAFUAAEsAiOdAiNpAiMtAAB2AAB0AABGAAEsAinVAimFAibdAiUtAACAAiajAiXrAABWAiZfAAHGAABeAACiAihjAigfAiftAAD8AAASAAAQAilpAiktAAB2AAASAAEIAAAwAitFAisdAirtAACAAAFmAAEsAAAwAjsFAjfBAi8pAi5JAi2VAi1tAAB2AAAeAi4tAAB2AAAeAi7tAAB2AAAeAjIJAjBVAjAfAAEAAAAGAjHjAjGtAjFrAACEAAB4AAAeAABGAjSVAjRfAjQtAjNjAAD8AjPdAABAAAEIAAAeAAAGAjejAjdfAjctAjbhAjavAjZrAACEAAB4AACWAACUAAAeAAAGAABGAjrVAjkpAjjtAAB2AAAeAjqjAjpfAjotAAD8AAAeAAAGAACcAACqAkGVAkFdAj6jAj1pAj0fAjztAAB2AAAeAAC2Aj5fAj4tAAD8AAAeAAAGAkEpAkDBAkAJAj_tAAB2AAAeAkCtAAB2AAAeAAAwAAEqAAAAAAGqAqbHAnyLAlHVAkMBAAAqAkobAkPDAAEKAknFAkSdAAE-AkejAkVfAABCAkbJAkYtAAByAkapAABGAAAYAkdXAADmAAFkAkgfAABCAkkJAkjrAAFKAACMAkmXAADmAAFkAABOAlGdAkrFAAH-Ak9jAkufAAAoAkwXAADmAk8DAkztAAAsAk7JAk2hAAE8Ak4vAAE6Ak6rAABWAADwAAD4AABOAlFDAlAfAAAoAlCXAADmAlEtAAAsAAEOAABOAAAWAlJBAAAqAnHDAmUbAl3JAlOtAAAeAlQfAAC2AlmFAlTdAAAAAlljAlWvAACkAlkpAlZhAACUAlbrAAACAldXAAEEAlfZAAEGAlhlAADkAljnAADoAACuAAAYAAD8Al2jAlpvAACkAlrhAAGmAl1dAluXAAEEAlwZAAEGAlylAADkAl0nAADoAACuAABAAAD8AmHFAl6dAAAAAmEjAmDpAl-fAAAGAmAtAAAeAmCXAAEEAAD-AAAYAmGrAAACAABWAmNjAmKtAAAeAmMXAAEEAAD-AmPtAAAeAmTdAmSfAAC2AAD8AABAAnGFAnFdAmupAmZfAAAGAmbtAAAUAmrJAmevAABMAmghAABIAmqjAmjlAADkAmlnAADoAmnXAABSAmpZAABUAACuAAD8AmtXAABSAAD-AnEjAmxtAAAUAnBJAm0vAABMAm2fAAAOAm4XAABSAm6ZAABUAm8hAABIAm-lAADkAnAnAADoAACuAnDXAABSAAD-AABGAAAWAAGAAnxFAnwdAnljAngJAnNtAAAUAnPfAAAOAnRvAABMAnfpAnUlAADkAnWnAADoAnebAnZXAABSAnbZAABUAndhAABIAACuAACqAAHMAnifAAAOAnkXAABSAAD-AnvpAnsJAnptAAAUAnrfAAAOAAD8AnuXAABSAAD-AACcAABsAABOApwBAozVAoebAn3DAACqAn7dAn6FAABAAABOAoRJAoEjAn_fAABEAoBtAACiAoDpAABGAAAYAoQpAoHfAABEAoJtAAFmAoLXAACYAoPFAoOrAAGMAAGKAABOAAAYAoXjAoUfAABEAoWpAABGAAAYAodpAoafAABEAocXAACYAAFkAAAYAoydAohFAABAAonjAokfAAAuAomrAABWAADwAoxrAoqfAAAuAosXAACYAowJAovtAAEiAAD6AAD4AADwAAAWApvdApYFApXbAo4DAAAAApQjAo7tAAAUAo9fAAAOApPpApAlAACgApCnAACmApEXAABSApMJApHvAABMApJZAABUApLhAABIAACuApOrAACEAAHsAAFGApSfAAAOApWpApVtAAAUAAD8AABcAADcApuDAptbApojApjJApefAAC2ApgtAAAeApipAACcAAFGAplpAACcApnfAAC2AAFGApqfAAC2ApstAAAeAAD8AADcAABOAAEsAqaDAqLbAqKFAp1dAAAAAqJpAqCJAp5fAAAGAp7tAAAeAqBVAp-jAABGAqArAAACAAGKAAEsAqErAAACAqIVAqHjAABGAAGKAAEsAAAYAAAwAqZFAqYdAqRpAqQrAAAEAADwAqXVAqWjAqVrAABWAADwAABcAADcAAAWAAAwAAAMAv_DAtAFArLBArALAqzbAqiVAACqAqkdAAAAAqwjAqnrAAACAqpfAAEUAqrtAAByAqvTAqupAACcAAAYAADgAqyrAAACAABWAq_dAq2VAABAAq6jAq5rAACEAADwAq8tAADEAq-fAACSAAD8AAAWArGbArDVAACqArFdAAAAAAEsArKVArJdAABAAAAWAADcAsPVArwLArjjArabArRfAABCArTtAAByArVdAAAAArZTArYpAABGAAAYAADgAridArdfAAAoArftAAAsArhrAABWAADwAAAWArpbArmfAABCArotAAC0AACiArvdArsfAAAoArutAAAsAACiAAAWAsAbAr5jAr0dAAAAAr4fAr3tAAD8AAASAAAQAr7dAAAAAr_pAr-rAAACAAGKAAAYAsGjAsFfAsEtAAD8AAHEAAAIAsOtAsNfAsMrAsLpAAAEAABcAADwAAAIAACiAsjbAsSdAAAAAsiLAsbjAsafAsXJAAEWAsZpAABYAAAYAAAuAshfAseJAAEWAsgrAAACAABWAAAuAAEsAs_LAssjAsrdAsqfAsptAAByAAFmAABEAAAWAs-dAs9fAs8tAszJAsylAADaAACgAs7pAs6XAs5vAs4rAAAEAADwAACoAACYAABGAACiAABEAAAWAADcAu2LAtVVAtQbAtFfAABCAtPdAtItAAAsAtMjAtLpAABGAAFSAtOBAACqAACiAAAOAtUdAtTfAAAoAAF-AAAWAuVbAtkBAthdAtatAAESAtcfAAEUAtgjAtfpAACcAAFSAAD8AtjtAAESAAAUAuUdAtzjAtqJAtpfAAEWAACsAtupAttfAABYAACsAtyXAtxlAADkAAFMAACYAuTfAt2JAAEWAuSXAuFpAuEZAuDhAuClAuBnAuAtAt_vAACuAACoAACiAACmAACgAACeAACaAuRlAuQnAuPtAuOvAuNZAuMhAACuAACeAACaAACoAACiAACmAACgAACYAACsAABAAu1BAu0dAudjAuapAACcAuctAAByAAFSAuzpAuyfAujJAuiTAAD0AADOAuxXAuwZAuvhAuulAutnAustAurvAACuAAF4AAF8AAF2AAFyAAF0AAFwAAF6AAF-AABGAAAWAAGAAvsbAvndAvmBAu7VAACqAvRjAu-pAACcAvQfAvBJAAEWAvPXAvOZAvNhAvMlAvLnAvKtAvJvAACuAAFOAAFSAAFQAAFMAAEyAAEwAAEuAACGAvlfAvUJAAEWAvkpAvjXAviZAvhhAvglAvfnAvetAvdvAACuAAE0AAB0AAE4AAE2AAEyAAEwAAEuAABcAACGAAAwAvrVAvqBAACqAAAwAAEsAv-VAv9BAv8dAv3jAv2fAvzpAACcAv1tAAD8AAFSAAF-Av7pAv6fAAHMAAF-AABcAAAWAAAwAADcAx5LAxidAxPbAwSVAwFfAAAoAwRFAwIBAABAAwOjAwLtAAAsAwNrAABWAAG4AwQtAAAsAACiAABOAwgBAwfFAwcrAwXtAACyAwZfAABwAwbjAACEAAD8AwetAADEAAHuAABOAw2jAwppAwmrAwlfAABYAACsAwofAABYAACsAw1FAwuJAwttAAByAAAgAw0fAwzhAwytAAByAAAgAACUAAAGAABOAxOrAxNpAxMtAxLFAw8JAACwAxKXAxJZAxIfAxHhAxGlAxFnAxEvAACuAACoAACmAACgAACeAACsAACaAACYAABOAACiAACcAACMAxhFAxYBAxTVAABAAxXrAxWtAACyAAAeAADwAxgVAxdjAxcfAAAoAAC2AxffAAAoAAC2AACqAABOAx4FAxpVAxobAxnfAABCAAGEAAAWAx3BAx2bAxvrAxufAABwAAGEAx1fAx0jAxztAAByAAAaAABWAAGEAAAWAABsAABOAzFFAzEBAy_bAyMVAx_dAABAAyDJAyCfAABKAAGEAyFrAAGMAyLjAyKfAyJtAAD8AAAaAAGEAAGKAy-dAylrAyQjAACEAyktAyTJAACwAyjpAyiXAyhZAygfAyfhAyelAydnAycvAACuAAG8AAG6AAG-AAHAAAHCAAGyAAG2AABcAAHwAy9fAy8jAytJAystAyrXAAA2AAG2AAHuAy7hAy6XAy5tAy4vAy3ZAy2lAy1nAACuAAGsAAGwAAGyAAGuAAHuAAG2AAG0AAGKAAG4AAEsAzDdAzCVAABAAADcAAAWAAAMAABOBTGPBCHNA70HA2RDA0YLAzNFAABOAzPBAAAMAzVbAzSdAAAWAzUVAADcAABAA0JVAzYdAAEsAzyrAzbfAAG4AzdjAAGKAztJAzghAAG0AziXAAG2AzktAAHuAzmvAAGuAzoZAAGyAzqlAAGwAzsnAAGsAACuAzvtAAHuAzxXAAG2AAA2A0IjAz1tAAHwA0HJAz4pAABcAz6XAAG2Az8ZAAGyAz-fAAHCA0AhAAHAA0ClAAG-A0EnAAG6A0GvAAG8AACuAACwAACEA0XdA0UJA0TrA0OjAAGKA0QfAAGEA0StAAAaAAD8AAGMA0WfAAGEAABKAABAA0wdA0bFAABOA0rVA0eBAABsA0gbAAAWA0orA0jfAAGEA0ljAABWA0ntAAAaAAByA0qfAAGEAABwA0tbAAAWA0vfAAGEAABCA1EbA0zFAABOA09BA02VAACqA06jA05fAAC2AAAoA08fAAC2AAAoA1DVA1ArAADwA1CtAAAeAACyAABAA2CVA11BA1gjA1JrAACMA1LpAACcA1NtAACiA1PFAABOA1fJA1SXAACYA1UZAACaA1WfAACsA1YhAACeA1alAACgA1cnAACmA1evAACoAACuAACwA1upA1jFAABOA1rJA1mfAAAGA1ohAACUA1qtAAAgAAByA1ttAAAgAAByA1yrA1xfAACsAABYA10fAACsAABYA13FAABOA17rA16tAAHuAADEA2BtA2AfA1_jAAD8AACEAABwAACyA2QfA2FFAABOA2PBA2KjA2JtAACiAAAsA2OtA2NrAAG4AABWAAAsAABAAAAoA5RFA3cLA2nbA2WVAADcA2YBAAAwA2adAAAWA2gjA2dpAABcA2ffAAF-AAHMA2ifAAF-A2mpA2ltAAFSAAD8AACcA2tdA2qVAAEsA2sBAAAwAACqA2vBAAAwA3bVA3GjA2zfAACGA3FJA22pAABcA24XAAEuA26ZAAEwA28hAAEyA2-lAAE2A3AnAAE4A3CtAAB0A3EvAAE0AACuAAEWA3apA3JfAACGA3ZJA3MXAAEuA3OZAAEwA3QhAAEyA3SlAAFMA3UnAAFQA3WtAAFSA3YvAAFOAACuAAEWAACcAACqA4-VA3_bA3gBAAGAA3idAAAWA36jA3lpAABGA3nfAAF-A33JA3qXAAF6A3sZAAFwA3uhAAF0A3wlAAFyA3ynAAF2A30tAAF8A32vAAF4AACuA35TAADOAAD0A3-pA39tAAFSAAByAACcA4xBA4CdAABAA4kjA4FfAACsA4jJA4IXAACYA4WpA4LlAACgA4NnAACmA4PtAACiA4RvAACoA4TZAACaA4VhAACeAACuA4YZAACaA4ahAACeA4clAACgA4enAACmA4gtAACiA4ivAACoAACuAAEWA4uJA4rpA4oXAACYA4qlAAFMAADkA4tfAACsAABYA4wfAACsAAEWA41dA40tAAAUAAESA49tA48fA45jAAD8A47pAAFSAACcAAEUAAESA5EbA5BdAAAWA5DfAAF-AAAoA5QfA5HdAAAOA5PtA5MjA5LBAACiAACqA5OpAAFSAABGAAAsAABCA7HBA6EVA5xbA5WLAADcA5qjA5ZdAAAWA5bfAABEA5dtAACiA5nJA5gpAABGA5iXAACYA5kvAACoA5mrAADwAAAEA5plAACgAADaA5sdAAAWA5ufAABEA5wtAAFmAAByA6DdA50LAAEsA58jA53fAAAuA57JA56rAABWAAACAAEWA5-fAAAuA6CJA6BpAAAYAABYAAEWAAAAA6kLA6VbA6QjA6JtAACiA6LfAAAIA6NrAADwA6PpAABcAAAEA6SfAAAIA6UtAAHEAAD8A6djA6cdA6ZpAAAYA6brAAGKAAACAAAAA6jdA6gfAAAQA6itAAASAAD8AAAAA6yjA6tbA6odAAAWA6sfA6rtAACiAAAsAAAoA6xfA6wtAACiAAC0AABCA68bA61dAAAWA67fA66tA65rAADwAABWAAAsAAAoA7GfA7FtA7EdA7BTAADgA7DpAAAYAABGAAAAAAByAABCA7TLA7ObA7LVAADcA7NdAAAWAABAA7SVA7RdAAEsAAAAAACqA7hbA7WdAAAWA7gVA7djA7ctA7bfAAD8AACSAADEA7frAADwAACEAABAA7zVA7ydA7njA7mrAABWAAACA7xrA7wfA7vtA7sTAADgA7upAAAYAACcAAByAAEUAAACAAAAAACqA-eLA8hBA74DAAAMA8IbA77FAAAwA79dAAAWA8FpA8AVAADcA8CjAABcA8ErAADwAABWA8HrAADwAAAEA8KFAAAwA8gdA8NpAAAYA8VJA8UrA8RVAAEsA8TjAAGKAABGAAACA8ffA8etA8ZVAAEsA8djA8crAAGKAAACAABGAAAeAAAGAAAAA9fVA8kdAAEsA88FA8nDAABOA8pbAADcA8vjA8ufA8ttAAD8AAAeAAC2A81JA80pA8zfAAFGAAC2AACcA87fA86tA85pAAFGAACcAAAeAAC2A8-bAADcA9eDA9HjA9GfA9DpAABcA9FtAAD8AAAUAAAOA9dtA9cfA9LpAAFGA9blA9anA9ZXA9SJA9RrAAHsAACEA9YvA9XZA9WhAACuAABIAABUAABMAABSAACmAACgAAAOAAAUAAAAA91bA9idAAAWA90FA9vjA9mrAADwA9ufA9tXA9qJAAD4A9stAAD6AAEiAACYAAAuA9zfA9yrAADwAABWAAAuAABAA-dDA-adA-FJA-AjA97pAAAYA9_fA9-XAAFkAACYAABEA-EfA-DpAAAYAABGAABEA-TjA-IpAAAYA-SfA-RtA-QXA-NFAABOA-PrAAGKAAGMAACYAAFmAABEA-ZfA-YtA-XpAAAYAABGAACiAABEA-cFAABOAABAAACqBBKVBBJBA_MDA-jFAABOA-ldAABsA-xjA-opAACcA-sJA-rXAAD-AABSA-wtA-vfAAD8AAAOAAAUA-3JA-2fA-1XAAD-AABSAAAOA_LtA_KfA_JvA-8pAAHMA_IlA_HnA_AbAACqA_GXA_FZA_EhAACuAABIAABUAABSAADoAADkAABMAAAOAAAUBAAbA_PFAAGAA_RdAAAWA_ppA_UjAABGA_otA_ZJA_YXAAD-AABSA_nvA_mfA_lXA_kZA_jhA_ilA_hnAACuAADoAADkAABIAABUAABSAAAOAABMAAAUA__fA_-tA_vJA_uXAAD-AABSA_9vA_8hA_zjAAD8A_7lA_6nA_5XA_4ZAACuAABUAABSAADoAADkAABIAABMAAAUAAAGBAeJBAPFBAKjBAJtBAGdAABABAIfAAD8AAC2AAAeBAOtBANXAAD-AAEEAAAeBAddBAUjBATrAABWAAACBAWpAAAYBAcfBAbtBAaXAAD-AAEEAAAeAAAGAAAABBItBBHfBAyFBAjjAAD8BAxvBAwhBAndAABABAvXBAuZBAtlBAsnAACuAADoAADkAAEGAAEEAAGmAACkBBGdBA1jAAD8BBFvBA4pAAAYBBEhBBDrBBCXBBBZBBAlBA_nAACuAADoAADkAAEGAAEEAAACAACUAACkAAAAAAC2AAAeAAAqBCGBBBrbBBOdAAAWBBqFBBZjBBSDAABOBBYfBBXXBBWtAAEOAAAsAADmAAAoBBpfBBoXBBdDAABOBBntBBgJAAD4BBmhBBlvBBkrAADwAABWAAE6AAE8AAAsAADmAAAoAAH-BCFDBBuFAABOBCEdBB5jBB4fBB1JBB0XAAFkAADmBB3rAACMAAFKAABCBCDfBB-JBB9XAAFkAADmBCCtBCBpAAAYAABGAAByAABCAAE-AAEKAAAqBNpLBIqbBFtHBDkDBCnFBCOVAAGqBCQdAAAABCcjBCTpAAEqBCVBAAAwBCZJBCYtAAAeAAB2BCbtAAAeAAB2BCipBCffAAAGBChtAAAeAAD8BCkfAAC2BCmtAAAeAAB2BC1BBCqVAACqBCypBCtjAACcBCvfAAAGBCxtAAAeAAD8BC0tAAAeAAB2BDZpBDOJBDFVBC6jAABGBC8fAAAGBC-tAAAeBDAhAACUBDCvAACWBDErAAB4AACEBDHfAAAGBDJtAAAeBDNjBDMdAAEIAABAAAD8BDWVBDRjAABGBDTtAAAeBDVrAAB4AACEBDYfAAAGAAEABDdJBDctAAAeAAB2BDhVBDgtAAAeAAB2BDjtAAAeAAB2BEEBBDtVBDoFAAAwBDqdAAEsBDstAAFmAACABDvFAAAwBD7dBD2jBDzpAAEIBD1tAAASAAB2BD4fAAAQBD6tAAASAAD8BEDtBD-jAACiBECrBEBfAABeAAHGAABWAACABEyFBEVVBEOjBEJdAAEsBELpAABGBENtAAB0AAB2BEQdAAEsBEUpBETlAAFUAAHgAACcBEljBEcdBEZpAAEIBEbfAAAOAAHMBEkfBEfpAABuBEjJBEilAAE2AADWAABmAAHaBEpdBEofAAAOAAHoBExfBEwpBEtTAADOBEvrAABgAABWAACcAAHaBFKVBE1dAAEsBE9jBE4pAABGBE8tBE7rAAB4AAAEAAB2BFJtBFIpBFDTBFCXAAD2AAB-BFHvBFGrAAB4AACEAAB8AACcAACABFsdBFVjBFOpAAEIBFUfBFTJBFSrAAGKAAAEAABmAAHMBFrpBFqfBFZTAADgBFpJBFoXBFnZBFmhBFllBFknBFjtBFivAACuAAHeAAHqAAHcAAHgAAHiAAHkAAHmAABmAAHoAACcAABABIpDBGqBBFxFAAAwBFzdAAEkBGPpBF2VAACqBF4jAACcBF-JBF9fBF8XAAEaAABSAAAOBGOtBGNfBGMXBGLZBGKhBGJlBGInBGHvAACuAABMAAEoAAEmAABIAABUAABSAAAOAAAUBGXJBGSVAACqBGWlBGVtAAGoAAAUAADWBGptBGaVAACqBGolBGnnBGmvBGlfBGkXBGjZBGihAACuAABIAABUAABSAAAOAABMAADUAADWAAAUBHKVBGtFAAGqBGvdAAEsBG3jBGypAABGBG2tBG1fAAD8AAAOAAAUBHJtBG8pBG7rAAB4AACEBHIlBG_JAAGoBHHnBHGvBHFfBHErAAB4AACEAAAOAABMAACmAACgAAAUBIGdBHpjBHOpAAEIBHWJBHRFAAAABHVfBHUXAAEaAACYAACsBHofBHnXBHaFAAAABHmtBHlZBHkhBHjlBHinBHhvAACuAAFIAADUAADWAACeAACaAAB2AACYAACsBHzJBHytBHtFAAAABHxfBHwlAAGoAACgAACsAACiBIFfBH2FAAAABIEXBIDtBIClBIBnBIAvBH_ZBH-hAACuAACeAACaAACoAACmAACgAACiAACYAACsBIoFBIjjBIKrAAACBIifBINpAAEqBITJBISlBIRtAAGoAAB2AADWBIhXBIglBIfnBIetBIdvBIcZBIbhAACuAACeAACaAAEcAAB2AADUAADWAACYAAAuBInfBImrAAACAABWAAAuAABAAAAiBLAHBJXFBIuBAAAwBJEVBIxdAAEsBI1jBI0fAACGAAAkBI9DBI6pBI5fAAAGAAAkBI8XAAEuAADMBJDJBJATAADOBJCfAACGAAAkAABmBJWDBJLpBJIjAAEqBJKfAAAGAAAkBJVjBJQJBJPtAAB0AAAmBJUfBJTtAAB0AAAmAAAkAABGAACqBJ_BBJkdBJbVAAEsBJhjBJepAAEIBJgtAAASAAAmBJjfAAAQAAAkBJ-DBJvpBJojAACcBJsVBJrfAAAGAAAkBJufAAAGAAAkBJ5VBJ0JBJzXAACYAADMBJ4tBJ3fAACsAAAkAAAmBJ9jBJ8tAACiAAAmAABGAAAABK7DBKcVBKFpBKEfAAAGAAAkBKbtBKafBKJjAAD8BKNTBKMXAAD2AADMBKZvBKYhBKXXBKWZBKVlBKUnAACuAADUAADWAADKAADMAADSAADQAAAkAAAmBKsJBKlpBKijBKhfAAAGAAAkBKkfAAAGAAAkBKrjBKqtBKprAAGKAAGMAAAmAABGBK6fBKvpAAAGBK5tBK4jBK3vBK2XBK1rAAGKAAGMAADMAAFIAABGAAAmAAAkBK_VBK-dAAEsAAAAAACqBNoDBMVBBLEFAAAwBMUdBLtpBLIjAACcBLKVAAEsBLsfBLdJBLOTAAD0BLcXBLbZBLahBLZlBLYnBLXtBLWvAACuAADQAAAmAAFsAAFqAADSAADKAADMBLrhBLqtBLpvBLoXBLnZBLmlBLlnAACuAAFsAAFqAADKAADMAAFuAAAmAAFcAAAkBLvVAAEsBMTjBMStBMDJBL0TAAD0BMCfBMBXBMAZBL_hBL-lBL9nBL8vAACuAADQAADUAADWAADSAADKAADMAAAkBMRvBMQfBMPhBMOXBMNZBMMlBMLnAACuAADUAADWAADKAADMAAFcAAAkAAFIAAAmAABGAAHIBNnVBMijBMZdAAEsBMhFBMcpAAEqBMgtBMffAAD8AAAkAAAmAAHIBNkFBNjtBNGJBNFXBModAAA2BMqTAAD2BM4pBM3ZBM2fBM1hBM0lBMznBMyvAACuAADQAACmAACgAADSAAAkAADKBNEfBNDlBNCnBNBZBNAhBM_vAACuAADQAADSAADKAACmAACgAAAkAADMBNivBNVpBNUXBNThBNSZBNRfBNQlBNPnAACuAACmAACgAAAkAADKAAFcAADMBNhfBNglBNfnBNeXBNdhBNcZAACuAADKAAFcAADMAACmAACgAAAkAACoAAAmBNmdAAEsAAHIAAFoAAAiBQ1VBPuBBPBHBOebBNvDAACqBOBjBN4dBNzFAABABN1pAABGBN3tAACiAAB2BN-FBN7pAABGBN9tAACiAAB2BOAtAACiAACABOPFBOEdAABABOOpBONJBOIfAABEBOKXAACYBOMlAAFeAADkAABmAABcBOZdBOYpBOXJBOUfAAAuBOWtAAEiAAByAABmAABcBOdpBOctAAFmAAByAABcBOyjBOldBOiFAABABOkfAAAuAAAkBOrDBOopAACcBOqtAACiAAAmBOxFBOwJBOvfAACsAAAkAABmAAAABPAtBO1dAAEiBO5DBO4pAAAgAABcBO_FBO-JBO9XAACYAADMAABmAAAAAAAmBPtDBPEbAACqBPcjBPTFBPIpAACcBPStBPNJBPMXAAD-AADMBPRvBPQfAAD8AAAkAAFIAAAmBPbdBPWpAACcBPatBPZfAAD8AAAkAAAmAAHIBPspBPrtBPoFBPjJBPiXAAD-AADMBPnvBPmfAAHMAAAkAAE6BPqfAAHMAAAkAAAmAABcAAAiBQQbBQPDBQOHBQDFBP0dAAAABP-pBP3jAABGBP7JBP6tAAAeAAByBP9tAAAeAAByBQCjBQBtAAAeAAB2AABcBQJjBQGpAABGBQItAAAeAAB2BQNpBQMtAAAeAAByAABcAAAqAAAMBQ0DBQzHBQoFBQbpBQYdBQXfAAAGAAAkBQafAAAGAAAkBQnjBQgdBQffAAAOAAAkBQiTAADOBQmfBQltAAD8AAAmAAAkAABcBQytBQrpAAAgBQxdBQwjBQvfAAD8AAAkAABcAADYAAAmAAAqAAAMBTFbBR6DBQ_HBQ8pBQ7fAAAGAACQBQ-fAAC2AACQBR5BBRwdBRZjBREpAACcBRGFAAAABRYfBRXXBRKJAAEaBRWhBRVtBRUZBRTlBRSnBRRvAACuAAFIAADUAADWAADsAAB2AAE8AADmAACQBRvpBRcFAAAABRufBRtXBRgJAAEaBRshBRrtBRqvBRpZBRolBRnnAACuAADoAADkAADsAAE6AAByAAE8AADmAACQAABcBR4FBR3pBR0jAACcBR2rAAACAABWAAFEAAH-AAAqBTEHBTDBBSUjBSNdBSCFBSBfAAAOAACQBSGpBSFfAABaAACQBSMJBSLfBSKlAACgAADWAACQAABmBSTFBSSpBSRfAABaAAAoAAFEAAA6BSydBSbFBSapBSZfAAAOAACQAABcBSxpBSwJBSvfBSgTAADgBSuXBStZBSshBSrlBSqnBSptBSovAACuAADiAAByAADoAADkAADqAADsAADmAACQAABmAABcBTCFBTBpBTAfBS3TAADOBS_XBS-tBS9JBS8rAABgAABWAABmAAAsAADmAAAoAABcAAA6AAAMAAAiAADcBf6FBaRdBVqHBUHVBTMBAABABTmDBTPbAAAABTfNBTSLAAA6BTYjBTVrAABWBTXtAAAUAAH4BTerBTbpAAAEBTdfAAAOAABYAAGKBTjpBTirAAAEAADwBTltAAAUAAAmBT0NBTtjBTqrAABWBTstAAAUAAH4BTxLBTwpAAFEAACcBTztAAAUAAByBUCjBT9bBT4rAABWBT8JBT7tAAAUAAH4AABmBUBJBUAtAAAUAAAmAABmBUGLBUFtAAAUAAHqAAAMBU1bBUKDAAAABUqLBUZBBUONAADYBUYJBURtAAAUBUXrBUUjAACEBUWfAAAOAAD8AAH4AABmBUnNBUcfAAAOBUmJBUftAAAUBUlpBUkrBUjjAABcAAD8AAA-AAHMAAEABUpfAAAOAAHoBUyjBUvBBUufAAAOAACQBUxfAAAOAACQBU0fAAAOAACQBVhNBVeLBVNDBVGjBU7BAAAMBVDJBU-pAABcBVAtAAAUBVCrAAA8AAH4BVFfAAAOAABKBVMpBVJfAAAGBVLtAAAUAAD8AABGBVbJBVaBBVVjBVStAAAUBVUrAACEAAH4BVXfAAAOBVZtAAAUAAD8AACqBVdfAAAOAAEWBVgfAAAOAABCBVpLBVmJBVltAAAUAAAmBVofAAAOAAAkAADcBXqDBVtbAAAABW_NBV6VBVxLAAA6BV3jBV0rAABWBV2BAABAAAAqBV5BAABAAAAqBWSBBV9LAAAMBWRrBWAjAACEBWQtBWPXBWOfBWFJAAA2BWHTAAA4BWNhBWMvBWLpAAAEAABGAADiAADqAABCAADmAAByAAB4BW-LBW9fBW8tBWZJBWYXAAA2AACYBWrjBWcrAAA8BWqXBWpvBWgpAABcBWolBWnnBWmZBWlhAACuAACeAACaAAFgAAFeAAFiAACYBW7XBW6vBW5pBWwrAAAEBW4lBW3nBW2ZBW1hAACuAACeAACaAACmAACgAABGAACoAACYAAFmAABEAAAqBXfVBXerBXDjAABWBXFBAABABXdLBXIpAAAEBXctBXNJBXMlAADaAACgBXbvBXafBXZlBXYnBXXXBXWhBXVZAACuAADKAAFcAADMAACmAACgAAAkAACoAAAmAAAqAADwBXpBBXoLBXnrBXkpAAAEBXmjAACEAABGAADwAADcAAFoBaQNBZNbBYeLBXvBAADYBXxVAADcBYdfBX4jBX1tAAD6BX3pAABcAAAgBX-JBX9tBX8XAAA2AACYAACiBYcXBYbpBYOrBYNZBYMhBYLlBYKnBYJtBYIvAACuAACoAACiAACmAACgAACeAACaBYalBYZnBYYtBYXvBYWZBYVhAACuAACeAACaAACoAACiAACmAACgAACcAACYAACsBZMBBYhVAABABY3jBYkrAACEBY2fBY1XBY0tBYpJAAA2BYzhBYyvBYxZBYwlBYvnAACuAAHyAAH2AADsAAH0AAE8AAH4AADmAAA-BZLfBZKrBZJXBZItBY9JAAA2BZHhBZGvBZFZBZElBZDnAACuAADoAADkAADsAAE6AAE8AAByAADmAAGKAACQAAAqBZrVBZcJBZRBAABABZbLBZatBZZfBZWjAAD8BZYpAAFEAACcAAC2AAAeAAAqBZqfBZptBZgjAAD8BZmLBZjpAAFEBZlBAABAAACcBZoBAABAAAAqAAAeAAC2BaPBBaOLBZ3JBZ2rBZxjAACEBZ1tBZ0XAAA2AAEEAAAeAAGgBaNrBaMfBaLtBZ8jAACEBaKpBaJXBaIZBaHhBaGlBaFnBaEvAACuAACkAAGkAAGiAAGmAAEGAAEEAABGAAAeAAC2AAGgAAEKAACqAAAiBeNNBckLBbNHBauDBabbBaYBAAAMBaafAAC2AAA0BaljBaeBAAAMBagpAABcBairAAA8BaktAAHwAAAcBapVBaofAAHCAAA0BatpBasrAAAEAABWAABGBa8BBa7fBayVAACsBa4jBa1rAABgBa3tAACiAAAcBa6rAABgAABWAAA0BbMfBa_rAABgBbLtBbGVBbDpAAFGBbFjAAD8AACcBbKjBbJbAAD6AACqAABWAAAcAAA0Bb5BBbQDAAAMBbcbBbTrAADeBbbfBbatBbXVAADcBbZjAAD6AABWAAAcAAA0Bb4fBb3tBb2rBb1TBb0XBbjVAAD2BbljAACEBbnJAAD0BbzpBbyZBbxhBbwlBbvnBbuvAACuAACkAAGkAAGiAAGmAACKAABGAACIAAECAAGgAAAcAAA0BcjVBb8bAADcBcaDBcFjBcArAAA8BcEfBcDtAAD8AAAcAAA0BcZfBcYtBcJpAAFGBcXlBcWnBcVXBcOTAAD2BcUvBcTZBcShAACuAABoAACKAABqAACIAACmAACgAAAcAAA0BcifBchtBcepAAFGBcgjAAD8AACcAAAcAAA0AAEYBeMVBdVHBc0BBcxjBcubBcrDAACqBctfAABEAAA0BcwfAACsAAA0BczfAACsAAA0BdKDBdFjBc6bBc5fAAC2AAA0BdArBc9pAAAEBc_fAABgAAA0BdEfBdDtAAD8AAAcAAA0BdJrBdIpAAAEAAEIAAGKBdQjBdPfBdOtAAD8AAAcAAA0BdUrBdTfAABgAAA0AAGKBeLBBdujBdhDBdarAACEBdgfBddpAACcBdftAAD8AAAcAAA0BdpbBdkrAACEBdofBdntAAD8AAAcAAA0BdtfBdstAAD8AAAcAAA0BeKrBdzDBdypAAAEAAEIBd1bAAGMBeJfBeItBeHXBd6JAAD-BeGvBeFpBeEZBeDhBeClBeBnAACuAADoAADkAAGmAACKAAEIAACkAACIAAAcAAA0AAGKAAAqAAEsBf5bBfMDBfLpBecHBeZVBeUBAACqBeWrAAACBeYtAAAeAAAcBebfAAAGAAA0Be6VBefrAAACBehBAACqBe5LBe4fBe3tBemjAABGBe2lBepJAAGoBe1vBe0nBezXBeuTAAD2BeyZBexhAACuAABoAACKAACIAACmAACoAACgAAAcAAA0AAAqBfKBBfJLBe-rAAACBfIfBfHtBfEJBfDXAAEaAACIBfGjAACcAABWAAAcAAA0AAEsAAEYAAAYBf4HBfpBBfYVBfXpBfSjAABGBfWJBfVfAABEAAA0AABmAAAYBfoLBfnpBfgrBfdjAACEBfffAABgAAA0BfmJBfljBfkfAABaAAA0AABWAABmAAAYAAEsBf3VBfujBftpAABGAAAYBf2pBf1rBf0LBfzfAABgAAA0AAAMAACMAAAYAABsAAAiAAAWBmKHBjdBBhwDBghVBgAbAACqBgcNBgDLAAAMBgNjBgKdBgHfAAAuBgJrAABWAAA-BgMfAACsAAA0BgXdBgWrBgRfAAAuBgVJBgUtAAEiAAByAAH6AAGKBgbpBgafAAAGAAA0AAEIBggdBgffAAAuAAAkAAAWBhLLBgkNAAAMBg4bBgxpBgwJBgpfAAAGBgrtAAAeBgvdBgujAACcAAD8AAAcAAH6Bg3dBg2JBg1tAAAeAAB2AAH6AAAYBhCpBhBJBg8jAACcBhAdBg_fAAAGAAAkAAAWAAH6BhKdBhJJBhIjBhHtAACiAAAmAABGAAH6AAAWBhZbBhYdBhVjBhUJBhRpAACcBhTfAAC2AACQAAH6BhXfAAC2AACQAAEsBhvNBhmjBhldBhkfBhfpAAAGBhjrBhitAACiAAC0AAB4AABCAAEsBhudBhtrBhsfBhrpAAAGAABGAABCAAB4AAEsAADcBjOdBiJVBiEbBh1fAAAuBiDrBh4jAABWBiCpBiBJBh-LBh9NAADcAABOBiAlAAEeAADkAAH6AAHKAAA-BiINBiHfAAAuAAAyAABOBilLBikNBiXbBiOfAAAIBiQtAAHEBiWrBiVjBiUpAABcAAHKAAD8AAA-BijrBiifBifjBicpAAAKBietAACiAAGeBihpAAAKAABGAAAyAAACAABOBjNbBiyjBixJBispBirfAABaAACQBiwfBivtAACiAAHYAACQAAH6BjMpBjLrBjKJBjJXBjIfBjHNBi6TAADyBjGZBjFhBjElBjDnBjCtBjBvAACuAADiAAByAADoAADkAADqAADsAABOAACQAADmAAH6AAGKAAEqAAGqBjcNBjVVBjUbBjTfAABEAAA0AAAABjbLBjatBjZbAAHEAAAAAAAcAAEsAABOBlRDBj4bBj3LBjyVBjjNAADcBjppBjmjAABGBjotAAAeAAEMBjxdBjujBjttAAAeAAB2BjwtAAAeAAB2AAAYBj2JBj1fAAC2AAHWAAH6AAAwBk0VBkTNBkSLBkHjBkEdBj_pAABcBkBrAABWBkDtAAHwAAH4BkGtAAHwAAAcBkPdBkKpAAFEBkOrBkNfAAHCAAH8AACEBkRfAAHCAAA0AAAwBkzdBkyrBkXjAABWBkxtBkapAAAgBkwLBkvJBkufBktlBksnBkjTBkiXAAD2AADMBkrvBkqXBkpZBkohAACuAADSAADKAADMAADQAADUAADWAAAkAAH6AAAwAAAmAADwAAAWBlQLBlPNBlIjBlHJBk6pAABcBlGdBlFrBk-TAABQBlEfBlDhBlClAAG-AAGWAAGQAAGaAAGMAABAAAH6BlOfBlNtBlMpAAAGAABGAAEMAAGaAAGAAAAwBmJNBmILBlhVBledBlbjBlYpAABcBlarAABWAAAEBldpAAFEAACcBlgbAADcAAAABmHbBmGdBlxjBlwfBltrBlsXBlptAAD6BlrpAABcAAHYAAEQBlvtAAD6AAH4AAHWBmFfBmErBmDXBl2TAADyBmCtBmBZBmAhBl_lBl-nBl9vAACuAAHQAAHOAAHSAAHUAAGOAAEMAAEQAACEAAHWAABAAACqAAAwAABOAACO"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(1, 6, 9), (1, 6, 10), (2, 6, 9), (2, 6, 10), (3, 5, 7), (3, 5, 8), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 7), (4, 5, 8), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13537
