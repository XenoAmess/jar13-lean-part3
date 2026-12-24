module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0642

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1856, 1856, 1408, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 72, 80, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [65], [66], [72], [132], [513], [258], [136], [257], [260], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572876, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572960, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨387, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨1065814, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557910, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573718, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1286, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨558672, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1157, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨557068, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨560128, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3084, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨1068032, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13446, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨1067141, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1079430, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24582, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1575045, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2277, ⟨[(0,6), (3,6), (3,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨14566, ⟨[(1,6), (3,6), (3,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨208896, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨53257, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1069065, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20485, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨57354, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨59523, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨256128, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1073162, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2185, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨2314, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨24682, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨198794, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨1075456, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26976, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨196992, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨198921, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨38028, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59648, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨252160, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40970, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨58192, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨253961, ⟨[(3,5), (4,5), (0,6), (4,6), (1,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44038, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨220170, ⟨[(1,6), (4,6), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨23561, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨218368, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨41353, ⟨[(0,6), (4,6), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨249866, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50442, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27658, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨12672, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨12291, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨247049, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1150976, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨443728, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328320, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨602118, ⟨[(1,6), (3,6), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨393984, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨340022, ⟨[(1,6), (3,6), (2,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨329936, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394544, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨12982, ⟨[(1,6), (3,6), (2,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨14474, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨2620, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨329916, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨592012, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [72]⟩⟩,
  .edge ⟨442426, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393306, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨49978, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨858, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨328880, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨417840, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨25392, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨450640, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨442454, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393270, ⟨[(1,6), (3,6), (2,7), (3,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨1575936, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221189, ⟨[(0,6), (3,6), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨822, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨55555, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395600, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨444720, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51462, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13546, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨1257, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨248069, ⟨[(3,5), (4,5), (0,6), (3,6), (1,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨376917, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨406144, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1179658, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1180041, ⟨[(0,6), (4,6), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1181952, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1181827, ⟨[(0,6), (1,6), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨385107, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352307, ⟨[(0,6), (1,6), (2,7), (3,7), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨387587, ⟨[(3,5), (4,5), (0,6), (1,6), (2,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1628, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨394588, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨657676, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [72]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25731, ⟨[(0,6), (1,6), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨353795, ⟨[(0,6), (1,6), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨395580, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨453120, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328924, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨419328, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨50313, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328118, ⟨[(1,6), (3,6), (2,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨378377, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨385801, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197766, ⟨[(1,6), (3,6), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨396374, ⟨[(1,6), (3,6), (2,7), (4,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨394758, ⟨[(1,6), (3,6), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨49849, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨729, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨1182726, ⟨[(1,6), (3,6), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21168, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨53968, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨343126, ⟨[(1,6), (3,6), (2,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨330837, ⟨[(0,6), (3,6), (2,7), (4,7), (3,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨327733, ⟨[(0,6), (3,6), (2,7), (3,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨1129478, ⟨[(1,6), (3,6), (3,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨376889, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327769, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨414128, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨329221, ⟨[(0,6), (3,6), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨446928, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨693, ⟨[(0,6), (3,6), (2,7), (3,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨49877, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393653, ⟨[(0,6), (3,6), (2,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨342538, ⟨[(1,6), (4,6), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨442837, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨395786, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨330249, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨24965, ⟨[(0,6), (3,6), (0,8), (1,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨352688, ⟨[(2,7), (3,7), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨385488, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14601, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨13573, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨340736, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1313280, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨408073, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨20870, ⟨[(1,6), (3,6), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨377302, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨378064, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53642, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨377274, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328154, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨407045, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨14693, ⟨[(0,6), (3,6), (3,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨197893, ⟨[(0,6), (3,6), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨1587461, ⟨[(3,5), (4,5), (0,6), (3,6), (1,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨667653, ⟨[(0,6), (3,6), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨589829, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2406, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨222336, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨328451, ⟨[(0,6), (1,6), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨394419, ⟨[(0,6), (1,6), (2,7), (3,7), (0,8), (3,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨413747, ⟨[(0,6), (1,6), (2,7), (3,7), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨443603, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨446547, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1127776, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1127692, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42252, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1155456, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1115276, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1066576, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1116288, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21763, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1114121, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340058, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41683, ⟨[(0,6), (1,6), (2,7), (4,7), (0,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨368723, ⟨[(0,6), (1,6), (2,7), (4,7), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1156230, ⟨[(1,6), (3,6), (0,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨1155075, ⟨[(0,6), (1,6), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨217094, ⟨[(1,6), (3,6), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨1130501, ⟨[(3,5), (4,5), (0,6), (3,6), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨1117189, ⟨[(0,6), (3,6), (3,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36873, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨39941, ⟨[(0,6), (3,6), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨240645, ⟨[(0,6), (3,6), (3,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨436736, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36965, ⟨[(0,6), (3,6), (3,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1220608, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨405557, ⟨[(0,6), (3,6), (2,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨39477, ⟨[(0,6), (3,6), (2,7), (3,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434256, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨679936, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨39171, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1574480, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨690432, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨415235, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨1065056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1466448, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1067568, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1064972, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26892, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨1071363, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1459536, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1066250, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1067270, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13109, ⟨[(0,6), (3,6), (2,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨1967440, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1574154, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1180940, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1325365, ⟨[(0,6), (3,6), (2,7), (3,7), (1,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310800, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37715, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405593, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨610304, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1914378, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1912890, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨559366, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨566403, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (3,8), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨656515, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨1197187, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (3,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨1216515, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨614403, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨1075331, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1071232, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨562435, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨566528, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨393859, ⟨[(0,6), (1,6), (0,8), (2,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨688138, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1073545, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622601, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622986, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22752, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨678026, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨379056, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27194, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨354490, ⟨[(1,6), (4,6), (2,7), (3,7), (0,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨616586, ⟨[(1,6), (4,6), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨354617, ⟨[(0,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨616713, ⟨[(0,6), (4,6), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329011, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨407740, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨407760, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨1194112, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655366, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨51333, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨247942, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655749, ⟨[(0,6), (3,6), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1200512, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨1196421, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (1,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨1196038, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨1216896, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨235776, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨561542, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (1,8), (0,9), (4,9)], [66]⟩⟩,
  .edge ⟨1130886, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (1,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨1116419, ⟨[(0,6), (1,6), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1193100, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13673, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨13145, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨590214, ⟨[(1,6), (3,6), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AtMdATVXAI6fADtRAAGbAABaABcFAAJDAAC-ABBBAAMHAAAAAAOPAAH6AAQVAABqAA6jAAThAADEAAnLAAWNAAACAAeTAAZJAADUAAblAACKAAdZAAA6AAFuAAmlAAhJAAC8AAjnAAGWAAlpAADOAAGUAACGAAxlAAqTAACKAAwJAAtNAAC6AAvZAAA6AADAAAAYAA5JAA4TAA1NAAAaAA3ZAAA6AADAAACGAACmAA8ZAAA6ABAhAA_pAAF6AADKAAA0ABDHAAAAABLjABKZABHpAADOABJhAABcAAFsAAB-ABbpABOVAAAkABaZABRPAABmABXLABUNAAACABWhAACCAABUABZhAACCAABUAAB-AADKACGZACBBABgHAAA2ABypABjDAAC4ABljAADOABnVAAAkABpPAABmABvLABsNAAACABuhAACCAAD0ABxhAACCAAD0AB0DAAC4ACAjAB3hAABcAB5VAABqAB9NAB8PAABmAAFkAB_PAABmAAFkAADKACDPAABmACFVAABqAAAcACIVAABqACojAChDACMHAABIACOpAADOACYBACVNACSPAAAKACUhAABUAAFkACXnAAGWAAAGACghACdNACcPAABSAAAcACfPAABSAAAcAAFsACnPACkhAABSACmnAAGWAACIAAAmADUDACzBACsHAABIACwpACvhAAIOAAA0ACyPAAAKAAIQAC1HAABIADThADSPADFNAC6LAAACADAlAC9JAACOAC_TAACGAAAYADEJADDTAAAaAAFAAAGKADNJADMLADJTAADUADLlAAHkAAFAAAAWADRlADQTAACGAADaAAG6AAAcAAA0ADsBADrhADaHADZPAABGAAAmADqpADnLADeNAAACADkTADhJAADUADjPAAFoAAAmADmPAAFoAAAmADpPAAFoAAAmAADKAAA0AAB-ADvVAABqAG5FADyHAAAAAFKPAD1BAAH6AEZpAD4ZAABmAD-jAD7bAAGIAD9DAAIEAAB-AESNAEBLAAACAEDhAAFoAELlAEKDAEHJAAG2AEJTAAEwAAAYAABUAERDAEQTAEPJAAAaAACQAACKAABUAEUhAAFoAEYbAEXDAAAsAABUAAA0AFBDAFAhAEdjAAH8AEvLAEgNAAACAEmJAEjTAADUAEllAAHkAACKAEulAEpZAABmAErTAACGAEtbAAAsAAIUAAG2AE7JAEyZAABmAE4NAE1TAAAaAE3lAACOAACKAE6bAAAsAAISAE_lAE-TAACGAAAYAACQAAFsAFJhAFIjAFFbAABCAFHZAABmAAB-AADKAAFsAGIjAFxbAFODAAAsAFwBAFRhAAC0AFhlAFUTAADmAFaNAFXJAACsAFZLAAACAAAYAFgJAFdnAAGQAFfpAAGIAAGwAACkAFpNAFkLAAACAFoJAFnTAAAaAACGAACmAFvJAFsnAAGQAFupAAGIAAGwAAE-AAAKAF1BAF0ZAAA6AAB8AGHDAGANAF5LAAACAF7pAAIEAF_hAF-ZAAF4AAB8AAFsAGGZAGDhAAF4AGFpAAIEAAFsAAB8AAAKAGUBAGThAGMpAAF6AGSDAGPbAAAsAGRZAAA6AAB8AADKAABSAG4DAG3hAGoLAGZNAAACAGnpAGiTAGdZAACCAGfJAADUAGhbAAAsAAB8AGkZAACCAGmbAAAsAAB8AADMAG2NAG1pAGsZAACCAGyTAGvJAAAaAGxbAAAsAAB8AG0bAAAsAAB8AADMAADCAABSAAAKAI5DAHOHAG9bAAA-AHJBAHAZAAA2AHEhAHDPAABGAAB8AHIjAHHPAABGAAB8AAA0AHNZAHMPAABmAAAcAAEsAIOpAHvPAHSZAABmAHabAHVBAABAAHXjAAGIAHZhAAFoAAFEAHuBAHpLAHeNAAACAHkTAHhhAAFoAHjjAADQAAA0AHmhAAFoAHojAADQAAA0AHrjAADQAHthAAFoAAA0AAEsAINBAH2bAHzjAAGIAH1hAAF2AABSAIGLAH5NAAACAIFZAH8hAACCAICTAH_JAADUAIBjAAHKAABSAIEjAAHKAABSAAB8AIMZAIJhAACCAILjAAHKAABSAAB8AAAcAImBAIljAIWbAIThAABUAIVPAABAAAFkAIeNAIZhAABUAIdPAIcZAABmAAFeAAFkAIghAABUAIkPAIjZAABmAAFeAAFkAAGyAI4PAI3hAIwNAIrZAABmAIvjAIubAABCAAEsAAGyAI2jAIzbAABCAI1ZAABmAAEsAAGyAAFsAAAcAAASALgpAJtHAI-FAAGgAJWDAJJBAJCRAABIAJEPAABGAJGbAABEAJIZAAA4AAB8AJLVAAAkAJNbAABEAJPjAADKAJRRAABIAJVZAJUPAAHQAAAcAAEsAJiBAJZPAABGAJbVAAAkAJhRAJejAADOAJghAAFsAAD0AAASAJkVAAAkAJsPAJrRAJojAADOAJqhAAFoAABUAAASAAAcAKbFAKEBAJxPAAAoAJ5DAJ0RAAGqAJ2hAAF6AJ4jAAIEAABSAJ7hAAF6AKDbAJ-RAABOAKCnAKBjAAGQAABSAAHeAABeAKSDAKHRAAGqAKJjAAIEAKRZAKMPAAHQAKOVAAAkAKQbAAAsAAByAAF-AKabAKVRAABOAKZPAKYZAAHQAAF-AAAKAABeAKdVAAAkALFPAKsRAKhjAADOAKnDAKkBAAAKAKmZAAHQAAF-AKrnAKqbAABOAABeAAAeALEbALDnAKwZAAHQAK-NAKzLAAAIAK5lAK2JAAG2AK4TAAEwAAAYAK9BAK8DAAHOAAASAAF-ALCBALBDAAHOAAASAAF-AAAeAAFgALTRALSBALLDALKZAAGkAABYALNjAADOALRnALQbAABOAABeAAAeAAAcALfBALeDALdbALcnALZhAAHMALbjAAGQAABSAAAeAAFgAAASAAAcAQ8HAPjbAMkDALlFAAAsALxBALoZAAB-ALwhALrPAABGALtRAABIALvjAABUAAIGAACCALzVAAB6AMjPAMghAL3ZAACUAMNNAMCJAL7lAACOAL9RAABIAL_TAAAaAMBjAABMAACKAMEjAABMAMGLAABKAMIRAABIAMMTAMLlAACGAACQAAAYAMfLAMYJAMRjAABMAMTRAABIAMVTAAHmAMXlAAHoAACKAManAAHqAMeTAMdlAACGAAG2AAAUAAGGAMiZAACUAACCAAAcANYRAMxBAMoFAAGiAMqZAAEqAMwhAMtjAABWAMvnAAHuAAH4AACCANNjAM0FAAGiAM6hAM3PAABSAM5VAAA8AAAcANKLAM9VAAA8ANDlANAJAACoANCnAAGQAAFKANJTANGJAACqANINAABQAAG2AAESANMnAAGQAAFKANPFAAGiANRVAAA8ANXhANWPANVZAAB8AAHKAAAcAABUAN0BANjFANcPAABGANeZAAA6ANihANhjAAC0AAIGAACCANlPAABGANtjANonAAGQANsZANrVAABuAAASAAIKANzhANynANxZAAG8AAIGAAH4AABSAOwjAOnFAN4VAAAiAN6nAAGQAOQNAOPZAN-LAAAWAOOPAOHJAOClAAH0AOETAAAaAOGhAAA0AAFSAONTAOKhAAA0AOMlAADIAAHwAAAYAAAKAAHSAOmLAOdJAOcZAObPAOWlAACoAOYTAACWAOahAAA0AAFSAAAKAAHSAOlTAOkZAOjPAOilAADIAAG2AAAKAAHSAAAUAAAEAOpnAAGQAOvPAOuVAOthAAFQAAFKAAASAAAKAPiPAPbFAPahAPHNAO2VAAAiAO4LAAAWAPAJAO7TAAAaAO_ZAO-lAACOAACKAAHKAPGTAPFZAPElAACGAACQAAHKAAAYAPJnAACaAPLVAAAiAPVJAPULAPPTAACWAPTZAPSlAACYAACKAAHKAAAEAPZTAPYlAACGAAGuAAAUAABUAPhhAPgZAPfVAABgAAASAAHKAABUAAAKAQpZAP8VAPnBAABuAPzDAPyjAPrFAAAiAPthAABsAPvPAABgAPxRAABIAAFiAAGIAP7hAP2PAABgAP6jAP5RAABwAAAKAAGIAAF2AQSPAQRjAQEDAQBRAABIAQDnAAHiAAHUAQGBAABGAQQhAQJnAAG8AQNNAQMRAABSAAHUAQPRAABSAAHUAAF2AAGIAQkRAQVDAABIAQdBAQYFAAA6AQcjAQbhAABWAAF0AAGIAQjjAQiFAQhnAADeAAHEAAAcAAGIAQohAQnnAAG8AAHUAAFiAQ7jAQyRAQtDAABIAQxhAQwBAABWAAB-AACCAQ6PAQ1BAABGAQ5DAQ4hAABMAACCAAB-AAB8AAGIAR6bARRFARIBARBDAAAsARHjAREZAAA6ARGhAAC0AACCAADKARKDAAAsARQjARPhAROZAAA0AAF-AAFsAADKAR5nARUjAAGQARoVARfZARYRAAA8ARaPAABgAReBARdDAAB-AADKAADMARnBARmDARjRAAA8ARlhAAHMAACCAADKAAF-AR4RARxhARsZAAG8ARwBARvDAAHMAADKAAF-AR3PAR2BAR1DAAAKAADKAAFsAAFkAAGyAAAGATUDASzFASsBASrjASAhAABUASIPASDVAAAcASFRAAAKASHZAAA6AACCASqRASLVAAASASbJASSLASPlAACwASRTAAC2AACGASYNASVTAAAaASXZAAA6AACCASanAAH4AAAEASlLASeNAAFOASiTAShZAAA6AACCASknAAH4AAAUASpTASolAACKAACmAAAYAAFiAAGIASyhASxjASwZAAF4AAF-AAGIAAFsATNBATCVATBjATAnAS5PAAHGAS7hAABUAS_RAS-ZAAFqAACCAAFiAAAGAAGIATMRATFPAAAKATLhATKnATJjAABUAAGIAAAGAAFkAAFgATTZATSnATRhAAG8AAFsAAAGAAF-AABeAZXFAUqHATZfAAAAATbpAAGgAUHbATwZATfDAAAsAThBAAA6ATrjATkhAAA0ATqPATnVAABgATpnAAGQAAAgAAFoATvRATuPAAB8AADQAADOAT-jAT9hAT6VAT1BAAC0AT3DAAAsAT5RAAA8AAGSAT8nAAGQAAAgAACCAUGRAUBDAAAsAUFBAUEPAAEkAABmAAHKAADOAUpjAUoRAUXVAUMDAAASAUShAUPBAAFEAURZAABwAAB-AUWPAUVBAAAcAAF2AAFoAUnnAUghAUbDAAH4AUdBAAFKAUfZAAG8AAB-AUmPAUjDAAH4AUlBAAH-AAF2AAFoAAAgAAB2AAGIAXeBAVzDAVcjAUvhAABUAVXPAUyVAAAcAU0RAAAKAU2bAAAsAVWfAVHNAU6LAAACAU8pAAIEAVCTAU_JAAEYAVBnAAH4AACyAVGlAVFJAACuAAAYAAEwAVJpAAIEAVVLAVQJAVNTAAEWAVPlAACwAAEwAVUTAVTlAAHWAAG2AAAaAACgAAB2AVZbAAAsAVbpAAIEAAFoAVoRAVfbAAAsAVhPAAAKAVjZAAA6AVnpAVmhAAF6AAA0AAH2AVqbAAAsAVyfAVtZAAA6AVxhAVwpAAF6AADOAAA0AAB2AXJjAWcbAWbRAV4PAAEkAV6hAAC0AV8VAAA8AWapAWLNAWALAAGaAWGlAWDJAAGcAWFTAACKAAAYAWIfAAGIAWKZAAA6AABmAWZLAWSJAWPZAAA6AWRfAAGIAABmAWYTAWVZAAA6AWXfAAGIAABmAAAaAACgAAFoAABIAXIRAXFPAWghAABSAWiZAAA6AWkpAAICAXEfAWzlAWuNAWpJAAEeAWrnAAH-AWtVAAAcAACyAWwVAAAcAWynAAH-AACyAXDTAW8NAW3JAAEYAW5nAAH-AW7LAAACAAHAAXCJAW_LAAEWAXBVAAAcAACgAAFuAAEcAABeAXHZAAA6AACUAABIAXdRAXSbAXNPAAEkAXRhAXQpAAF6AADKAABMAXUZAAA6AXcPAXbfAXahAXZpAAF6AADKAAA0AABeAACUAABIAYuDAXtjAXsPAXphAXkRAABSAXmbAAAsAXoZAAF4AAEqAXrpAAIEAAFsAABGAYhRAYgPAXxZAAE0AYdhAX0bAAAsAYcfAYHNAX4pAAIMAYAlAX7JAAE2AX9nAAIWAX_VAAASAACyAYGTAYDnAAIWAYFVAAASAACyAAEwAYRlAYKVAAASAYQLAYNJAADuAYPTAACGAAAaAACgAYTpAAIMAYbJAYaTAYXLAAC2AYZVAAASAACgAAEwAAG2AAF-AYfbAAAsAAA0AABGAYtPAYkbAAAsAYsfAYrZAYqhAYppAACCAADOAABWAAEqAAB2AABGAZWRAZFjAY8bAY7PAY0hAABSAY6pAY3ZAAB8AY5fAAGIAAF-AAFsAABGAZEPAZDZAZAhAABSAZCpAAIAAAFsAAB-AABGAZVPAZQfAZPhAZOpAZLZAACCAZNbAAFiAAB-AADKAABUAZUbAZTZAAB8AAF-AABeAABGAABIAonVAg0RAcRPAZcbAAA8AZeZAABgAa4BAZhDAAAKAZxHAZqhAZlfAADsAZnjAABSAZppAAFsAAGIAZwjAZtpAADMAZvfAADsAACCAAA0AaTjAZ0hAABSAaSfAaDNAZ8JAZ5TAAFMAZ7lAACEAAEcAZ-LAAACAaClAaBTAACKAACWAACMAaLlAaKLAaHJAACQAaJTAACKAAAaAAAWAaRJAaQTAaPLAAAYAAAWAAEcAAFuAABeAa3fAamNAaXLAAACAafJAaaTAAFMAaelAadhAAE4AAA0AAEgAallAakhAajTAACGAACWAAA0AACwAawlAavhAauLAarJAACmAatTAACGAAAaAAAWAAA0Aa2JAa1TAa0LAAAYAAAWAAEgAACeAABeAbkhAa7jAABSAbdfAbcDAa_HAAB4AbNNAbCLAAACAbIJAbFTAAFMAbHlAAE4AAEyAbMTAbLlAACGAAGKAACWAbVlAbULAbRJAACmAbTTAACGAAAaAAAWAbbJAbaTAbZLAAAYAAAWAAEyAAG6AAB-AbjHAbipAbhDAAGoAAB-AAGIAAF-AcQDAbrHAbopAAGoAbqfAAB4AACCAcPfAb-NAb9pAbwLAAACAb2JAbzTAAFMAb1lAAG2AAEiAb8jAb7TAb6lAACKAAEIAACWAAA0AAFsAcIlAcHjAcGLAcDJAACQAcFTAACKAAAaAAAWAAA0AcOJAcNTAcMLAAAYAAAWAAEiAAEOAAF-AAB-AetHAcgDAcVfAAB4AcXpAAGoAcfZAcabAAA8AcehAcdjAABwAAGIAAFoAABmAdwBAdlfAc-hAclZAAA2AcnbAAA8Ac5NAcwJAcrlAAEOActTAAFMAcvpAAFsAAEwAcyLAAACAc0jAACAAc4TAc3lAADwAACwAACSAc7jAACAAc9pAAFsAAH2AdAbAAA8AdCZAAA2AdUNAdTpAdGLAAACAdMJAdJTAAFMAdLlAAG2AACGAdSjAdRTAdQlAACKAACMAACSAAA0AAFoAdkjAddlAdcLAdZJAACQAdbTAACKAAAaAAAyAdjJAdiTAdhLAAAYAAAyAACGAACOAAA0AdvZAdopAAA4AdqbAAA8AdujAdthAABwAAFoAAGIAABmAeUjAdzbAAA8AeTZAd2hAABwAeSpAeFNAd-JAd7lAAGmAd9TAAFmAACGAeALAAGaAeETAeDlAACKAAEIAAEWAeNJAeMLAeJTAAAYAeLlAACQAACGAAAwAeRTAeQlAACKAACOAAAaAAFoAAB-AeWbAAA8AesZAerpAemNAebLAAGaAelhAeiJAefTAAFmAehlAAG2AAHWAeknAAG8AAH4AABUAeqhAepnAAG8AAH4AABUAADQAAB-AgzBAewbAAA8Af8DAezZAAFqAfZhAe2jAABUAfYfAfHNAe6LAAACAfATAe9JAAFMAe_lAAFSAAHyAfGlAfFpAfEJAAG2AACWAAH2AADIAfPlAfOLAfLJAAHwAfNTAAFSAAAaAAAWAfXJAfWpAfVLAfUTAAAYAADIAAAWAAH2AAH0AABmAf7pAfqNAfdLAAGaAfjJAfgTAAFmAfilAAG2AACGAfplAfoTAfnjAACKAAA0AACWAACYAf0lAfzLAfyjAfvJAACQAfxTAACKAAAaAAA0AAAWAf6JAf5TAf4LAAAYAAAWAACGAACOAAFoAgejAgdZAgAhAABwAgcpAgPNAgIJAgFlAAGmAgHTAAFmAACGAgKLAAGaAgOTAgNlAACKAACYAACWAgbLAgWJAgTTAAAYAgVlAACQAACGAgaTAgZlAACKAACOAAAaAAAWAAFoAACUAgyZAgxnAgwpAgtNAgkLAAAIAgqJAgnTAAFmAgphAAG8AABMAgshAAG8AABMAgvhAAG8AABMAADKAAH4AACUAABGAkWjAjFDAhqbAhTBAhCHAg7fAAA-Ag9pAABEAg_PAADgAhBhAABUAAFoAhEPAADgAhGhAABUAhSpAhNNAhKfAAGIAhMnAAGQAAAeAhPfAAGIAhRnAAGQAAAeAAFoAhjHAhWfAAA-AhYpAABEAhePAhbZAABgAhdhAAFQAACCAhihAhhZAAA0AABmAAFoAhpPAhmhAAFQAhonAAGQAAFKAABGAikBAijfAhyHAhvZAAA2AhxPAADsAAB8AiOPAiDNAh2pAAHIAh8TAh5JAAFMAh7nAAHGAAAGAiClAh_JAAFYAiBnAAHGAAAGAAEwAiFpAAHIAiLTAiIlAAHWAiKnAAHGAAAGAiNnAAHGAAAGAiQhAABUAieNAidpAiULAAACAiaJAiXTAAFMAiZZAAHKAAB8AicZAAHKAAB8AAFoAiipAihZAAHKAAB8AAFoAAB2AjAHAi_fAiwNAippAADKAirnAAHYAivPAiuZAABgAAFGAAAuAi4ZAizhAAB0Ai1PAABgAi3pAADKAAFoAi-LAi7pAADKAi9nAAHYAAFGAAFCAAB2AjEPAjDZAABgAAEqAABGAj3PAjubAjrfAjiNAjVJAjMlAACsAjOTAAFMAjQhAAFQAjUBAjTHAADsAABIAAFSAjXhAAFQAjZLAAACAjdBAjcHAADsAABIAjhTAjgpAAGIAAIOAAC2AjqHAjlBAADsAjnhAAFQAjppAAGIAAIOAABIAjtnAAGQAAHCAj2fAjxZAABgAj1BAj0HAADsAABIAAB-AAB2AkVBAkUHAkLfAkAhAj9ZAAA2Aj_bAABkAAB8AkCZAAA2AkKbAkHNAkGpAAGIAAFoAkJpAAGIAAFoAAB8AkTZAkQhAkPnAAG8AAHCAkSpAAA4AAFoAABmAABIAAAKAm0HAl9fAkqBAkbZAAA2AkdPAADsAkphAkobAkhDAAA-AklNAkkpAAFsAADOAknpAAFsAADOAAB8AABSAlaDAktbAAA-Ak1ZAkwPAABgAk0hAkzpAACCAADOAABSAlZPAlINAk5LAAACAlBJAk8TAAFMAlAlAk_hAAE4AAA0AACKAlHlAlGhAlFTAACGAAGsAAA0AAGKAlSlAlRhAlQLAlNJAACmAlPTAACGAAAaAAFCAAA0AlYJAlXTAlWLAAAYAAFCAACKAAC6AAB8Al8PAl7hAleZAABgAluNAlhLAAACAlnJAlkTAAFMAlmlAAE4AACKAltbAlsTAlrlAACGAACwAAC2AAB-Al6LAl1lAlyJAACmAl0TAACGAAAaAl5JAl4TAAAYAACKAAC6AAFOAABUAAAKAmzpAmcZAmbnAmSNAmDLAAAIAmFBAAA4AmLJAmITAAFmAmKlAAG2AACKAmNPAABgAmRDAmQhAAG8AABSAAAKAmUBAAA4AmWPAABgAmaDAmZhAAG8AABSAAAKAAGWAmybAmfDAABEAmxnAmwBAmtNAmkLAAAIAmqJAmnTAAFmAmphAAFsAAIIAmshAAFsAAIIAmvhAAFsAAIIAAGSAAGWAAB2AADOAomDAn7BAn6nAm9bAm6hAAHMAm8PAADgAABSAn5fAngNAnBLAAACAnRJAnETAAAUAnKZAnHhAAG8AnJPAABgAABSAnQlAnPPAnOhAAE4AAA0AAB8AACKAnXZAnUhAAG8AnWPAABgAABSAnfPAneTAndhAnclAACGAADkAAA0AACWAAB8AnmZAnjhAAG8AnlPAABgAABSAn4PAnxlAnwLAnvhAnsJAACmAnuTAACGAAAaAAA0AAAWAn3JAn2TAn1LAAAYAAAWAACKAAC6AAB8AAB2AADeAolPAoknAn_ZAABgAojfAoSNAoDLAAACAoLJAoGTAAAUAoKlAoJhAAE4AABWAACKAoRlAoQhAoPTAACGAACWAABWAADkAoclAobhAoaLAoXJAACmAoZTAACGAAAaAAAWAABWAoiJAohTAogLAAAYAAAWAACKAAC6AAF-AADeAABGAABIAtLHArQBAqZfApYDAotbAAA-AovZAAA2ApPjAoyhAABUAo0pAADKApANAo_PAo8TAo5JAAD8Ao7nAAHYAACyAo-nAAHYAACyAAFoApOPApNLApITApFJAAD6ApHlAAHWAAG2ApMJApLlAACcAAEwAAAaAACgAAFoApXhApSpAAFsApWRApVPAAAKAAH2AADOAAA0Ap2pApbZAAA2AplbApejAAGIApkRAphPAAByApjhAAFsAAD0AAASApnhAAFsAp1PApwNAprLAAACApvjApuRAADMAAASAAA0Ap0jApzRAADMAAASAAA0AAAmAqYjAp5ZAAA2AqDbAqANAp9hAABkAp_nAAGQAACyAqCnAAGQAACyAqXhAqKNAqJPAqInAAHcAACyAAAmAqWLAqVPAqQTAqPRAABSAAASAqUJAqTRAABSAAASAAAaAAAmAACgAAEKAAD-Aq3pAqsDAqdbAABEAqrRAqgjAADKAqmNAqjhAAFsAqlZAAA4AAA0AqoZAAA4AqqPAAAKAABmAAB2Aq2RAqzPAqwjAADMAqybAAHaAABoAq1ZAAA4AABmAAASArPnArEbAq7jAAGQArDDAq-hAAHMArCRArBPAAAKAAFoAADOAAD-ArOjArNDArIhAABUArMPArLRAAAKAAB2AAFoAABoAAGIAAAgAsqDAsXfArUbAAA-AsMpArXjAADKArnZArahAACCAriNArdLAAACArhPArgRAAE6AAFEAAAcArmPArlRAAE6AAFEAAAcAsLRAr2LArrNAAACAr1hAr0PArxTArwnAAHeAAFIArznAAHeAAFIAAAcAAA0AsCJAsBNAsAhAr_PAr8lAAE-Ar-TAACkAAFAAAAcAAA0AACgAsKlAsJPAsIhAsHTAACGAAAYAAA0AAAcAAGKAAEsAsWhAsVnAsUPAsRRAAHeAsTZAAG8AAEsAAAcAACyAAF8AsjpAsabAABEAsiZAshnAsejAADKAsghAAG8AAGCAAAgAAGAAspnAsohAsnZAAG8AAGAAAF8AAAgAtKRAs5jAs4PAsvhAABSAs3pAsyZAAIAAs2bAs1fAAGIAAGAAAB-AAF8AAAcAtJPAtIhAtDfAtCpAs_ZAACCAtBbAAFiAAB-AAD-AtHZAtGnAAG8AAAgAAGAAABUAAAcAAASAAAiBHEXBBDFAx0VAtRHAAAiAvNBAt0DAtVRAAASAtnjAtYPAAAcAtahAABUAtgfAtdZAAGAAtfnAAAgAAG8AtipAAD-AtmZAtlbAAB-AAFiAACCAtpPAAAcAtzhAtspAAF8AtyZAtvbAAB-AtxfAAGAAAGIAAIAAABSAuIfAt9pAt4nAAAgAt6hAAF8At8ZAAGAAAG8AuHbAuAZAAGAAuCnAAAgAuGjAuFhAAGCAAG8AADKAABEAvMbAuVpAuMhAAF8AuOnAACyAuQPAAAcAuURAuTZAAEsAAG8AAHeAvLjAu8ZAuZRAAEsAuvLAukJAudlAAGKAufPAAAcAuhhAAA0AujTAAAYAACGAumNAACgAuohAAA0AuqPAAAcAuulAutTAAFAAACkAAE-Au7NAuyhAAA0Au0PAAAcAu4TAu3nAAFIAAHeAu6nAAFIAAHeAAACAvKhAvDNAvAPAAAcAvCRAAFEAAE6AvJLAvGPAAAcAvIRAAFEAAE6AAACAACCAADKAAA-AwFfAvopAvRnAAAgAvdbAvUjAAGIAvWDAABoAvchAvZPAAFoAvbRAAB2AAAKAABUAvnjAvgDAAD-AvmhAvjRAADOAvlPAAFoAAAKAAHMAAGQAv0DAvrRAAASAvvPAvuZAABmAAA4AvzjAvybAABoAAHaAADMAwEbAv3RAAB2AwDjAv-NAv9ZAv8PAABmAAAKAAA4AwChAwBZAAA0AAA4AAFsAADKAABEAxHDAwqpAwJjAAD-AwpZAwgbAwNhAAEKAwbNAwQLAACgAwSPAAAmAwYTAwVJAAAaAwXRAAASAABSAwaRAAASAABSAwdPAAAmAwfnAACyAAHcAwkNAwjnAACyAAGQAwohAwnnAACyAAGQAABkAAA2AxGZAw9bAw8hAwvPAAAmAw1NAwyjAAA0Aw0RAAASAADMAw7LAw4jAAA0Aw6RAAASAADMAAACAAFsAxFjAxARAAASAxEPAxDhAAD0AAFsAAByAAGIAAA2AxzbAxyZAxTjAxMhAAA0AxSpAxPRAADOAxRPAAH2AAAKAAFsAxxhAxwpAxlNAxYPAAFoAxaLAACgAxgTAxdJAAAaAxflAAEwAACcAxkJAxjlAAG2AAHWAAD6AxnPAAFoAxrTAxqnAACyAAHYAxvJAxunAACyAAHYAAD8AADKAABUAAA2AAA-A5oRA2HjAzqHAx5DAABIAylBAx8PAABGAx-nAADeAykZAyBfAAF-AyTNAyKlAyFJAAC6AyHTAACKAyJLAAAWAAAYAyMhAABWAyOLAAAWAySJAyRTAAAaAACGAACmAyjLAycJAyXlAADkAyZhAABWAybTAACWAACGAyiTAyflAACKAyhhAABWAAE4AAAUAAACAABgAynnAADeAzlbAyqfAAB2AzENAy_ZAyuPAAB8Ay2lAyxJAAC6AyzTAACKAy1LAAAWAAAYAy4LAAAWAy6hAAA0Ay-JAy9TAAAaAACGAACmAzDhAzCPAABSAABgAAG8AzkLAzVJAzQZAzJPAAB8AzLTAACWAzNhAAA0AzPlAADkAACGAzUhAzTPAABSAABgAAG8AzjTAzeZAzZlAACKAzbPAAB8AzdhAAA0AAE4AzihAzhPAABSAABgAAG8AAAUAAACAzphAzoPAABSAADgAAHMA0ifAztpAADOA0FZAzwbAAB2A0EDAzznAAGWAz1BAAGSAz5NAz4hAAIIAAFsA0DLAz-JAz9hAAIIAAFsA0CTA0BhAAIIAAFsAAFmAAAIAABEA0HnAAGWA0RNA0QBA0PPA0MDAAAKA0OhAABSAAG8AABgAAA4A0hLA0gBA0bJA0aPA0XDAAAKA0ZhAABSAAG8AABgA0fTA0elAACKAAG2AAFmAAA4AAAIA12BA1HDA0mPAAAKA0ohAABUA1GZA03NA0sLAAFOA0ylA0vJAAC6A0xTAACKAAAYA02JA01TAAAaAACGAACmA1FLA1AJA07bAAB-A09TAAC2A0_lAACwAACGA1ETA1DlAACKAAE4AAFMAAACAABgA11bA1uZA1LPAAB8A1dNA1UlA1PJAAC6A1RTAACKA1TLAAFCAAAYA1WhAAA0A1YLAAFCA1cJA1bTAAAaAACGAACmA1tLA1mJA1hlAAGKA1jhAAA0A1lTAAGsAACGA1sTA1plAACKA1rhAAA0AAE4AAFMAAACA10PA1xhAABSA1zpAADOAACCAABgAAA-A2GZA2FPA16hAABSA18bAAB8A2EDA2BNA2ApAADOAAFsA2DpAADOAAFsAAA-AADsAAA2A3ZDA2oPA2LBAAAKA2NHAABIA2XfA2QZAABmA2UhA2TpAAFoAAA4A2WnAAHCAAG8A2jhA2iZA2bbAAB8A2fNA2epAAFoAAGIA2hpAAFoAAGIAAA2A2nZA2mbAAB8AABkAAA2A2ybA2rfAAB2A2xZA2uBAAB-A2wHAABIAADsAABgA22fA21nAAHCAAGQA3ANA25HAABIA2_BA2-hA29pAAIOAAGIAAFQAADsA3OJA3NhA3MLA3JBA3GTAAC2A3IpAAIOAAGIA3LHAABIAADsAAACAAFQA3YlA3XTA3WhA3TBAAFSA3VHAABIAADsAAFQAAFMAACsA41bA38BA3hHA3ePAABGA3gZAAEqAABgA3jfAAB2A3zNA3sZA3nLAAFCA3rpA3qnAAFGAAHYAADKA3yhA3xPA3wpAAFoAADKAABgAAB0A37pA36nA33PAAAuA35ZAAFGAABgAAHYAADKA3-fAAB2A4wHA4VPA4UhA4HNA4EpAAFoA4GZAAB8AAHKA4JpAAFoA4TLA4OJA4NZAAB8AAHKA4STA4RZAAB8AAHKAAFMAAACAABUA4hNA4gpA4bTA4anAAAGAAHGA4flA4enAAAGAAHGAAHWAAHIA4vpA4qTA4llAAEwA4pJA4onAAAGAAHGAAFYA4uJA4tnAAAGAAHGAAFMAAHIA40ZA4zPAAB8AADsAAA2A5NBA4-HA45PAABGA49hA48nAAFKAAGQAAFQA5MfA5LpA5GPA5DhAAFoA5FZAABmAAA0A5KZA5JhAACCAAFQAABgAABEAAA-A5fHA5ePA5dhA5SpAAFoA5YNA5XfA5WnAAAeAAGQAAGIA5cfA5bnAAAeAAGQAAGIAABUAADgA5nfA5mpA5lPA5khAAFoAABUAADgAABEAAA-A-MPA7xHA5sBAABGA7wbA6lDA6EjA5xZAACUA5znAAH4A51pAADKA55NA54hAABMAAG8A6DLA5-JA59hAABMAAG8A6CTA6BhAABMAAG8AAFmAAAIA6GZAACUA6khA6JpAAFoA6XNA6MLAAAWA6SJA6PTAAAaA6RlAACOAACKA6WTA6VlAACGAACQAAAYA6fJA6eLA6bTAACWA6dlAACYAACKAAGaA6jlA6iTAACGAAFmAAGmAABwA7vZA7KhA6ppAAFoA67NA6ylA6tJAACOA6vTAACGA6xLAAAWAAAYA60LAAAWA62jAAA0A66JA65TAAAaAACKAACQA7JLA7EJA6_lAACYA7BTAACWA7DjAAA0AACKA7ITA7HlAACGAAG2AAFmAAGaA7ujA7NfAABmA7fNA7YlA7RJAAH0A7TpAAH2A7VLAAAWA7XTAADIAAAYA7aLAAAWA7eJA7dTAAAaAAFSAAHwA7tLA7oTA7jlAADIA7lpAAH2A7nJAACWAAG2A7sJA7rlAAHyAAFSAAFMAAACAABUAAFqAAA8A9_DA8wBA8NjA8MbA73ZAAB-A75pAADQA7_NA78hAABUA7-nAAH4AAG8A8LLA8ChAABUA8GJA8FnAAH4AAG8A8KTA8JlAAHWAAG2AAFmAAGaAAA8A8vbA8QZAAB-A8uhA8TpAAFoA8hNA8aJA8XTAAAaA8ZlAACOAACKA8cLAAAwA8gTA8flAACGAACQAAAYA8pJA8oLA8lTAAEWA8nlAAEIAACKAAGaA8tlA8sTAACGAAFmAAGmAABwAAA8A88fA8zZAABmA87pA86bA83jAAGIA85hAAFoAABwAAA8AAA4A9khA9jbA9iZA9RNA9CjAAA0A9KlA9FJAACOA9HTAACGA9JLAAAyAAAYA9MLAAAyA9QJA9PTAAAaAACKAACQA9TpAAFoA9hLA9cJA9XjAAA0A9ZTAACSA9blAACMAACKA9gTA9flAACGAAG2AAFMAAACAAA2AAA8A9-ZA99bA9sNA9rjA9qpAAH2AAFsAACAA92JA91LA90jA9xTAACSA9zlAACwAADwAACAAAACA98lA97TA96pAAEwAAFsAAFMAAEOAAA8AAA2A-LfA-KpA-DZAABmA-JbA-GhAAFoA-IjAAGIAABwAAA8AAGoAAB4BBCbBBBZA_oBA-9hA-SDAAB-A-4HA-VfAAF-A-nNA-elA-ZJAAEOA-bTAAEiA-dLAAAWAAAYA-gjAAA0A-iLAAAWA-mJA-lTAAAaAACKAACQA-ppAAFsA-3LA-yJA-tjAAA0A-vTAACWA-xlAAEIAACKA-2TA-1lAAEiAAG2AAFMAAACA-8pA-7fAACCAAB4AAGoA_njA_GfA_BHAAF-A_DpAAGIA_FDAAB-AAGoA_IDAAB-A_mHA_ZNA_SlA_NJAAG6A_PTAAEyA_RLAAAWAAAYA_ULAAAWA_YJA_XTAAAaAACGAACmA_lLA_gJA_dTAACWA_flAAGKAACGA_kTA_jlAAEyAAE4AAFMAAACAAB4AABSBBADBAxHBAQjA_tfAABeA__NA_2lA_xJAACeA_zTAAEgA_1LAAAWAAAYA_4hAAA0A_6LAAAWA_-JA_9TAAAaAACGAACmBAPLBAIJBADlAACwBAFhAAA0BAHTAACWAACGBAOTBALlAAEgBANhAAA0AAE4AAFMAAACBAwhBATfAABeBAjNBAclBAXJAAFuBAZTAAEcBAbLAAAWAAAYBAeLAAAWBAiJBAhTAAAaAACKAACQBArJBAqLBAnlAACMBApTAACWAACKAAACBAvTBAulAAEcAACEAAFMAABSBA5hBA0jAAA0BA4pBA3fAACCAADsAADMBA_fBA-jBA9pAAGIAAFsAABSAADsAAAKAABgAAA8BFxHBC-BBBvDBBIRAABIBBajBBLPAABGBBRfBBObAABeBBQZAAF-AAB8BBThAABUBBVpAADKBBZZBBYbAAB-AAFiAACCBBkbBBdPAABGBBfZAAB-BBjhBBipAAFsAAIAAABSBBmPAABGBBuhBBppAAFsBBtZBBsfAAF-AAGIAAB8AABSBCxjBB-RBBzPAABGBB9bBB2fAAB2BB4ZAAEqBB6hAABWBB8pAADOAACCAAAsBCAPAABGBCwZBCFhBCEbAAA0AAAsBCvbBCIfAAF-BCeNBCVlBCUpBCNJAAG2BCPTAAEwBCTLBCSVAACgAAASAAC2AAIMBCdVBCYLAACgBCcJBCbTAAAaAACGAADuAAASBCupBCnlBCiTAAEwBCmnBClVAACyAAASAAIWBCtJBCsnBCrVAACyAAASAAIWAAE2AAIMAAAsAAE0BCzPAABGBC3hBC2pAAFsAAIEBC9RBC8bBC7ZAAEqAAF4AAAsAABSBEqDBDVjBDCRAABIBDObBDNZBDGPAACUBDIfAABeBDKhAAA0BDMpAADKAAF6AAA6BDUPBDRhAABMBDTpAADKAAF6AAEkBEDbBDYRAABIBDcPBDbZAACUAAA6BEChBEBZBEApBDhfAABeBDzlBDkTAAEcBDsNBDnJAAFuBDrLBDqVAACgAAAcAAEWBDyJBDxnBDwLAAHAAAACAAH-AAEYBD5NBD4VBD3nAACyAAH-AAAcBD_JBD-nBD9VAACyAAAcAAH-AAEeAAICAAA6AABSBEFRAABIBEpPBEohBEnVBEKpAAFoBEaNBENLAACgBEVJBEQTAAAaBEUZBETfAABmAAGIAAA6BEZZBEYfAABmAAGIAAA6BEmLBEhlBEgfBEfZAABmAAA6AAGIBElJBEkTAAAYAACKAAGcAAGaAAA8AAC0AAEkBFCjBE3RBE2bBEvfAAB2BE1ZBEyhAAA0BE0pAADOAAF6AAA6AAAsBFBbBFAPBE_ZBE8pAAH2BE-hAAA0AAF6AAA6AAAKAAAsBFwhBFJPBFIbBFHpAAFoAAIEAAAsBFvVBFuRBFtbBFOfAAB2BFeNBFdpBFSLAACgBFYJBFVTAAAaBFXlAAG2AAHWBFcTBFblAAEwAACwAAEWAAIEBFsLBFrpBFmTBFjlAAEwBFlJAAAYAACuBFqJBFpnAACyAAH4AAEYAAIEAAACAAAsAAAKAAAcAABUBHDfBHCpBGXbBF2jAAGIBF4RAAB2BGKVBF7nAAAgBGDhBF-PAAFoBGCDBGBBAAF2AAH-AAH4BGJDBGIBBGHZAAB-AAG8AAFKAAH4BGWDBGRhBGOPAAFoBGQBAAF2AAAcBGVBBGUZAAB-AABwAAFEAAASBGvZBGijBGbRAADOBGhDBGeBAAHKBGgPAABmAAEkAAAsBGkhAACCBGoVBGnnAAAgAAGQBGuBBGtDBGsRAAGSAAA8AAAsAAC0BHBDBHABBG3jBG0RAADOBG2PAADQAAB8BG_hBG6PAAFoBG-VBG9nAAAgAAGQAABgAAA0AAA6AAAsAAGgAAAABRgfBO7pBJgHBIjbBHKDAABeBHsFBHTBBHOZAAF-BHQnAAAGBHShAAFsAAG8BHfVBHWRAAFgBHePBHZhAAFkBHbnAAAGBHdjAAGIAABUAAAKBHhjAAGIBHjnAAAGBHrPBHqhBHnRAAFiBHpZAACCAAFqAABUAAHGBH0BBHvhAAFsBHxjAAGIBHzZAAF-AAF4BH2jAAGIBIihBIbPBH6RAAFiBIaVBILJBICLBH_TAAAYBIBlAACmAACKBIKNBIHTBIGnAAAUAAH4BIJZAACCAAA6AAFOBIVLBIQNBIPnAAAEAAH4BIUTBITZAACCAAA6AAAaBIZlBIYTAACGAAC2AACwAAASBIhVBIgRBIfZAACCAAA6AAAKAAAcAABUBJNFBImnAAAGBJMjBI5VBIqRAAGyBIyhBItPAAFkBIvBAAFsBIxDAADKAAAKBI4ZBI1BAAF-BI3DAADKAAHMAAG8BJDZBI8BAAF-BI-DAADKBJCRBJBhAACCAAHMAAA8BJLRBJKPBJHBAADMBJJDAADKAAB-AABgAAA8AAGQBJXBBJWDBJRjAADKBJThAAFsBJVZAAF-AAA0AAAsBJfDBJajAADKBJeZBJdhAACCAAC0AAA6AAAsBK6bBJ1ZBJkjAAGIBJuRBJnPAAB8BJtBBJqDAAB-BJshAACCAABMAABGBJ0DBJxhAACCBJzBAAB-AABWAABIBKjVBKOPBJ9RBJ6hAAFiBJ8nAAHUAAG8BKNDBKGBBKBjAAGIBKDFAAAcBKFnAAHEAADeBKMFBKJjAAGIBKLhAAF0AABWAAA6AABIBKQjAAGIBKeDBKdBBKUhAAF2BKcnBKZNBKYRAAHUAABSBKbRAAHUAABSAAG8AABGBKiRBKhnAAHUAAHiAABIBK5BBKuDBKnhAAF2BKtPBKqjAAGIBKsRAAAKAABwAABgBKwjAAGIBK4FBK3hBK2PBK1RAAFiAABIAABgAABsAAAiAABuBN6DBNHRBMsBBLxjBLAPAAAKBLIFBLDhAABUBLFZAAHKBLHVAAASAABgBLKhAABUBLeNBLdnBLcVBLTJBLQTAAAUBLSlAAGuAACGBLVLAAAEBLbTBLYZAAHKBLalAACKAACYAACWAAAiAACaBLwVBLvLBLoJBLjTAAAYBLlZAAHKBLnlAACQAACGBLuTBLrZAAHKBLtlAACKAACOAAAaAAAWAAAiBL7FBL6nBL1PAAAKBL3VAAASBL5hAAFKAAFQAAGQBMrVBMqnBMVNBMALAAAEBMKJBMDTAAAUBMFZAAHSBMHPAAAKBMJlAAG2AADIBMMZAAHSBMOPAAAKBMUlBMTTBMShAAFSAAA0AACWAACoBMXZAAHSBMpLBMaPAAAKBMiJBMdTAAAYBMhhBMglAAHwAADIAAA0BMolBMnTBMmhAAFSAAA0AAAaAAH0AAAWAAGQAAAiBM-FBM9PBM2jBMxhAABSBMznAAH4BM1ZAAIGAAG8BM8nBM5ZAAIKBM7VAAASAABuAAGQAABGBNGPBNFZBNChAACCBNEjAAIGAAC0AAA6AABGBNvBBNUjBNTFBNSVBNNhAABUBNPPAAAcBNRZAAHKAAB8AAA8AAGiBNuFBNphBNaLBNZnAAFKAAGQBNoVBNjlBNeTAAESBNiJBNhNAAG2AABQAACqBNnJBNmnAAFKAAGQAACoAAA8BNtPBNsVAAAcAAA8AABSAAGiBN5FBN4ZBNzhAACCBN3jBN2nAAH4AAHuAABWAAEqAAGiBO6FBOvBBOuVBN_PAAAcBODhBOCZAACCAACUBOtZBOYNBOHLAAGGBOPJBOOnBOLTAAAUBONlAAG2AACGAAHqBOXjBOWRBOVTBOUlAACKAAHoAAHmAABIAABMBOkJBOjjBOiLBOhRBOeTAAAYBOglAACQAACGAABIAABKAABMBOslBOrRBOqTBOpjAACKAABMAAAaAABIAACOAACUAAB6BO5ZBOyhAACCBO4PBO3RBO2jAAIGAABUAABIAABGAAB-AAAsBQvHBQCFBQBVBPaPBPNRBPCBAAAcBPEDAAASBPGbAAFgBPInAAAeBPMhBPLjAABSAAGQAAHMBPPBAAAcBPXDBPWjBPTnAAAeBPVbAABeAABOAADOBPZZAABYAAGkBP0RBPdbAAFgBPfnAAAeBPzZBPmNBPjBAAF-BPlDAAASAAHOBPyLBPtlBPqBAAF-BPsDAAASAAHOBPxJBPwTAAAYAAEwAAG2AAAIAAHQBQAjBP7DBP4nAAAeBP6bAABeAABOBP_BBP-ZAAF-AAHQAAAKAADOAAAkBQaBBQNDBQGbAABeBQMRBQJPAAAKBQLZAAF-AAHQAABOBQZRBQYjBQRZAAF-BQXPBQWVBQVbAAByAAAsAAAkAAHQAAIEAAGqBQuPBQnDBQmhBQfbAABeBQlRBQinAAHeBQkjAABSAAGQAABOAAF6BQtRBQshBQrjAABSAAIEAAF6AAGqAAAoBRfFBRIDBQ9BBQ8VBQ1PAAAcBQ3RAAASBQ7jBQ6hAABUAAFoAADOAAAkBRHPBRGVBRBRAAASBRFjBREhAAD0AAFsAADOAAAkAABGBRWBBRVVBRUbBRTjBRSRBRPZAAEsBRRPAAAcAAHQAABIAADKAABEAAAkBReRBRdPBRcbBRbZAAB8AAA4AABEAABGAABIAAGgBWuRBWtVBTkFBRlDAAASBTRHBSSpBR7BBRqPAAAcBRshAAFsBR0NBRvjAAGyBRzbBRyZAAEsAABmAABCBR6ZBR3jAAGyBR5bAAEsAABCAABmBR9jAAGyBSNbBSGNBSFhBSCPAAFkBSEZAAFeAABmAABUBSMhBSJPAAFkBSLZAAFeAABmAABUBSRhBSQPAAFkAABAAABUBSyPBSVBAAAcBStbBSeLBSZZAAB8BSdhBScjAABSAAHKAACCBSsNBShZAAB8BSrhBSmTBSljAABSAAHKBSqJBSpjAABSAAHKAADUAACCAAACBSxjBSwhAABSAAF2AAGIBTQZBTJbBS2BAAEsBS8LBS7jBS6hAAA0AAFoAADQBTINBTDTBTChBTBjAAA0AADQAAFoBTHhBTGjAAA0AADQAAFoAAACBTPBBTOjBTNhAAFEAAFoAAGIAABAAABmBTjbBTYBBTVZAAEsBTXPAAAcAABmBTiZBTfhBTcjAAA0BTePAAB8AABGBThPAAB8AABGAAA2AAA-BWsHBVVPBUYjBUNBBTqDAAAKBTshAABSBT8LBTvNAADCBTxpAADMBT7ZBT2TBT1bAAB8AAAsBT6JBT5bAAB8AAAsAAAaAACCBUMNBT_pAADMBUFTBUEZBUDbAAB8AAAsAACCBULZBUKJBUJbAAB8AAAsAADUAACCAAACBUPhAABSBUXpBUSDAADKBUWbBUVZAAB8AAA6AAAsAAF6BUwbBUtBBUcDAAAKBUkNBUfZAAB8BUjhBUipAAFsAAIEAAF4BUsLBUrpBUohAAFsBUqZAAB8AAF4AAIEAAACBUvZAAB8AAA6BVUDBUzBAAAKBVThBVElBU9NBU4JAAE-BU8nBU7pAAGwAAGIAAGQBVDLBVAJAACmBVCTAACGAAAaAAACBVSTBVNNBVIJAACkBVMnBVLpAAGwAAGIAAGQBVRJBVQLAAAYAAACAACsAADmAAC0AAAsBWrBBWIpBVhDBVahAAFsBVcjAADKBVgbBVfZAAB-AABmAABCBVjhAAFsBWHjBV2LBVrJBVolAACQBVqTAAAYAACGBV1ZBVwNBVvbAAISAAAsBV0TBVzlAACKAACOAAAaAABmBWGNBWBJBV6lAAG2BWAZBV_TBV-bAAIUAAAsAACGAABmBWFTBWElAACKAAHkAADUAAACAAH8BWqZBWljBWSNBWRhBWObAAA0BWQDAABUAAAsAAFoBWkLBWjhBWclBWXDAABUBWZTAACKBWbJAACQAAAaBWeDAABUBWiJBWhTAAAYAAEwAAG2AAFoAAACBWpbBWoDAAB-AAIEAAGIAABmAAH6AAAAAABqBaWbBZBFBYYZBYXVBX4jBXNDBW2BAAB-BW4hAAA0BXKHBW7pAADKBW_LBW-PAAAmAAFoBXJNBXETBXDPAAAmAAFoBXIJBXHPAAAmAAFoAADUAAACBXMPAAAmAABGBXvBBXuHBXRhAAA0BXTPAAAcBXhNBXaJBXXlAAG6BXZTAADaAACGBXcLAAAWBXgTBXflAAFAAAHkAADUBXtLBXolBXlJAAGKBXnTAAFAAAAaBXsJBXrTAAAYAACGAACOAAACAABIBX3HBX0pBXzPAAIQAAAKBX2hAAA0AAIOAABIBYADBX7PAAAmBX_hBX-nAACIAAGWAABSBYWHBYVpBYMBBYFhAAFsBYJNBYIPAAAcAABSBYLPAAAcAABSBYQNBYPnAAAGAAGWBYUPBYThAAFkAABUAAAKAADOAABIAABqBYeBBYdPBYcVAAAcAABqAABmBZAHBYvpBYuDBYjjAADKBYthBYsVBYpNBYoPAAFkAABmBYrPAAFkAABmAABqAABcAAC4BY_DBY-jBY9VBY8PBY3LBY2hAAD0AACCBY7NBY6hAAD0AACCAAACAABmAAAkAADOAAC4AAA2BaVDBZeBBZdHBZWjBZHpAADKBZVVBZKZAAB-BZUPBZPLBZOhAABUAACCBZTNBZShAABUAACCAAACAABmAAAkBZYZAAB-BZcpBZbhAAFsAABcAADOAAAABaUHBaTPBaSVBZpjBZoZBZlhAAA0BZnpAADKAAF6AAA6BaRhBZ-LBZ1lBZuJAACmBZwTAACGBZ0NBZzZAADAAAA6AAAaBZ9TBZ4JAAAYBZ8NBZ7ZAADAAAA6AAC6AACKBaQNBaJTBaClAACGBaIJBaHnBaGpAAGUAADOAAGWAAC8BaPJBaOlBaNZAAFuAAA6AACKAADUAAACAADEAABqAAH6AAAAAAC-AABa"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0642


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0642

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0642


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0642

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0642


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0642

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0642
