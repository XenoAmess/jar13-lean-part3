module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel04019MaskWindow010

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1920, 1408, 1760, 1888, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 257, 258, 260, 272, 513, 514, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[129], [130], [40, 80, 528, 544, 1040, 1056], [257], [513], [258], [132], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨102, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨3276, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3225, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨816, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨3994, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3472, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨137616, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4618, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨49920, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨49200, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨82000, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1289, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨4361, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨53514, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨133385, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨182538, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨50442, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨581898, ⟨[(3,6), (4,6), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1593, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨533002, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨532684, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532745, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨137669, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163850, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨771, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨869, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨81925, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨219584, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148736, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨151808, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨84416, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨149760, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨90560, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3242, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8645, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98310, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨98400, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨409797, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295946, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨85, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨1573068, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147465, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2501, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540681, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨278725, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065157, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1981440, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12492, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1644, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨168240, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨168448, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨279561, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨426896, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426144, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166400, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166192, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨561411, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨263372, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1546, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨297219, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨297472, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨8611, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081504, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147548, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨540764, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨279644, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨49155, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2720, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165376, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨4716, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨8864, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165168, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨281189, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨263568, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1068288, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨541952, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨133740, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨279808, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨402028, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163948, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨557164, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨295072, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1084675, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨165123, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨6348, ⟨[(2,7), (3,7), (2,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49253, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨409744, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨149648, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393420, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82784, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨148332, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨541548, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨279456, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065888, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280832, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166035, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426131, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51616, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57760, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53612, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨3731, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263827, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148995, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297317, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨52880, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82694, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨148234, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨854, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨8902, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279494, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8592, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1052876, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278672, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2758, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065926, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541450, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨2448, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065104, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4444, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557066, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨57798, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295110, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51654, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081542, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1372, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨50540, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨166048, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263840, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393386, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49238, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨393369, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295993, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨163897, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨133689, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨9420, ⟨[(2,7), (3,7), (2,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50697, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨50780, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨51909, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58053, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53769, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨51856, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58000, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53852, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [132]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296240, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨149093, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨149701, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297264, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨263621, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263878, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99077, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨557833, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295877, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149040, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1338, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨99152, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨557916, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨295824, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543888, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296044, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543907, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297302, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨133468, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [132]⟩⟩,
  .edge ⟨3491, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164700, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨1082256, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280067, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨409763, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164617, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1082309, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280112, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨263587, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨150019, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨150064, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨147514, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨133434, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [130]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279610, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨8851, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114304, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589913, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨196697, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨327872, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196620, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨327829, ⟨[(0,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114261, ⟨[(0,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589836, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨1115030, ⟨[(1,7), (2,7), (0,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328598, ⟨[(1,7), (2,7), (0,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52393, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198150, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨197893, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨458918, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨85193, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199174, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨197968, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨198992, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨199264, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨198240, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨2707, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨281091, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198848, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198822, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589930, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1114278, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327846, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102924, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨99852, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨330246, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329989, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨328716, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨1115045, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328613, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52378, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196714, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨197466, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨197942, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101056, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107200, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85699, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83561, ⟨[(0,7), (3,7), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨86633, ⟨[(0,7), (3,7), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨82019, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨278691, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065123, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198805, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330336, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨81974, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨281136, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨540730, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨328793, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨329040, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨591184, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591109, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨330064, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨86284, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨101548, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99644, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨98357, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨558437, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨83212, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨149078, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨542294, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨280150, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨557113, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨558384, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨198227, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨85654, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84630, ⟨[(1,7), (2,7), (0,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨106917, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2467, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199011, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨85148, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83516, ⟨[(2,7), (3,7), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨98387, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨4410, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨102746, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [130]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295059, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081491, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590682, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨543386, ⟨[(1,7), (3,7), (0,8), (4,8), (1,9), (4,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90774, ⟨[(1,7), (2,7), (0,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨281174, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨166086, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328810, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,10), (4,10)], [130]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨83306, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨85414, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165206, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨4665, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨590697, ⟨[(0,7), (3,7), (1,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨197481, ⟨[(0,7), (3,7), (1,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨397984, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101578, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101827, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99674, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨198197, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨99929, ⟨[(0,7), (3,7), (0,8), (2,8), (1,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨591443, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨329299, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨201299, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨199251, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102037, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329059, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨100773, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BiIRAijdAU2PAEvJAAGXAADqACWTAAJfAAASAALLAAAIABNNAAuFAAjHAAQVAAD6AAShAAAWAAUBAABQAAWDAADYAAYZAADuAAajAACAAAcnAACCAAebAADeAAglAADiAAipAADsAABeAAlDAADYAAnlAADiAAphAAAWAAtVAAsjAAA6AAAwAABOAAwhAAAWABEHABDDAA0BAAAyAA2VAAB2AA4jAADWAA6bAADeAA8ZAAAQAA-lAADiABAnAADoABCpAADsAABeAABIABGlAADiABMDABLVABKjAAA6AAFsAAGiAABIABvDABkHABRBAAAyABTVAAB2ABjhABWFAADUABYjAADWABabAADeABcZAAAQABelAADiABgnAADoABipAADsAABeAABKABoFABnhAADUAABKABqlAADiABuVABtjAAA6AACgAAE-ACLHAB4BABzVAAAYAB3FAB2hAAA2AABKAAACAB6lAADiACKFACJhAB-VAAHeACAZAAHUACCbAADeACEjAAFsACGnAAFyACIpAADsAABeAABKAAACACVFACOlAADiACUhACTVACSjAAA6AAAwAABOAABKAAACAEsfACZLAAAUADjNADEFACxHACeBAABQACgVAAD6ACiDAAEEACkhAAAWACmZAADuACojAACAACqnAACCACsbAADeACulAADiACwpAADsAABeACzDAAEEAC1lAADiAC3hAAAWADDVAC6BAABQADCZAC9jAAA6AC_bAADeADBnAACYAAAoAAAQAAB2ADGhAAAWADgDADZHADKBAACGADMVAAAiADOjAAAwADQbAADeADSZAAAcADUlAADiADWnAADwADYpAADsAABeADblAADiADfVADejAAA6AAFsAAGiADilAADiAAGeAENHAD4DADnBAACGADpVAAAiADrjAAAwAD3hADunAADwADwZAAAcADybAADeAD0lAADiAD2pAADsAABeAAGIAD6lAADiAEMhAELFAD-BAAA2AEAVAAHeAECZAAHUAEEbAADeAEGjAAFsAEInAAFyAEKpAADsAABeAAACAAHCAEZDAEQlAADiAEUFAEThAABIAAHCAEYjAEXVAAA6AABiAACaAErFAEqVAEdlAACUAEphAEgBAAA2AEoZAEjjAAA6AElbAADeAEnnAACYAAAoAAAQAAHCAAB2AAACAEulAADiAAB6AK9BAHiHAE7DAE0fAACGAE2TAAAyAE4jAABUAE6VAAAYAACKAGRFAFmNAE_hAAA2AFBVAAAYAFDjAABUAFVTAFGLAAA0AFIfAAASAFKZAAAaAFMnAABYAFOXAABWAFQbAABGAFSlAABaAFUpAABcAABeAFlfAFYLAACsAFaZAAAaAFcnAABYAFeXAABWAFgbAABGAFilAABaAFkpAABcAABeAACKAFohAAA2AFqjAABUAF-TAFtfAAASAF9LAFwVAAAYAFyXAACIAF0bAACOAF2ZAAAaAF4lAAC6AF6nAABYAF8pAAC8AABeAABKAGAVAAAYAGQfAGPLAGEXAADEAGGbAADGAGIZAAAaAGKlAACkAGMnAABYAGOpAAB-AABeAAGKAACKAGTjAABUAG9TAGWfAAASAGqLAGZVAAAYAGphAGcNAAC0AGeXAACIAGgbAACOAGiZAAAaAGklAAC6AGmnAABYAGopAAC8AABeAABIAGsVAAAYAG8NAG7hAGwXAAA-AGybAABCAG0ZAAAaAG2lAAFqAG4nAABYAG6pAAFkAABeAABIAAACAG_VAAAYAHhfAHghAHRLAHENAABKAHGXAADEAHIbAADGAHKZAAAaAHMlAACkAHOnAABYAHQpAAB-AABeAHfNAHUXAAA-AHWbAABCAHYZAAAaAHalAAFqAHcnAABYAHepAAFkAABeAAACAAF6AACKAIaDAHtLAHmTAAAyAHofAACGAHqXAAHyAHslAAG8AAB6AIDFAH4NAHxTAAAyAHzXAABWAH1fAACGAH3lAABaAAB6AH6TAAAyAH8fAACGAIAjAH_hAAA2AABKAIChAAA2AABKAIFTAAAyAIHfAACGAITjAIKVAAA6AISNAIRhAIOXAAA-AIQlAAFqAAB6AAGcAABiAIZNAIYhAIXXAAA-AABuAAFsAACgAJqFAJBNAIoTAIffAAASAIhlAABaAInjAIkXAABAAImVAAA6AABOAAAwAIqXAABWAI8fAI7VAIulAABaAIwhAAA2AIyLAACsAI6ZAI1jAAA6AI3bAABGAI5nAACYAAAoAAAQAAB2AJAjAI_lAABMAAB6AAAwAJdfAJETAAASAJWLAJHXAADEAJVVAJKhAAA2AJMlAACcAJUZAJPjAAA6AJRbAADGAJTnAACYAAAoAAAQAAB2AJcVAJZhAAA2AJbjAAA6AAGqAAB2AJpjAJgVAAA6AJoTAJlLAJklAAC6AABOAJnhAAA2AABKAAB2AAAwAKcfAJtTAAASAKFLAJwXAADEAKAhAJ_VAJ0lAACcAJ2NAABKAJ-ZAJ5jAAA6AJ7bAADGAJ9nAACYAAAoAAAQAAB2AKEjAKDlAABsAAGeAAFsAKbNAKWhAKJXAAA-AKVVAKMlAACcAKUZAKPjAAA6AKRbAABCAKTnAACYAAAoAAAQAAB2AKaVAKZjAAA6AAFsAAB2AAACAK8hAKtNAKsjAKhXAAA-AKpTAKkLAAC0AKmVAAA6AKolAAFqAABOAKrVAAA6AAB2AAAwAK7LAK2TAKxlAAC6AK1jAK0VAAA6AABOAAAwAK6jAK5VAAA6AAB2AAAwAAACAABIARNLAM6TALBfAAASAL7NALEhAAC0ALiFALZHALIDAAACALKVAABiALMjAAC2ALOZAACMALQnAAC4ALSXAACIALUbAACOALWlAAC6ALYpAAC8AABeALbDAAACALdlAAC6ALhjALgVAAA6AABOAAAwALklAAC6AL2HAL1DALoVAAB2ALqjAADWALsbAACOALuXAACIALwZAAAQALynAADoAL0pAAC8AABeAABIAL6jAL5VAAA6AAGiAAFsAMdDAMSHAL_VAAB2AMBjAADWAMRFAMEhAADUAMGXAACIAMIbAACOAMKZAAAQAMMlAAC6AMOnAADoAMQpAAC8AABeAABQAMUlAAC6AMYhAMXFAADUAABQAMcjAMbVAAA6AAHKAAFoAMflAAC6AMzHAMyFAMxhAMkjAAFsAMmVAAHeAMoXAACIAMqZAAHUAMsbAACOAMunAAFyAMwpAAC8AABeAAH6AABQAM5hAM4jAM3VAAA6AABOAAAwAAH6APifAOLNANwHANTFANADAAACANChAABKANEVAAD8ANGjAACgANIZAADIANKnAACiANMXAADEANObAADGANQlAACkANSpAAB-AABeANVhAABKANdjANYXAABAANaDAAAwANclAABsAAGeANtDANgVAAAiANiXAADEANkbAADGANmZAAAcANolAACkANqnAADwANspAAB-AABeANvXAADEAAGCANyhAABKAN0XAADEAN-DAN3FAAACAN9jAN6lAABsAN8VAAA6AAGiAAFsAOKVAOBjAAA6AOJFAOElAACcAOGbAADGAOInAACYAAAoAAFsAAB2AOjjAOOXAABAAOQlAABsAOaHAOTDAAAwAOZFAOWhAAFsAOYVAAA6AAIqAABQAOcVAAA6AOihAOhDAOgFAABIAABQAAB2AAHKAO9DAO4HAOnVAAAiAO3FAOqhAABIAOsXAADEAOubAADGAOwZAAAcAOylAACkAO0nAADwAO2pAAB-AABeAABQAO8hAO7FAABIAABQAAFoAPdhAPMVAPBlAACcAPLFAPEHAAHeAPGXAADEAPIbAADGAPKnAACYAAAoAABQAPcHAPbFAPQXAADEAPSZAAHUAPUbAADGAPWlAACkAPYnAAFyAPapAAB-AABeAABQAAB2APhVAPgXAADEAAIuAAHqAQgjAQBhAP0NAPnXAAA-APtHAPqFAAFsAPslAAFqAAB6APxDAPwlAAFqAAB6APzVAAA6AAB2AQAFAP3HAAFsAP9DAP6XAABAAP8lAAF-AAB6AP_VAAA6AAB2AABQAQDVAAA6AQZHAQSNAQLFAQIXAABAAQKlAACyAAB6AQNXAABAAQRDAQQlAAECAAB6AABIAQYDAQVXAABAAQXlAAECAAB6AAH6AQfDAQeFAQdNAAACAAImAAGcAAB2AQ2hAQ1VAQsNAQpHAQmFAAHeAQoXAAA-AABuAQrXAAA-AABuAQ0FAQvHAAHeAQzDAQyXAAISAABuAAAwAABQAACKAREHARDVARCXAQ_NAQ8FAAAEAQ-DAABEAABIARBDAABEAAH6AABuAACKARMDARLVARKFARJNAAACAAFoAAFsAACKAAAwAT7NATCHASRFASQDARnfARUTAAASARWhAABIARYVAAAiARaXAAD2ARcZAAAcARenAADwARgjAAAwARibAADyARklAAD0ARmpAAD4AABeAR7TARqhAADUARsVAAB2ARuZAAAQARwnAADoARyXAADkAR0jAADWAR2bAADaAR4lAADcAR6pAADmAABeASBhAR-VAAHeASAjAAFsAACKASHVASEXAAAEASGjAAA6AABuASPjASKXAABAASMZAAA8ASOlAACyAAB6AACKAAAAATBDASofASVTAAASASXVAAAiASZjAAAwASnhAScXAAA-ASebAABCASgZAAAcASilAAFqASknAADwASmpAAFkAABeAAIkATAhASrXAAA-AS7TASuVAAB2ASwZAAAQASybAABCAS0jAADWAS2lAAFqAS4nAADoAS6pAAFkAABeAS_jAS-lAAFqAAB6AABuAAHaAAAAATefATFTAAASATdDATQhATJXAAA-ATPVATMFAABIATOjAAA6AAEMAAAmATYFATTXAAD2ATXVATWjAAA6AAEMAAAmATcVATbjAAA6AAFsAAAmAAAAAT6jATthATiXAAA-ATkVAAA6ATsDATrTAToFAADUATqlAAFqAAEIAAAmAAAAATvVAAA6AT5DAT4FAT3TAT0XAABAAT2lAADcAAEIAAAmAAHaAAAAAAEKAUdHAUcDAUJfAUATAAASAUCVAAAiAUEjAAAwAUIhAUHFAABIAABQAAGKAUPTAUOFAUNhAADUAABKAABQAUVjAUUhAUTFAAFsAABQAABKAUbhAUaVAUZFAAHeAABQAACKAABKAAAAAUrjAUgVAAA6AUqTAUjfAAASAUphAUoDAUnFAADUAABQAAAAAABKAAAmAU1hAU0fAUvTAAASAUzFAUyDAABIAAAAAABQAAEKAAFoAceHAX_fAU6TAAASAVwDAU9VAAAiAVbLAVAJAAAUAVCBAACGAVOFAVFNAAACAVHhAABIAVJjAAAwAVNXAVMlAAC-AAFqAAGQAVQjAAAwAVUhAVTNAABKAABQAVaNAVZXAVYlAAC-AAFuAAHAAABQAVdjAAAwAVnhAVgBAACGAViFAABIAVmlAVlXAAC-AACIAAEAAVvNAVqBAACGAVulAVtXAAC-AACIAAEAAAGKAWoBAVzVAAAYAWPLAWCFAV3NAACsAV5hAAA2AV7jAABUAV9nAABYAWBXAWAlAAC-AAFqAAGQAWEjAABUAWOhAWHNAABKAWJnAABYAWNXAWMlAAC-AAEqAADkAAF6AWdFAWShAAA2AWUjAABUAWcNAWXZAAAaAWblAWaXAAC-AACIAAEAAAGKAWfjAABUAWnhAWmNAWllAWkXAAC-AACIAAEAAAACAAF6AXOJAWrLAAAUAXFFAW2NAWvVAAD6AWxjAACAAW1lAW0XAAC-AACIAAEAAXAhAW5VAAHeAW7jAAFsAW_lAW-XAAC-AACIAAEAAXEXAXDlAAC-AAFqAACIAXNNAXIhAAAWAXMXAXLlAAC-AAGYAACIAAACAXyFAXdVAXShAAHeAXcLAXVNAAD8AXbXAXYjAAA6AXalAACcAAFqAAGMAAAAAXxXAXwLAXnNAXijAABAAXkhAABKAXmlAAC-AADMAXthAXqjAABAAXslAAC-AADMAXvlAAC-AADMAAAAAADKAX-XAX1lAAC-AX9hAX8VAX7LAX6NAABKAABQAAAAAADMAAFuAAGMAZVjAYCBAABUAYkDAYFTAADWAYZLAYIJAAFcAYQhAYLVAAA6AYNFAAFsAYPNAAGqAABQAYSXAABAAYYNAYVFAAACAYXVAAA6AAIwAAGwAYfhAYcVAAA6AYeXAABAAACIAYjNAYiXAABAAACIAABKAY8JAYrNAYoFAACAAYqhAAAWAABIAY1FAYuhAAFsAY0LAYxTAAAIAYzXAABAAAGwAABKAY7LAY4TAAAIAY6XAABAAADkAAACAZIFAY_hAAFsAZHNAZGLAZDTAAC2AZFXAABAAAGMAAAAAAH6AZUhAZTlAZMXAABAAZSTAZRLAZQNAAC0AABQAAAAAAGMAAIAAABIAblTAamLAZzDAZaJAAAIAZcBAAAyAZihAZfFAADUAZhNAAC0AABQAZsFAZlNAAACAZnVAAB2AZrXAZqlAAC-AAFqAAGQAZylAZvVAAB2AZxXAAC-AAHAAAFuAaLBAZ6NAZ3FAAA0AZ5hAAC0AABIAZ8VAAAYAaEFAZ_hAAA2AaDXAaClAAC-AAFqAAGQAaKhAaJXAaIlAAC-AAD0AAIMAABIAaNJAAAIAafFAaelAaXhAaSVAACcAaUNAAC0AaWXAAC-AADAAadNAaaVAABiAacXAAC-AADAAAH6AADCAallAakNAajhAAC0AABIAABQAADCAa4DAa3lAaqVAAB2AasBAAAyAayhAavFAADUAaxXAAC-AAD-Aa2NAa1XAAC-AAD-AABKAABsAbklAbNhAa8VAACcAbEBAa_FAAA2AbDNAbCXAAC-AAD-AAACAbMJAbHNAAAWAbLFAbKXAAC-AAD-AAACAAAAAbZBAbQVAAAYAbYFAbXNAbUJAABQAbWXAAC-AAD-AABKAABIAbjFAbiJAbhNAbeVAACEAbgXAAC-AAD-AABKAAAAAABIAABsAcZLAcYVAcBhAbqBAAAYAb2JAbtNAAAWAbvDAAE0AbxFAAHeAb1XAb0lAACcAAD0AABuAb8DAb5FAAHeAb7NAAIQAABQAcAXAb_lAACcAADCAABuAcXXAcEBAAAYAcOJAcHDAAE0AcLNAcKFAAD6AABIAcNlAACcAAFqAcQlAACcAcWDAcVNAcUFAAACAAFuAAFqAADCAABuAACKAcdlAccXAAC-AABuAABsAe8TAchfAAASAd1LAdANAclhAAC0AczDAcoFAAACAcyjAcrVAAA6ActXAABAAcvBAAAyAcxJAAAIAAAGAAFsAc_jAc2VAAA6Ac-FAc5JAAAIAc7BAAA0Ac9XAABAAAAGAABIAAAwAdiFAdVDAdEhAADUAdOjAdHVAAA6AdJXAABAAdLBAAAyAdNJAAAIAAAGAdUlAdRBAAAyAdTJAAAIAAFoAAFqAdhjAdYVAAA6AdaXAABAAdghAddBAAA2AdfJAAAIAAAGAAIeAAAwAduDAdpVAdmjAAA6AdolAACcAACyAdtXAdslAAC-AAB0AAAEAd0lAdxXAAC-AdzVAACcAAAEAAD0AepDAeUjAd5VAAA6AeFFAd8hAADUAeENAd_BAAAyAeBJAADYAeDXAABAAAAGAABKAePNAeIXAABAAeOhAeLBAAAyAeNJAAAWAAAGAAHWAeTlAeSXAABAAAAEAAB0AeolAefFAeYBAAAyAeeJAebNAADYAedhAADUAABKAAEKAenNAeiBAAAyAemJAelhAAAWAAFsAAEKAACgAABsAe7jAesVAAA6AeyNAexlAewXAABAAABEAABOAe6FAe5hAe4lAe3XAABAAABEAABOAABKAAACAAAwAg6VAe_jAAA6AgRfAfuLAfDJAAAUAfbBAfOFAfHDAACGAfJNAACsAfLhAAA2AfNlAACcAAFqAfUNAfRDAACGAfThAABKAAFsAfWDAACGAfaXAfZlAACcAACyAADkAflhAfeNAABKAfkFAfhDAABIAfjlAACcAAEGAABQAftNAfsFAfpDAAACAfrlAACcAAEGAAFsAAFoAgGDAgFXAfylAACcAf8FAf1BAACGAf7JAf4NAAEEAf6hAABIAAFqAAEGAgENAf_BAACGAgDJAgChAAAWAAFsAAEGAACyAACIAgKhAgJlAACcAAECAgQFAgPNAgOlAACcAAECAAGqAAFsAg1LAg0DAgphAgcNAgXJAAAWAgZlAACcAgbBAAG6AAEGAgmFAglXAggBAAA2AgilAACcAgkJAAHEAAEGAABuAgolAACcAACyAgtNAgsFAAACAAFsAgzXAgyFAgxlAACcAAFqAAFsAABuAAAwAg5XAg4lAACcAABsAABuAiiDAiBLAhaFAhLfAhAJAAAUAhCBAACGAhENAAACAhGhAABIAhKjAhJXAABAAAAGAAFoAhZjAhONAAACAhWhAhRXAABAAhTBAAA2AhVJAAHEAAAGAhYXAABAAAGwAACKAhyNAhnhAhefAABKAhmjAhhXAABAAhjBAAG6AhlJAAAWAAAGAACKAhxfAhqJAAAUAhsBAACGAhwjAhvXAABAAAAGAAFsAAGcAh6hAh5XAh2jAABAAh4lAAC-AAB0AAAEAiAfAh_lAh-XAAC-AAAEAAB0AAGcAiVfAiMNAiFBAACGAiLJAiKXAiJlAAC-AAEAAACIAAAmAiUFAiPhAABIAiTXAiSlAAC-AAEAAACIAABiAihjAiaNAiZXAABAAACIAigFAifhAieXAABAAACIAABKAABiAACKAAB2BEfJAzmBAqfPAkqDAipTAAAyAjvfAisLAAAAAjMNAivFAABQAixhAAH6AjDHAi0XAADqAi2lAAIAAi4nAADwAi6VAAAYAi8ZAAAaAi-bAADeAjAjAAAwAjCpAAICAABeAjFXAADqAjHlAAIAAjLVAjKjAACoAAFsAAGiAjOXAADqAjiHAjRlAAIAAjhhAjUFAABIAjWnAADwAjYVAAAYAjaZAAAaAjcbAADeAjejAAAwAjgpAAICAABeAAHCAjoFAjlhAABIAjnlAAIAAAHCAjujAjrlAADCAjtVAACoAABiAACaAjxXAADqAkHHAkANAj1FAABQAj3VAAAYAj_jAj6LAAAAAj8hAAFoAj-lAAEGAAB6AABuAkCLAAAAAkGjAkFlAAEGAAB6AABuAkTFAkKNAABQAkMLAAAAAkShAkRjAkQlAAFuAAB6AABuAABKAkVLAAAAAkhNAkahAkZlAAFqAAB6AkgjAkfVAkelAACUAAB6AAGcAABuAkpjAkohAknVAkmlAACUAAB6AABiAABKAABuAnwHAmNFAkuNAABQAlQLAlFfAkyTAAAIAk0VAAAYAk2jAAEKAk4hAAHaAk6XAADqAk8bAADeAk-ZAAAaAlAlAACkAlCnAAHmAlEpAAB-AABeAlHTAAAIAlJXAADqAlPjAlMhAAFsAlOlAAEGAAB6AABuAl0hAlTVAAAYAlVjAAFsAllTAlYfAAEsAlaXAADqAlcbAADeAleZAAAaAlglAAFuAlinAAFyAlkpAAFwAABeAlnXAADqAlzfAlqbAADeAlsZAAAaAlulAAFuAlwnAAFyAlypAAFwAABeAABuAl2XAADqAmITAmHfAl6jAAFQAl8VAAAYAl-bAADeAmAZAAAaAmClAAE6AmEnAAEuAmGpAAFKAABeAABKAmMjAmLlAAEGAAHCAAGIAmzLAmmfAmRTAAAIAmTjAAEKAmVVAAAYAmlhAmYNAABKAmaXAADqAmcbAADeAmeZAAAaAmglAACkAminAAHmAmkpAAB-AABeAAF6AmoTAAAIAmqXAADqAmyhAmxjAmuNAAFoAmwlAAEGAAB6AABuAABIAm1XAADqAnZhAnYNAm5VAAAYAnJTAm8fAAE2Am-bAADeAnAjAAFoAnCZAAAaAnElAAFqAnGnAAFmAnIpAAFkAABeAnLjAAFoAnXfAnObAADeAnQZAAAaAnSlAAFqAnUnAAFmAnWpAAFkAABeAABuAAACAnrTAnqfAndjAAFQAnfVAAAYAnhbAADeAnjZAAAaAnllAAE6AnnnAAEuAnppAAFKAABeAABIAnvjAnulAAEGAAGeAAGCApgfAoNTAn0LAAAIAn6hAn3NAAE2An5FAAEsAAACAoGFAn9NAABQAoFjAoAXAABuAoClAABqAoEVAACKAAIOAAGqAoMjAoJlAABqAoLVAACKAAGiAAFsAovLAoQXAADqAouVAoTlAACUAohhAoWFAAHaAoYNAABKAogZAobjAABkAodbAADeAofnAAHoAAAoAAAQAotFAokNAABQAosZAonjAABkAopbAADeAornAAHoAAAoAAAQAAGeAAB2ApJNAo-hAozXAADqAo9VAo2FAABQAo4lAACUAo6bAADeAo8nAAHOAAAoAAB2ApAFAABQApIVApDXAAAMApHjApGlAACUAAGeAAFsAAB2ApfFApWhApVVApOXAAAMApQlAACUApSbAADeApUnAAHQAAAoAAB2ApeVApZXAAAMApdjApclAACUAAHCAAGIAAB2AAACAp-FApjNAABQApxTApmLAAAIApwhAppXAADqAptVApsjAAF8AAAwApvlAAFuAABOAABKAp9VAp0XAAAMAp4hAp3jAAF8AAAwAp8jAp7lAACUAAB6AAAwAAB2AqehAqRNAqCXAADqAqMTAqJVAqGlAACUAqIjAAGEAAAwAqLlAAFqAABOAqQVAqPlAACUAAB6AAB2AqdLAqUTAAAIAqcVAqXXAAAMAqbjAqalAACUAAB6AAAwAAB2AAACAABIAudHArqLArDfAqkTAAAIAqmDAAAAAqwNAqpFAABQAqrjAAEKAqtVAAAYAqvhAABKAAF6AqyVAAAYAq0jAAEKAq8FAq3hAAHaAq7XAq6lAAEmAAFqAAGQArChArBXArAlAAEmAAEqAADkAAF6ArFTAAAIArRNArMhArJjAAFoArLVAAAYAACKArODAAAAArQFAABQAABIArTDAAAAArhFArahArXjAAFsArZVAAAYAACKArgXArdjAAAeArfVAAAYAACKAAGwArpXArohArlVAAAYArnjAAAeAACKAABIAADkAtCNAsLhAr8TArvfAAE2ArxjAAFoArzVAAAYAr7lAr2FAABQAr4DAAAyAr6XAAHSAAD-AABsAr-VAAAYAsAjAAFoAsKfAsDDAAH6AsJlAsGFAABQAsIXAAHSAACIAAEAAACKAsdTAsYfAsPDAAAyAsRFAABQAsTjAAFQAsXlAsWXAAB6AAGSAAF-AsaDAAAyAscFAABQAABIAszfAsgFAABQAsqDAsjVAAAYAspXAsmjAAAeAsolAAB4AAEAAACIAsyXAstjAAAeAsxlAswVAAAYAAF6AAF-AACIAs5jAs2FAABQAs4XAAAeAACIAtBXAs8FAABQAtAlAs_VAAAYAACKAABsAABuAt6fAtTTAtGDAAAyAtKhAtJFAAEsAAACAtMjAAFQAtSFAtRXAtQlAAB6AAFqAAGQAAACAtnDAtghAtXVAAAYAtZnAADwAtfXAtcjAAAeAtelAAB4AAEAAACIAtmXAtjVAAAYAtljAAAeAAGKAACIAt5FAtyhAtrVAAAYAtxXAtujAAAeAtwlAAGgAAEAAACIAt4XAt1VAAAYAt3jAAAeAAGKAACIAAACAuchAuJTAt-DAAAyAuIFAuBjAAFsAuHlAuEVAAAYAuGXAAGgAAD-AABsAAACAuRjAuMFAAFsAuQDAuPXAAAeAACIAAACAublAuaXAuVFAAGgAuZDAuYVAAAYAACKAAACAABuAABsAABKAwfNAu4LAuhDAAAAAutfAukTAAAIAumhAABKAuoFAABQAusVAurjAACQAAFsAAB2AuvTAAAIAu3jAu0hAuzVAAGEAAB2Au2FAABQAABIAAAwAvqDAu7TAAAyAvJfAu-hAAH6AvAFAABQAvEVAvDjAACoAAFsAvIlAvHXAAB4AACIAAEAAvhjAvQhAvNVAAGEAvPXAAGGAACIAvSFAABQAvgVAvfXAveZAvdbAvclAvbnAvapAABeAAB-AAFyAACkAACOAAGaAACIAAGcAvplAvoXAvlhAAHSAvnFAABQAAFsAABuAABsAwSfAv3TAvuhAAE2AvwFAABQAv2jAvzVAACKAv1XAABuAABEAAFsAv_hAv-VAv7jAAGEAv9lAAHMAAECAAB2AwBFAABQAwRjAwQVAwPXAwObAwNZAwMlAwLnAwKpAABeAAGWAAFyAAGYAAAQAACOAACIAAB2AAFsAwejAwbhAwWVAAGEAwaTAwZXAAGGAABEAAB2AwdFAABQAABIAAAwAyXFAxKLAwvfAwkhAAHaAwmTAAAIAwoDAAAAAwuVAwrjAACQAwtlAAEgAAFqAAB2AwxTAAAIAwzDAAAAAw5hAw4VAw3jAAF8AAAwAAB2AxJXAxIVAxHZAxGbAxFjAxElAxDnAxCpAABeAAFkAADwAAFqAAAwAAGyAAAQAAB2AAGwAx0hAxZfAxOTAAEsAxQDAABIAxYVAxTjAAF8AxXlAxWXAAGgAACIAAECAAB2AxlTAxcDAAAyAxkjAxfVAAF8AxjlAxiXAAGgAABEAABOAAAwAxvjAxoVAAF8AxulAxtDAxsXAAGgAACIAAB2AACkAxzlAxyXAAGgAABuAABsAyWfAx_TAx4DAAAyAx-jAx7VAACKAx9XAABuAABEAAGqAyFDAyEXAyDlAAB4AAFqAACIAyVjAyUVAyTXAySbAyRZAyQlAyPnAyOpAABeAAFkAAGUAAFqAAAQAACOAACIAAB2AAGqAABKAy9LAyaDAAAAAyofAydTAAAIAynVAygjAACQAymhAylZAyklAAEgAACyAAAQAAFsAAB2AyqTAAAIAy8hAy7VAy6XAy5ZAy4nAy3jAy2bAy1lAy0pAABeAAD4AAD0AADaAAAwAADwAAAQAADkAAB2AABIAzlDAzQfAzBTAAAyAzPVAzOXAzNZAzGnAAByAzMhAzLbAzKpAACmAABSAAAqAAFyAACMAACIAABiAzSTAAAyAzkhAzjjAziVAzhZAzgnAzfXAzebAzdlAzcpAABeAAB-AACkAACOAACIAACiAACMAABiAACgAABKAAACA66PA4tfA0mLAzrTAAAIAz3jAzuXAABwAzwlAABsAz2DAzzHAAAwAz1VAACQAABoAAGOA0lHA0AVAz7lAACUAz9DAAE0Az_XAAAMAAFYA0kDA0TFA0ENAAACA0GhAABIA0IXAADqA0KZAAH8A0MbAADeA0OlAACkA0QnAADwA0SpAAB-AABeA0jhA0WNAABKA0YXAADqA0aZAAH8A0cbAADeA0elAACkA0gnAADwA0ipAAB-AABeAAA2AADOAABUA2KTA1LNA0qhAAE2A1KFA0_HA0uDAADYA0wXAADqA0yVAAD6A00ZAADuA02jAAFIA04nAAE4A06bAADeA08lAAE6A0-pAAFKAABeA1BlAAE6A1JjA1EXAABuA1GDAADYA1IVAACKAABoAABUAAA2A2DHA1uDA1PVAAB2A1RjAAAwA1hFA1UhAABIA1WXAADqA1YbAADeA1aZAAAQA1clAAE6A1enAADwA1gpAAFKAABeA1jXAADqA1lbAADeA1nZAAAQA1plAAE6A1rnAADwA1tpAAFKAABeA1wXAADqA2CFA2BhA10VAAGcA12jAAFsA14ZAAGaA16bAADeA18lAAE6A1-nAAFyA2ApAAFKAABeAAG6AAACA2JjA2GlAABqA2IVAACKAABoAABUA3eHA3FNA2oFA2PVAAD6A2hDA2ShAABIA2UXAADqA2WZAADuA2YnAADwA2ajAAAwA2cbAADeA2elAAD0A2gpAAD4AABeA2jXAADqA2njA2mlAACyAAFMAADOA3EhA2xVA2sXAAAMA2uDAAIiA2wlAACUAAGOA2zXAADqA3BDA22ZAAH-A24bAADeA26jAAAwA28lAAFqA2-nAADwA3ApAAFkAABeA3DlAAFqAAFMAAA2A3VDA3IXAADqA3ShA3LFAABIA3RlA3OVAABOA3QjAAAwAAEiAACSA3UjAAAwAAGIA3XXAADqA3dhA3cFA3bjAAFsAAFYAAACAAG6A4INA3xhA3qVA3jXAAAMA3llAACUA3pDA3ojAAGEAABUAAGOA3wDA3tXAADqA3vlAAFqAABoAAB2A39DA38FA31XAADqA33lAAD0A37VA36jAAIUAABUAABoAAA2A4HVA4AXAAAMA4GFA4FjA4ElAACUAAGOAABUAAA2AAB2A4ghA4bVA4MXAAAMA4UDA4PFAABIA4TjA4SlAACUAACSAABUA4aFA4ZjA4YlAACUAAGOAABUAAACA4fDA4eFAABIAABiAAB2A4sVA4jXAAAMA4rDA4qFA4pjA4olAACUAAHCAABUAAA2AAG6AAG2A6DHA5YNA49FA4yVAAD6A42TA41DAADYAACGA48jA45XAADqA47lAACyAAB6AACKA5XhA5AXAADqA5UTA5TDA5ELAAAIA5GVAAB2A5IbAADeA5KZAAAQA5MjAAGsA5OlAAFqA5QnAAIEA5SpAAFkAABeAACGA5WlAAFqAAB6AAA2A6CDA5jLA5cTAAAIA5eXAADqA5ijA5hlAAECAAB6AABuA55TA54FA53hA5oVAAB2A5qXAADqA5sbAADeA5uZAAAQA5wjAAFsA5ylAAF2A50nAAFyA52pAAF0AABeAABKAACsA57XAADqA6BhA6AFA5_jAAFsAABuAACsAABKAACGA6nTA6mDA6VFA6INAADYA6KLAAAIA6UhA6NXAADqA6PlAAF2A6TVA6SjAAF6AABUAABoAABKA6XLAAAIA6lNA6khA6bXAADqA6hVA6elAACUA6gjAAGEAABUA6jlAAFqAABoAAA2AACsAACGA65VA6qXAAAMA64DA63jA6yhA6vNAAGEA6xlAACUAAB6A62FA61lAACUAAB6AAA2AABUAACGAAEQA-ULA7zNA7YHA7LDA7IhA7BfAABKA7DTAAAIA7FjAAGqA7HVAAE0AACKA7KFAAACAAA2A7XfA7UFA7PTAAAIA7RVAAD6A7TjAACgAADOA7WhAABKAAA2AACGA7mfA7ljA7chAABKA7eTAAAIA7gVAACQA7kDA7jFAAACAAA2AAB2AABUA7oTAAAIA7yDA7xjA7uhA7tVAAGEAAEQA7wFAAACAAA2AABUAACGA9TFA8mfA8LjA74VAACQA8CHA77DAAAwA79TAAAIA7_hAAFsA8BXAABwAAG0A8ETAAAIA8KDA8HhAABIA8JXAABwAAGAAAB2A8lHA8UhA8PVAAHYA8RDAABIA8TTAAAIAADOA8eDA8XVAAE0A8ZTAAAIA8dXA8clAAEmAAFqAAGQA8gTAAAIA8kXA8jlAAEmAAFqAAFYAABUA86HA8pTAAAIA8xhA8sjAAFsA8wDA8vVAAE0AACKAACGA85XA84DA81jAAFeA83VAAE0AACKAACGAAGwA88TAAAIA9SDA9RjA9ChA9BVAAGuAAEQA9QVA9PXA9OZA9NbA9MlA9LnA9KpAABeAAFkAABYAAFqAAGyAAEYAAGwAAEQAABUAACGA9zHA9qDA9ffA9YjAAAwA9elA9bVAABOA9dXAAEmAAEkAABMA9hTAAAIA9pXA9kjAAFeA9ohA9nVAAE0AACKAAA2AAEUA9yfA9tTAAAIA9xlA9wXAAEmAADkAABaAACGA99fA98jA93VAACQA97lA96XAABwAAAEAABaAABUA9_TAAAIA-TDA-ShA-RjA-QVA-PZA-OnA-NXA-MbA-LlA-KpAABeAABcAABaAAEWAAEUAABYAAEYAAEQAABUAAA2AACGBBWNBAVDA_YHA-rTA-efA-bhAAE2A-dFAADYAAA2A-gFAADYA-qhA-jjAAGsA-plA-mVAAB2A-oXAAHSAAD-AABsAAA2A_DfA-4hA-vVAAIiA-xFAABIA-3XA-0jAAAwA-2lAAHSAAEAAACIA_CFA-7VAAD6A_BXA--jAAAwA_AlAAFCAAEAAACIAAA2A_NjA_IhA_HXAAGGAACIA_MFA_LXAAFEAACIAAA2A_XlA_WXA_RhAAHSA_VFA_UVAAD6AACKAAA2AABuAABsA_0fA_fTA_chAAE2A_eFAADYAAA2A_phA_kVA_jjAAGEAABUA_olA_nXAAHSAACIAABoA_zFA_yjA_tVAAIUA_xlA_wXAAFCAACIAABoAABUAAA2BAATA__jA_8hA_5VAAGEA_7XAAGGAAF4A_-FAADYAAA2AABUBAUjBATVBAEhAAGEBASFBARXBAQZBAPbBAOlBANnBAMpAABeAAB-AABYAACkAACOAAEYAACIAAA2AAEQAABUBBVlBA2HBAhhBAaVAAHMBAcXAAHSBAgTBAffAAE2AACGAACIBA1FBA0fBAtTBAmjAAFIBAoVAAD6BAqXAAB6BAsnAAE4AAFABAzXBAwVAAD6BAyjAAFEAADOAACIAACGAAA2BBUfBBBTBA6hAAE2BBAjBA9XAABuBA_VAACKAABEAABUBBTVBBEhAAHMBBSFBBRXBBQbBBPZBBOjBBNnBBMpAABeAAG-AABYAABUAAAQAACOAACIAAA2AAB2AACGAAG8BDqFBC3hBCKDBBvHBBcfAABIBBmTBBfjAAFsBBllBBiVAAB2BBkXAAGeAAD-AABsBBojAAFsBBulBBtXBBsVAAGiAACKAABuAABsBBxfAABIBB5TBB4jBB1VAAF6BB3XAAGCAAF4AABUBCJjBCIVBCHXBCGZBCFbBCElBCDnBCCpAABeAAB-AABYAACkAACOAAEYAACIAAEQAABUBCcHBCblBCafBCVTBCQVAAGcBCSXAAB6BCUnAAFyAAFABCXjAAFsBCZVAAGiAADOAACGAAG8BC2fBClTBCkjBChVAACKBCjXAABuAABEAABUBC1lBC0VBCzXBCybBCxZBCwjBCvnBCupAABeAAG-AABYAABUAAAQAACOAACIAAB2AAG8AACGBDpDBDMTBDLfBDEHBC9jAAAwBDDlBDAVAABOBDCXAAB6AAGQAAFqBDKjBDHVAACKBDJXAABuAAGAAABUAABKBDofBDXHBDQjAAAwBDWXBDVlBDUVAABOAAGKAAFqAACIBDnVBDmXBDlZBDkbBDjjBDilBDhnBDgpAABeAAFkAABYAAFqAABUAACOAAG4AACIAAG2AABKAAG6BEeDBD_HBD-fBD1TBDwjAAAwBD0lBDzXAAB6AAEkAABMBD9lBD4jAAAwBD8XBD7VAABOAAEiAACIAABaAACsBEdfBEKTBEJjBEEVAACKBEIlBEHXAABuAAAEAABaAABUBEclBEbhBEaXBEZbBEYpBEXVBEWZBEVjBEUnAABeAABYAABUAACMAABiAABcAACOAACIAAA2AABaAACsAAACBWJBBOmPBLRLBIENBFhFBEmTAAA0BFGHBE9fBEqDAAACBEshAABKBEuVAAAYBEwXAABWBEybAABGBE0jAACgBE2pAAB-BE4ZAAAaBE6lAACkBE8nAACiAABeBE_XAABWBFFlBFCVAAAYBFEjAACyAABuAAB6BFIDAAACBFWfBFLhAABKBFNlAACkBFPXAABWBFVVBFSbAABGBFUnAAHcAAAoAAB2BFgjBFfVBFahAAF8BFcXAABWBFelAAEoAAB6AAB2AAAwBGfhBGCTBFlfAABKBFnDAAAyBF5HBFqjAAIaBFslAAFqBFubAACOBFwVAAAYBFyXAACIBF0ZAAAaBF2nAAIYBF4pAAFkAABeBGBjBF8XAACIBF-lAAFqBGAVAAGKAABOAAAwBGKDBGFfAABKBGHXAAHyBGJlAAFqAAB6BGMfAABKBGWHBGTjBGQXAAAeBGSlAAFqAAB6BGVVAAAYAACKBGejBGZlAAFqBGdVBGcXAAGQAAB6AABOAAAwBHRDBG8HBGjTAAAyBG1fBGmVAAAYBGojAAAwBGqnAADwBGsXAAHyBGuZAAAaBGwbAAB8BGylAACkBG0pAAB-AABeBG3XAAHyBG7jBG6lAAECAAB6AABuBG-TAAAyBHIfBHBlAACkBHHVBHEXAAFGBHGjAACoAAFsAAGiBHQVBHLXAAFGBHPjBHOlAAFWAAB6AABuAAGcBHvHBHufBHlTBHWjAAFQBHYlAACkBHabAACOBHcVAAAYBHeXAACIBHgZAAAaBHinAAEuBHkpAAB-AABeBHrjBHoXAAAeBHqlAABsAAGeBHtVAAAYAAF6AABIBIDfBH6TBH5jBH0lAABsBH2XAABuBH4VAACKAAGiAAFsBICjBH9lAABsBIBVBIAXAAD-AAGeAAB2AAFsAABIBJMDBInHBIefBIJTAAAyBILXAAHyBINlAACkBIdhBIQFAABIBISnAADwBIUVAAAYBIWZAAAaBIYbAAB8BIajAAAwBIcpAAB-AABeAAAWBIgTAAAyBIiXAAHyBImjBIllAAECAAB6AABuBI1FBI0hBIrfAABIBItTAAAyBIvXAAHyBIzjBIylAAF-AAB6AABuAAAWBI3TAAAyBJBfBI6lAACkBJAVBI9XAAFGBI_jAACoAACAAACEBJLVBJEXAAFGBJKjBJJhBJIlAAFWAAB6AAAWAABuAAESBKifBJxTBJcjBJRXAABuBJTHAAFQBJVlAABsBJZFBJYhAAEsAAAWBJbVAACKAACEBJwhBJfFAAEsBJvHBJilAACkBJkbAACOBJmVAAAYBJoXAACIBJqZAAAaBJsnAAEuBJupAAB-AABeAACAAAAWBKNHBKGFBKFhBJ2VAAAYBJ4XAAI0BJ6bAAHwBJ8jAAFsBJ-ZAAAaBKAlAACkBKCnAAFyBKEpAAB-AABeAAAWBKIVAAAYBKMjBKLlAABsAAHkAAHgBKZFBKYhBKXVBKSXAAI0BKUbAAHwBKWnAAHQAAAoAAB2AAAWBKhVBKgjBKdlAABsBKfXAAD-AAIKAACAAAB2BK-HBK9FBK8hBK3TBKoVAAAYBKqXAACIBKsbAACOBKuZAAAaBKwjAAFsBKylAAGmBK0nAAFyBK2pAAGkAABeBK5jAAFsBK7VAAAYAACKAAAWAAEEBLQFBLJTBLIhBLDlAAGmBLHVBLGjAAF8AAAwAABOAAAWBLPjBLOVBLNhAAF8AAAWAAB2AAAwAAEEBM1HBMcNBLzFBLWVAAAYBLsTBLrfBLaDAAAyBLchAAEsBLeXAABWBLgZAAAaBLinAAEuBLkjAAFQBLmbAABGBLolAAEwBLqpAAFSAABeAAAUBLyjBLvXAAAeBLxlAACyAAFUAAEyBMbfBMKTBL3DAAAyBL5jAAFQBMJhBL8XAAGwBL-bAAGyBMAVAAAYBMCZAAAaBMElAAFqBMGnAAEuBMIpAAFkAABeAAHEBMQDBMNVAAAYBMPjAAAwAAEyBMahBMTVAAAYBMZjBMWXAAAeBMYlAAFqAAFUAAEyAAHEAAAUBM0fBMlTBMgDAAAyBMkFBMjhAAEsAAAWAAACBMrDBMoVAAAYBMqjAAAwAAEyBMzFBMyhBMvVAAAYBMxjAAFsAAEyAAAWAAACAAAUBNnDBNGFBNBNBNAfBM7TAAAyBM9XAABWBM_lAAD0AAHGAAAUBNFhBNEfAABIAAAUAAAWBNeNBNVhBNUfBNLTAAAyBNRXBNOVAAIgBNQlAAB4AAFUBNTlAAFqAAHGAAAUBNXTAAAyBNdfBNcVBNbjAACoAAFsAAH4AAAUBNgTAAAyBNmfBNlVBNkjAACoAACAAABiAAAUBONFBOCNBN3TBN2fBNthAAEsBN1jBNwXAABWBNyVAACKBN0lAAEwAAFgAAFcAAAUBOBVBOAjBN7hAAF8BN9XAABWBN_lAAEoAAHGAAFcAAB2BOMhBOHTBOGfAAEsAAAUBOLVBOKjAAF8AAFcAAB2AAAWBOlNBOkhBObTBOafBOZjBOUXAABuBOWVAACKBOYlAAFqAAFgAAFcAAAUBOjjBOelAAFqBOiVBOhXAAGQAAHGAAB2AAFcAAHEAAACBQ2TBPhHBPCfBOrjAAFQBOtDAAAyBO1hBOwFAAEsBO0lBOzXAAB6AACwAACuBPBlBPANBO9FBO6LAAA0BO8XAAB6AACwBO_XAAB6AACwAAAWAACuBPgLBPRNBPGFAAA0BPIDAAAyBPQhBPLjAAIaBPPlBPOXAAHCAACwAACuAABIBPTDAAAyBPfFBPehBPXjAAFsBPdlBPaVAAAYBPcXAAGgAACwAACuAAAWAAEEAAAUBQFFBP0fBPlhAAEsBPzNBPoDAAAyBPwjBPrLAAA0BPtVAACKBPvXAABuAABEBPyLAAA0AAFcAAAWBQELBP3DAAAyBQDjBP6NAAA0BQChBP9VAAF8BQBlBQAXAAGgAAGoAABOAAAWAAAwAAAUBQpNBQIDAAAyBQeLBQVfBQSjBQNhAABKBQPVAACKBQRXAABuAAH2BQUhAABKAAFsBQdhBQcjBQZVAAGKBQbXAAGIAAGoAAAwAABIBQofBQnjBQmhBQjVAACKBQlXAABuAABEAAHEAAFcAAAUBQrDAAAyBQ1fBQ0jBQvVAACKBQzlBQyXAABuAAAEAAB0AACAAAEEBUafBSJHBRADBQ7jAAAwBQ_lBQ-XAAB4AACwAACuBRmFBRXLBRMhBRFjAAFsBRLlBRIVAAAYBRKXAAGgAACwAACuBRWNBRPjAACgBRVlBRSVAAAYBRUXAADQAACwAACuAAAWBRllBRehBRbVAAAYBRdXAAGgAACIBRkXBRhVAAAYBRjjAAAeAAEyAACIAADiBR-hBRzLBRqNAABKBRsVAAAYBRylBRxXBRwjAAAeAAHgAADkAADiBR9XBR2VAAAYBR8lBR7NBR6jAAAeAAEyAAACAADiAACIBSIXBSHLBSGNBSDjAAAeBSFVAAAYAAF6AAAWAAHEAAHuBSxDBSWFBSRLBSOhAABIBSQNAAACAAAWBSVlBSUXAAB4AACIAADiBSoNBSjLBSahAABKBSijBSdVAACoBShlBSgXAAB4AAH2AADiAAFsBSnlBSmXAAB4AACIAADiBSwlBSrXAAB4BSvjBSuVAACoAAAEAACAAADiBTdFBTILBS9hBS8VBS3nAAHQBS7XBS6lAAGgAADiAAIGAAB2BTHNBTGlBTBXAADQBTFnBTEVAAHcAAB2AAIGAADiAAAWBTclBTbXBTMhAAGgBTaNBTZVBTYbBTXZBTWjBTVnBTUpAABeAADsAAHIAAFcAAAQAACOAAB2AAAWAACIAADiBUFNBTyLBThhAABKBTxXBTwVBTvbBTujBTtZBTslBTrnBTqpAABeAADsAAFyAADiAAAQAAFsAAIIAAB2AAHuBUEhBUDlBUCXBUBVBUAbBT_ZBT-jBT9nBT8pAABeAADsAAHIAAFcAAAQAACOAAB2AACIAADiAAHEBUZLBUYVBUXhBUWXBUVbBUUjBUTpBUSZBURlBUQnAABeAACCAADiAAAQAADsAACAAADaAADkAAAWAAB2AAACBWILBWHXBUsHBUlhBUgjAAAeBUklBUjVAAAYAACKAACuBUrNBUojAAAeBUqVAAAYAACKAAAWBVKFBU1DBUwNAAACBU0hBUzlAAGgAADiAAAWBVJjBU6hBU5VAAF8AAB2BVINBVHVBVGbBVFZBVElBVDnBVCpAABeAADsAADwAADiAAAQAAEcAAB2AAAWAAAwBV0NBVjDBVUhBVPjAAH0BVTlBVSVAAIyAACKAACuBVijBVhVBVgZBVfbBVelBVdnBVcpAABeAADsAAFyAADiAAEcAAGaAAGcAAFsBVzhBVyjBVxVBVwbBVvZBVulBVtnBVspAABeAADsAADwAADiAAAQAAEcAAB2AAAwAABIBWGDBWFhBWEVBWDZBWCjBWBnBWAbBV_lBV-pAABeAADsAADiAAEcAACCAACAAAEeAAESAAAWAAEEAAEaAAAUBchPBaaLBYJNBXOHBWtFBWQDAAACBWsfBWlTBWUhAABKBWWjAACgBWYVAABiBWaZAACMBWcnAACiBWeXAACIBWgbAACOBWilAACkBWkpAAB-AABeBWnlAACkBWrXBWqVAAAEAAFMAAGOAACGBXNhBWwfAABKBXETBXDDBW0jAAGqBW2VAAB2BW4XAACIBW6bAACOBW8ZAAAQBW-lAAFqBXAnAAGUBXCpAAFkAABeAACGBXMDBXHjAAGqBXLVBXKXAABEAABuAACKAACGAAA2BXsfBXRhAABKBXfTBXejBXVlAABsBXdFBXYXAABuBXaDAAACBXcVAACKAABoAAA2AABUBXjDBXiFAAACAAA2BXrjBXmlAABsBXqVBXpXAAD-AAGOAABoAABUBX8TBX7DBXwFAAACBX6hBX5jBX0XAACIBX2lAAFqBX4VAAGKAABoAABUAAA2AACGBYIDBYFhBYEjBYBlAAFqBYDXAAGQAAB6AABUBYHFAAACAAA2AACGBZlHBY6DBYZfBYUTBYPjAAAwBYTFBYShAABIAAAWAABQBYYFBYXhAABIAAAWAABQBYvTBYuFBYthBYejAAFsBYgVAAB2BYiXAACIBYkbAACOBYmZAAAQBYolAAGYBYqnAAFyBYspAAGWAABeAAAWAABQBY5FBY4hBYzjAAFsBY3VBY2XAABEAABuAACKAAAWAABQBZkfBZZTBZGjBY_XAABuBZBlAABsBZFFBZEhAAFsAAAWAABQBZYFBZXhBZKVAAGcBZMXAACIBZOZAAGaBZQbAACOBZSlAACkBZUnAAFyBZWpAAB-AABeAAAWAABQBZjhBZiFBZdjAAFsBZhVBZgXAAHWAAFYAADOAABQAAAWAACGBaZFBZ-fBZ9jBZyTBZrlAABsBZtXAABuBZxhBZwVAACKAABoAAAWBZ0lAABsBZ4DBZ3hAABIAAAWBZ8VBZ7XAAD-AAGOAABoAABUBaMTBaLDBaKhBaJjBaElAAF-BaGXAACIBaIVAAF6AABoAABUAAAWAACGBaYDBaXhBaWjBaRlAAF-BaVVBaUXAAGSAAB6AABoAABUAAAWAACGAABQBbkHBbjDBbAFBa7NBa6fBazTBaihAABIBakVAAB2BamXAADkBaoZAAAQBaqnAADwBasjAAAwBaubAADaBawlAAD0BaypAAD4AABeBa1lAAD0Ba5XBa4VAAAEAAFUAAHGAAAUBa_hBa-fAABIAAAUAAAWBbifBbXTBbWNBbVhBbGXAAGwBbIVAAB2BbKZAAAQBbMbAAGyBbOjAAAwBbQlAAFqBbSnAADwBbUpAAFkAABeAAA2AABQBbhNBbghBbbjAAAwBbfVBbeXAAIeAAFaAAEyAAA2AABQAAAUAAAABcgDBcTNBcSfBb_TBb0FBbrhAABIBbzjBbuXAABuBbwVAACKBbylAAD0AABoAABUBb-hBb9jBb4XAABuBb6VAACKBb8lAAFqAABoAABUAAA2BcRjBcIFBcDlAAD0BcHVBcGXAAIMAAHGAAAmBcQhBcLlAAFqBcPVBcOXAAGQAAHGAAAmAAA2AABUAAAUBcfFBcaTBcZfBcYhAABIAAAWAAAUBcefBcdhAABIAAAWAAAUAABQAAAABgNDBeSHBdVfBdAFBcnhAABIBczTBcqjAAAwBcyNBcxlBcuVAABOBcwXAAB6AACwAACuAAAWBc3LBc2NAAACAAAWBc_lBc6jAAAwBc-XBc9VAABOAAEyAACIAADiBdUNBdDjAAAwBdTlBdShBdHLAABKBdNTBdKVAABOBdMXAAB6AACwBdRXBdQVAABOAAEyAACIAAA2AACuAABQBd1TBdmFBdlLBdaNAAACBdkhBddjAAFsBdjlBdgVAAB2BdiXAAGeAACwAACuAAAWAAAUBd0NBdzLBdyhBdrjAAGqBdxlBduVAAB2BdwXAAHCAACwAACuAAA2AAAUAABQBeRLBeENBeDXBeAhBd7jAAGqBd_lBd-VAAIOAACKAACuBeCFAAACAAA2AAEaBeQFBePhBeIjAAFsBeOXBeNlBeMVAAGiAACKAACuAABuAAAWAABQAAAUBfUFBexLBewjBethBecTBeZXAAGCBebVAAF6AAAGBeefAABIBesVBerXBeqZBepbBeolBennBempAABeAADsAABYAADiAAEcAAEYAAEaAAEQBevNAAACAAAWAABUBfTfBe-TBe9jBe2hAABIBe8NBe5VAACKBe7XAABuAAAGAAAWAABUBfSjBfRVBfChAABIBfQNBfPXBfOZBfNbBfMlBfLnBfKpAABeAADsAABYAADiAACOAAIWAACIAAAWAAAmAABUAAAUBgMNBgLhBfwLBfvjBfeTBfbXAAGIBfdVAAGKAAAGBfgfAABKBfuVBftXBfsZBfrbBfqlBfpnBfopAABeAADsAABYAADiAAEcAAEYAAEaAAEQAABUBgKfBf5TBf4jBf1VAACKBf3XAABuAAAGAABUBgJjBgIVBgHXBgGZBgFbBgElBgDnBgCpAABeAADsAABYAADiAACOAAIWAACIAAAmAABUAAAUAAA2AABQBiHLBhCTBhBfBgsNBgdjBgUhAABKBgcFBgXHAACgBgZVAACKBgbXAABuAAAGAAA2BgrHBgoFBgnlBgihAABKBgkVAABiBgmXAAB6AACwAACuBgqhAABKAAA2AABUBhAFBg_hBg4HBgxjAAFsBg3lBg0VAAGcBg2XAAB6AACwAACuBg-jBg7VAACKBg9XAABuAAAGAABUAAAWAABQAACGBiGfBhnNBhmXBhTHBhQFBhPlBhKhAABKBhMVAAE-BhOjAACgAADOAADiBhShAABKAAA2BhllBhWhAABKBhkFBhjVBhibBhhZBhgjBhfnBhepAABeAADsAABYAABUAAAQAAFiAAB2AAA2AADiAAGMBiFFBiEhBhzHBhylBhxXBhuVAAGiBhwjAAFsAADOAAGMAADiBiDVBiCXBiBjBiAbBh_ZBh-lBh9nBh8pAABeAADsAABYAADiAAAQAAFiAABUAAGMAAB2AAAWAABQAACGAAAAChudB_zJBuKBBnzPBkIDBiPLAAAABjVTBiSfAACGBiyNBiVFAABQBiXhAAAWBipHBiaVAAB2BicXAAGMBiejAABUBigbAAFiBiiZAAAQBiklAADiBimnAABYBiopAADsAABeBirlAADiBitXAAGMBixVBiwjAADOAAFsAAGiBi0XAAGMBjIHBi3lAADiBjHhBi6FAAA2Bi8VAAB2Bi-bAAFiBjAZAAAQBjCjAABUBjEnAABYBjGpAADsAABeAABKBjMFBjLhAAA2AABKBjOlAADiBjUhBjTVBjSjAADOAACgAAE-AABKBjXfAACGBjtNBjaFAABQBjchAAAWBjkHBjfjAABUBjjVBjiXAAAGAABuAACKBjsjBjnlAACuBjrVBjqXAACwAAB6AAGcAAFsBj9jBjwHAABUBj0FBjzhAAA2AABKBj2lAACuBj8hBj7VBj6XAACwAAB6AABiAABKBkHhBkAFAAA2BkGHBkFVBkEXAAAGAABuAACKAACgAABKBmEHBlDFBkMNAABQBkOhAAA2BkqLBkRfAAAUBkjTBkUjAABUBkWVAAAmBkYXAACIBkaZAAIWBkcbAACOBkelAADiBkgnAABYBkipAADsAABeBkljAABUBkpVBkoXAAAGAABuAACKBksjAABUBk-TBk9fBkwVAAEQBkyXAAEaBk0ZAAEYBk2bAAEcBk4lAADiBk6nAABYBk8pAADsAABeAABKBlCXBlBVAAAGAAGKAAGIBlnLBlGfAAAUBlcTBlJjAABUBlLVAAAmBlbhBlONAAAWBlQXAACIBlSZAAIWBlUbAACOBlWlAADiBlYnAABYBlapAADsAABeAABIBlejAABUBlmhBlhNAAAWBllVBlkXAAAGAABuAACKAABIBlpjAABUBlthBlsNAAAWAAACBl_TBl-fBlxVAAEQBlzXAAEaBl1ZAAEYBl3bAAEcBl5lAADiBl7nAABYBl9pAADsAABeAABIBmDXBmCVAAAGAAF6AAGCBnCfBmjTBmILAAAUBmWNBmLFAABQBmNhAAAWBmVjBmQXAABuBmSlAACuBmUVAACKAAGiAAFsBmYXAAEaBmchBmbFAAA2AAACBmijBmflAACuBmhVAACKAAIOAAGqBmzFBmmNAABQBmoLAAAUBmqhAAA2BmyjBmtlAACuBmxVBmwXAACwAAHCAAB2AAGqBm1LAAAUBnBNBm4hAAAWBnAjBm7lAACuBm_VBm-XAACwAAGeAAB2AAFsAAACBnYFBnFNAABQBnXjBnIlAACuBnKhAAA2BnWLBnRTBnOXAACIBnQVAAEyAABOBnVVBnUXAACwAAB6AABOAABKAAAwBnyhBnnTBnkLBndlAADiBnjjBngXAACIBniVAAEyAABOAAAwBnmNAAAWAAACBnxjBnqNAAAWBnslAACuBnwVBnvXAACwAAB6AABOAAAwAABIBp7LBoyHBn3DAAAABoFNBn6FAABQBoATBn9fAAAUBn_hAAAWAABIBoCfAAAUBoEhAAAWAABIBoHfAAAUBobTBoKjAABUBoUFBoNhAAA2BoTlBoQVAAAmBoSXAAHGAAGQAAFqBoalBoXVAAAmBoZXAAHGAAIMAAD0BonFBoehAAA2BogjAABUBomXBolVBoklAABoAAFqAACKAABuBoxhBoqjAABUBowXBovVBoulAABoAAD0AACKAABuAABIBo0DAAAABpYFBo3fAAAUBpDTBo6NAABQBo8hAAA2BpCjBo_VAAEyBpBXAAFaAAIeAAAwBpFNAABQBpHhAAA2BpXXBpWVBpVZBpUbBpTjBpSlBpRnBpQpAABeAAFkAADwAAFqAAAwAAGyAAAQAAB2AAGwBpeNBpbhAAAWBpdfAAAUAABIBpgfAAAUBpoTBpnlBpkXAAHGBpmVAAFUAAAEAAD0Bp6hBp5VBp4XBp3ZBp2nBp1jBp0bBpzlBpypAABeAAD4AAD0AADaAAAwAADwAAAQAADkAAB2AABIBsNNBqyHBp_FAABQBqbfBqOTBqDDAACGBqFhAAAWBqHjAABUBqNlBqKVAABoBqMXAAB6AAGSAAF-BqQDAACGBqShAAAWBqUjAABUBqalBqZXBqYVAABoAAF6AACIAAF-BqdjAABUBqpTBqolBqlDBqiVAABoBqkXAAGOAAD-BqnhAAAWAABIAABsBqxlBqwXBqthAAAWBqvVAABoAACKAABuAABsBreDBq1fAACGBrBTBq4hAAAWBq6FAABQBrAjBq9VAADOBq_XAAFYAAHWAAFsBrVjBrEFAABQBrGhAAAWBrUVBrTXBrSZBrRbBrQlBrPnBrOpAABeAAB-AAFyAACkAACOAAGaAACIAAGcBrdXBrclBrZFAABQBrbhAAAWAAFsAABsAABuBsAfBrrTBriFAABQBrkhAAAWBrqjBrnVAACKBrpXAABuAABEAAFsBrtFAABQBrvhAAAWBr_jBr-VBr9XBr8bBr7ZBr6lBr5nBr4pAABeAAGWAAFyAAGYAAAQAACOAACIAAB2AAFsBsGTBsDFAABQBsFhAAAWAABIBsMjBsJFAABQBsLhAAAWAABIAAAwBtJHBssfBsdTBsSDAACGBsWhBsVFAAA2AAACBsYjAABUBsclBsbXAAB6AAGQAAFqBsfDAACGBsrFBsihAAA2BskjAABUBsqXBsplBsoVAABoAAGKAAFqAACIAAACBtIhBs7TBs4DBsxjAABUBs3lBs0VAABoBs2XAAGOAAD-AABsBs6FAAA2AAACBs9jAABUBtHlBtAFAAA2BtGXBtFDBtEVAABoAACKAAACAABuAABsAABKBtrFBtMhAAA2BtqfBtXTBtQDAACGBtWjBtTVAACKBtVXAABuAABEAAGqBtZDAACGBtpjBtoVBtnXBtmbBtlZBtklBtjnBtipAABeAAFkAAGUAAFqAAAQAACOAACIAAB2AAGqAABKBuJDBtufAACGBt2TBt1lBtyXAAGOBt0VAAFMAAAEAACkBuIhBuHjBuGVBuFZBuEnBuDXBuCbBuBlBuApAABeAAB-AACkAACOAACIAACiAACMAABiAACgAABKAAACB1uPBzfTBv8fBuPLAAAUBuRXAAEaBvtHBvQFBunNBuWDAAEEBuYhAAAWBuaVAAESBucZAAEeBuejAACABugnAACCBuibAAEcBuklAADiBumpAADsAABeBu5DBuqhAABIBusjAAAwBuuVAAB2BuwbAAEcBuyZAAAQBu0lAADiBu2nAADwBu4pAADsAABeBvJhBu8jAAFsBu-VAAGcBvAZAAGaBvCbAAEcBvElAADiBvGnAAFyBvIpAADsAABeBvPjBvMlAACuBvOVAACKAAIyAAH0BvmDBvTjAAAwBvjhBvWNAAAWBvYVAAB2BvabAAEcBvcZAAAQBvelAADiBvgnAADwBvipAADsAABeBvlVAAB2AAF8BvsNBvphAAAWBvrlAADiAAGgAAACBv1hBvwNAAAWBv0jBvzVAACKAAAYAAAeBv7jBv4lAACuBv6VAACKAAAYAAAeByOHBxnDBw8FBwVNBwCLAAACBwEVAAB2BwGhAAAWBwIXAADkBwKbAADaBwMjAACABwOpAADsBwQZAAAQBwSlAADiBwUnAACCAABeBwpLBwYhAAHEBwalAADiBwcXAACIBweVAAB2BwgbAACOBwiZAAAQBwkjAAFcBwmnAAHIBwopAADsAABeBw7hBwsXAAHuBwuVAAB2BwwbAAIIBwyjAAFsBw0ZAAAQBw2lAADiBw4nAAFyBw6pAADsAABeAABKBxSLBw_lAADiBxBXAACIBxRhBxENAAAWBxGVAAB2BxIbAACOBxKZAAAQBxMjAAFcBxOnAAHIBxQpAADsAABeAAGgBxehBxVNAAAWBxXlAADiBxdXBxanAAIGBxcVAAB2AAHcAADQBxgVAAB2BxmnBxjXAAIGBxllAADiAAGgAAHQByDFBxyNBxrlAADiBxxXBxujAACABxwVAAAEAACoAAB4Bx4LBx1lAADiBx3XAACIAAB4ByChBx7jAAFsByBVBx-lAADiByAXAAH2AAB4AACoAABKByJLByGlAADiByIXAACIAAB4ByNhByMNAAAWAAACAABIBzYDByzFBychByTXAAHuByVLAAHEByXNAAAWBybjByaVAAF6AAAYAAAeByoLByfXAACIBynVByilAADiBykNAAACBymjAAEyAAAeAAAYByyNByxVByslAADiByuXAADkBywjAAHgAAAeAAAYAABKBzDLBy2lAADiBy-hBy5XAACIBy9VBy8jAAEyAAAeAAAYBzCVBzBXAACIAAGgAAAYBzPhBzGNAAAWBzOjBzJlAACuBzNVBzMXAACwAADQAAAYAACgBzXjBzSlAACuBzWVBzVXAACwAAGgAAAYAAFsBzejBzblAACuBzdXAACwAAB4AAAwB01HB0SFBzvNBzuDBzlfAAEEBznjAACABztVBzqlAAB0BzsXAAAEAABuAACKAAAyB0RDBz8LBzzfAAAUBz1jAAFcBz3hAAHEBz7VBz6XAABEAABuAACKB0GfBz_hAABIB0BjAAAwB0FVB0EXAAGoAAGIAAGKB0KjB0JhAAFsAABKB0QhB0PVB0OXAAH2AABuAACKAABKAAAyB0kfB0VLAAAUB0jDB0YjAAAwB0iNB0bhAAAWB0hVB0elAABOB0gXAAGoAAGgAAF8AAA0AAAyB00hB0nNAAAWB0zDB0sjB0rLAAFcAAA0B0yLB0xVB0wXAABEAABuAACKAAA0AAAyAAEsB1VfB04LAAAUB1INB1HDB08FAAEEB0-hAAAWB1GjB1BlAACuB1FVB1EXAACwAAGgAAAYAAFsAAAyB1UFB1TDB1MhAABIB1SjB1PlAACuB1RXAACwAAHCAAIaAAAyAAA0B1tjB1sDB1lhB1alAACuB1cNAAAWB1gFB1fXAACwAAB6B1kLB1jXAACwAAB6AAA0B1rFB1olAACuB1qXAACwAAB6AAEsAAAyAAFQB5ELB3hHB2wDB2LFB10NAAACB12hAAHEB2ATB15jAAFcB1_lB18VAAB2B1-XAAHGAAGQAAFqB2CfAAAUB2EjAAFcB2KXB2JVB2IlAAFgAAFqAACKAABuB2XNB2OhAAAWB2UTB2RVAAB2B2TjAAFcAAF8B2WfAAAUAAEsB2jTB2aVAAB2B2cjAAFcB2ihB2hXB2glAAHGAAEoAABWAAF8B2lfAAAUB2vhB2ojAAFcB2uXB2tVB2slAAFgAAEwAACKAABWAAEsB3SFB27NB26TB21fAAAUB23VAABiB25jAACAAACoAAAyB3FhB3ETB2_fAAAUB3BVAAH4B3DjAAFsAACoAAAyB3HfAAAUB3RTB3MXB3LlAAHGAAFqB3QVB3PlAAFUAAB4AAIgAAAyB3YNB3VhAAAWB3XfAAAUAABIB3afAAAUB3gTB3fXB3elAAHGAAD0AABWAAAyB37NB3kfAAAUB30TB3vDB3oFAAACB3qhAAAWB3uVB3tjAAEyAAFsAAAYB3zVB3yjAAEyAAAwAAAYB36DB33FAAACB35hAAAWAAEsAAAyB4lFB3-fAAAUB4QTB4LDB4ChAAHEB4KVB4FjAAEyB4JXB4IlAAFUAAFqAAAeAAAYB4PVB4OjAAEyAAAwAAAYB4kDB4jjB4UhAAHEB4iXB4hbB4gVB4fZB4elB4dnB4cpAABeAAFkAAEuAAFqAAAaAAAYAAGyAAGwAAFQAAAyB5DVB4uTB4pjAAEyB4tXB4slAAFUAACyAAAeB4wfAAAUB5CDB5BhB5AXB4_ZB4-nB49jB48bB47lB46pAABeAAFSAAEwAABGAAFQAAEuAAAaAABWAAEsAAAyAAAYB8SNB7LDB52fB5bHB5KFAAEEB5STB5NjAAAwB5PVAAB2B5RhAAAWAAF8B5UhAAAWB5alB5XVAABOB5ZjAAAwAAF8AAGmB5dFAAEEB5fhAAAWB5lTB5kjB5jVAACKAAAYAAFsB51VB50XB5zbB5yZB5xjB5wlB5vnB5upAABeAAGkAAFyAAGmAAFsAAAaAACOAACIAAAYB6oTB6NHB6CFB57VAAB2B59jAACAB6BlB6AXAAIKAAD-AABsB6EhAAAWB6GVAAB2B6MXB6LbB6KnAAAoAAHQAAHwAAI0B6VFB6UVB6RjAAHgB6TlAAHkAABsAAAYB6XhAAAWB6nVB6mXB6lbB6kjB6jZB6ilB6hnB6gpAABeAAB-AAFyAACkAAAaAAFsAAHwAAI0AAAYB6-jB6rhAAAWB69FB6uHAACAB68lB67bB66VB65XB64ZB63nB62pAABeAAB-AAEuAAAaAACIAAAYAACOAACkAAEsB7KXB7JHB7IlB7FFB7EVAACEAACKB7HhAAAWAAEsAABsAAFQAABuB7xHB7kFB7jTB7afB7RVAAESB7ZXB7UjAABuB7WhAAAWB7YlAAB6AAFWAAFGB7ilB7dVAACEB7hXB7gjAACAAACoAAFGAACkAAAyB7mhAAAWB7wfB7vTB7uXB7rjAABuB7tlAAB6AAF-AAHyAAAyAABIB77fB76TB75XB72jAABuB74lAAB6AAECAAHyAAAyB8RTB8QXB8PlB8AhAAAWB8OFB8NnB8MVB8LZB8KbB8JjB8IpAABeAAB-AAAwAAB8AAAaAAAYAADwAABIAACkAAHyAAAyB-2FB95hB9IDB8rHB8YfAABIB8iTB8bjAAFsB8hlB8eVAAB2B8gXAAGeAAD-AABsB8kjAAFsB8qlB8pXB8oVAAGiAACKAABuAABsB8tfAABIB83TB8yjB8xVAAF6AAAYB82XB81lAAGeAABsAAAeB9HjB9GlB9FbB9EVB9DXB9CZB9BnB9ApAABeAAB-AAEuAAAaAACIAAAYAACOAACkAAFQB9eHB9dTB9UfB9NVAAGcB9TXB9QjAABuB9SlAAB6AAFWAAFGB9clB9XVAAGiB9bXB9ajAAFsAACoAAFGAACkAAAyB94TB9nfB9mXB9jjAABuB9llAAB6AAECAAHyB93VB92jB91nB90XB9zZB9ybB9xlB9wpAABeAAB-AACkAAB8AAAaAAHyAADwAAAwAAAYAAAyB-XTB-QDB-PfB-GHB9_jAAAwB-FlB-CVAABOB-EXAAB6AAGQAAFqB-KjB-JVAACKAAAYB-OXB-NlAAB6AAFqAAAeAABKB-WfB-VXB-UlAAB6AAFqAAHyAABKB-1fB-0DB-jHB-cjAAAwB-iXB-hlB-gVAABOAAGKAAFqAACIB-zjB-ylB-xbB-wVB-vXB-uZB-tnB-spAABeAAFkAAIYAAAaAACIAAAYAACOAAFqAAIaAAAyAABKB_yTB_THB_SDB_FfB-8jAAAwB--VAAB2B_EhB_DXB_ClAAB6AAEoAABWAAF8B_RhB_QlB_PXB_KVAAB2B_ObB_NnAAAoAAHcAABGAABWAACkAABKAAACB_dfB_cXB_XlAAB6B_bVB_ajAABuAACyAAAYAABWB_xDB_whB_vVB_uXB_tbB_sjB_rpB_qZB_plB_onAABeAACiAACkAAAaAAB-AACgAABGAABWAAAYAABKAAACAAA0CQtBCJaPCGBLCDANCAtFB_6DAAACCAaHB_9fAACsCARTCAAlAABaCAChAAA2CAEXAACICAGbAACOCAIpAABcCAKVAABiCAMZAACMCAOjAABUCAQnAABYAABeCATjAABUCAZVCAWlAABaCAYXAAAEAABuAACKCAcfAACsCAmTCAflAABaCAljCAiXAACICAkVAAEiAABOAAAwCAsjCAplAABMCArXAAEkAAB6AAAwCBhhCAwDAAG6CBOTCAzfAABKCBFHCA2VAAG2CA4XAACICA6ZAAG4CA8bAACOCA-jAABUCBAlAAFqCBCnAABYCBEpAAFkAABeCBNjCBIXAACICBKlAAFqCBMVAAGKAABOAAAwCBQfAABKCBYHCBTjAABUCBXVCBWXAAGAAABuAACKCBgjCBblAAFqCBfVCBeXAAGQAAB6AABOAAAwCCPDCB-HCBlfAACGCB3TCBolAAG8CBqVAAB2CBsXAACICBubAACOCBwZAAAQCByjAABUCB0nAABYCB2pAAG-AABeCB5jAABUCB9VCB8XAABEAABuAACKCCAlAAG8CCCfAACGCCITCCHjCCGVAADOAAGiAAFsCCOVCCNXCCMnAAFAAAFyAAB6AAGcCCrHCCqfCCjTCCUjAABUCCWVAAEQCCYXAACICCaZAAEYCCcbAACOCCelAACkCCgnAABYCCipAAB-AABeCCljAABUCCpVCCoXAAF4AAGCAAF6AABICC_fCC2TCC1jCCwlAABsCCyXAABuCC0VAACKAAGiAAFsCC-jCC5lAABsCC9VCC8XAAD-AAGeAAB2AAFsAABICECDCDDlAAG8CDjHCDGfAACGCDaTCDJVAAB2CDZhCDMFAAA2CDOXAACICDQbAACOCDSZAAAQCDUjAABUCDWnAABYCDYpAAG-AABeAAHMCDihCDdjAABUCDhXCDgVAABEAACKAABuAAE2CD5hCDmFAAA2CDofAACGCDwTCDrXAACICDvVCDujAADOAAFEAAD6CD4jCD3VCD2XCD1nAAFAAAE4AAB6AAD6AAFICEBVCEAXCD9TAACICD_fAACGAAE2AAHSAAHMCFAHCElfCEaTCEHjAABUCEJVAAEQCEZhCEMFAAA2CEOXAACICEQZAAEYCESbAACOCEUlAACkCEWnAABYCEYpAAB-AABeAAGECEcjAABUCEghCEfFAAA2AADYCEkVCEjXAAF4AAGGAAGECE7TCEyhCEpFAAA2CErjAABUCExVCEulAABoCEwXAACIAAFCAAIUCE4VCE1lAABoCE3XAACIAAHSCE6jAABUAAGECE_hCE-FAAA2AADYAAE2CFuTCFXfCFOjCFFlAABsCFHXAABuCFNhCFKFAAA2CFMVAACKAAD6AAHSCFUhCFRFAAA2CFTXAACIAAFECFWXAACIAAGGCFjhCFaFAAA2CFiVCFdXAACICFhjCFglAAEAAAFCAAAwAAD6CFtVCFsFCFnXAACICFrjCFqlAAEAAAHSAAAwAABIAAIiCF8fCF7FCFyhAAA2CF6jCF1lAABsCF5VCF4XAAD-AAHSAAB2AAGsAADYCGAhCF_FAAA2AADYAAE2CIjNCHEFCGlHCGcfCGbTCGIDAACGCGKhAAA2CGMjAABUCGOVAAEQCGQZAAEYCGSnAABYCGUXAAEUCGWbAAEWCGYlAABaCGapAABcAABeAAAICGejAABUCGkVCGhlAABaCGjXAAAEAABwAACQCGvDCGofAACGCGuTCGrlAABaCGtXAADkAAEmAAAICG7fCG6TCGzXAAEUCG5jCG2hAAA2CG4VAACKAAE0AAFeAAAICHDjCG-lAABMCHCVCHBXAAEkAAEmAABOAAAwCHyfCHfHCHeTCHJDAACGCHLjAABUCHbhCHOVAAEQCHQXAAGwCHSZAAEYCHUbAAGyCHWlAAFqCHYnAABYCHapAAFkAABeCHdVAAEQAAGuAAAICHxTCHqhCHjXAAGwCHlDAACGCHpjCHoVAACKAAE0AAFeCHwjCHtDAACGCHvVAACKAAE0AAFsAAAICIOjCH1HAABUCIHhCH-DCH9TCH6XAAFYCH8lAAFqAAEmAAAICIGVCIFTCICXAAGQCIElAAFqAAEmAAAIAAE0CINVCIMDCILTAADOAAAIAABIAAHYCIiVCIZHCIYTCITDAAB2CIXhCIWXAAGAAABwAABIAAAICIhDCIgTCIfhCIeXAAG0AABwAAFsAAAIAAAwAACQCI_HCIyfCIxTCIoDAACGCIqjAABUCIuhCItFAAA2AAACCIwVAAEQAAGEAAAICI0jAABUCI-hCI9TCI8VCI5DAAB2CI7FAAA2AAACAACQAAAIAABKCJNDCJCfAACGCJGFCJFhAAA2AABKCJMTCJLVCJKjAADOAACgAAD6AAAICJRhCJQFAAA2AAACCJZfCJYTCJXjCJWVAACKAAE0AAGqAAAIAABKCLofCKTHCJwTCJfVAAEQCJvXCJiDAACGCJkjAABUCJqhCJnFAAA2CJplAAB6AACUCJuNCJtlAAB6AACUAAGEAAAMCJyDAACGCKEFCKDLCJ2NAACsCJ4hAAA2CKCXCJ9VCJ8lAABoAAFqCKBlCKAjAABUAAGEAACUAADqAAAICKSNCKRLCKIhAABKCKQXCKPlCKMVAABoCKOjAABUAAF6AAF2AADqAAAIAADYCK_NCKWDAACGCK2LCKhTCKgXCKbhAABKCKdFAACsCKfjAABuAAFsAADqCKjFAACsCKlhAABKCK1VCK0XCKzbCKyZCKxjCKwlCKvnCKupAABeAAF0AAFyAAF2AAFsAAAQAADeAADqAAB2CK-TCK9XCK6jAABuCK8lAAB6AAECAADqAAAICLbFCLChAAA2CLaXCLHTCLGlAAB6AAFqCLJDAACGCLZLCLYVCLXbCLWZCLVjCLUlCLTnCLSpAABeAAFkAAIEAAFqAAGsAAAQAADeAAB2AAAIAADqCLnVCLkTCLfjAACKCLjXCLilAAB6AACyAADqCLmDAACGAADYAAD6CPwLCONTCM6HCMRNCL6hCLvVAAG2CL5XCLyDAAG6CL0FAAA2CL2jAABUCL4lAAHCAACUAAAMCMAVCL9DAAB2CL_FAABiAABICMQXCMJDCMEFAAACCMGjAABUCMIlAAGOAACUCMPFCMMjAABUCMOlAACSAACUAABIAAAMCMphCMeDCMVVAAB2CMdXCMYFAAA2CMajAABUCMclAAGOAACUAAAMCMgFAAA2CMoXCMnlCMkVAABoCMmjAABUAAIUAAD0AADqCMxVCMsDAAB2CMwXCMvlAABoAAFqAADqCM5XCM4lCM1DAAGOCM3jAABUAAGEAACUAAAMCNUNCNFDCNEXCM_hAAG6CNBFAAACCNDjAAFYAAFsAADqCNTXCNKhCNJjAAGIAAAwCNSFCNNlAACSCNRVCNQjAAEiAAAwAABOAABIAADqCNyFCNXhAAA2CNrVCNqXCNdDCNclAAFMAAFqCNpZCNobCNnjCNmlCNlnCNkpAABeAAFkAADwAAFqAAAwAADeAAH-AADqCNxXCNwDCNvlAAGOAACUAAIiAAAMCOMVCN7DCN6XCN3jAADOCN5lAAFMAACyAADqCOLhCOKXCOJZCOInCOHjCOGbCOFlCOEpAABeAAD4AAD0AADeAAAwAADwAADuAADqAABIAAD6CPNNCOWHCORjAABUCOVlCOUVAABoAACKAABqCOsDCOrXCOaFAAACCOchAAG6COqVCOpjCOoZCOnbCOmlCOlnCOkpAABeAAFKAAFyAAE6AADeAAGaAAFsAAGcAADqCPMVCPLjCO8FCO7XCO6bCO5ZCO4lCO3nCO2pAABeAAFKAADwAAE6AAAQAADeAADqCPKhCPJXCPIbCPHZCPGlCPFnCPEpAABeAAFKAADwAAE6AAAQAADeAADqAABIAAAwAAB2CPvhCPQFAAA2CPcHCPblCPUjAABUCPaXCPZDCPYVAABoAACKAADYAABuAAE6CPuDCPtXCPsVCPrZCPqjCPpnCPobCPnlCPmpAABeAAFKAAE6AADeAAE4AAFIAADuAAD6AADqAADYAAE2CQsTCQhjCP0HAABUCQaVCP3DAADOCQJFCP6hAAA2CQINCQHXCQGZCQFbCQElCQDnCQCpAABeAAB-AADwAACkAADeAAH8AADqAABKCQZNCQYhCQXXCQWZCQVbCQUlCQTnCQSpAABeAAB-AADwAACkAADeAAH8AADqAABIAAACCQglCQfDCQeXAAFYAAAMAAE0AACUCQrXCQqlCQlDAAGOCQpHCQoVAABoAACQAAAwAABsAABwAAAICZ1PCV4HCT3NCSAFCRbLCQ0DAAACCRKfCRJTCQ4hAABKCQ6jAACgCQ8VAABiCQ-ZAACMCRAnAACiCRCXAACICREbAACOCRGlAACkCRIpAAB-AABeAAAyCRaTCRNVAABiCRPXAACICRRZAACMCRZnCRUhAAFyCRWbAAAqCRYpAABSAACmAAByAAAyCR_DCRyfCRxTCRghAABICRiVAAB2CRkXAADkCRmZAAAQCRonAADwCRqjAAAwCRsbAADaCRulAAD0CRwpAAD4AABeAAAICR-TCR1VAAB2CR9jCR4hAAFsCR6ZAAAQCR8lAACyAAEgAACQAAAIAAAACTOLCSlhCSEfAABKCScTCSXDCSIjAAGqCSKVAAB2CSMXAACICSObAACOCSQZAAAQCSSlAAFqCSUnAAGUCSWpAAFkAABeCSZXAACICSblAAFqAAB4CSkDCSfjAAGqCSjVCSiXAABEAABuAACKAAAyCTBfCS2TCStjCSqlAABsCSsXAABuAAGgCS1VCSwlAACkCSyDAAB2CS0XAACIAAGgAAF8CTADCS5jAAAwCS_VCS8lAABOCS-XAABEAAGgAAF8AAAyCTNTCTMDCTFVAAB2CTLjCTIlAAECCTKXAACIAAGgAAF8AABIAAEsCTqfCTpTCToDCTjhCTUXAAGwCTWVAAB2CTYZAAAQCTabAAGyCTcjAAAwCTelAAFqCTgnAADwCTipAAFkAABeCTlVAAB2CTnjAAAwAAF8AAAAAAAICT2hCT1TCT0DCTvVAAB2CTzjCTylAAFqAAEgAACQAAAAAAAIAAHaCVfLCUuDCUHfCT8jAAAwCUAhCT_FAABIAABQCUGVCUDTAAB2CUFXAABEAAGGAAGECUjTCUchCUbFCUMjAAFsCUOVAAB2CUQXAACICUSbAACOCUUZAAAQCUWlAAGYCUYnAAFyCUapAAGWAABeAABQCUeVAAB2CUijCUhlAAECAAHMAAGECUthCUsFCUnjAAFsCUrVCUqXAABEAABuAACKAABQAAE2CVeTCVRfCU6jCUzlAABsCU1XAABuCU5hCU4FAAFsAABQAAHSCVMhCVLFCU-VAAGcCVAXAACICVCZAAGaCVEbAACOCVGlAACkCVInAAFyCVKpAAB-AABeAABQCVQVCVPXAACIAAGGAAGECVdhCVcFCVZVCVWlAAEACVYXAACIAAB4CVbjAAFsAACoAABQAAH6AAAyCV3DCVsfCVrTCVkjAAAwCVohCVnFAABIAABQCVqVAAB2AAGEAAAICV2TCV1hCV0FCVxVAAB2CVzjAAFsAACQAABQAABKAAAIAAAACYsLCXVNCWefCV9hAABKCWRTCWKjCWBlAABsCWDXAABuCWJFCWGDAAACCWIVAACKAAAYAAGgCWQFCWNDAAACCWPXAACIAAAeAAFsCWdDCWUFAAACCWcjCWXlAABsCWbVCWaXAAD-AAGgAAAYAAFsAAAyCXGTCWzDCWiFAAACCWqhCWlXAACICWpVCWojAAGKAAAeAAAYCWyVCWtXAACICWxjCWwlAAEAAAGgAAAeAAAYCW7hCW2XAACICW6VCW5jAAGKAAAeAAAYCXFVCXEnCW_XAACICXDjCXClAAEAAAB4AAAeAADwAAAYCXUDCXRhCXQjCXLFAAACCXNXAAGQCXPlAAFqAAB6AAFQCXTFAAACAAEsAAAyCYNhCX8TCXnfCXijCXbXAABuCXhFCXelAABsCXgVAACKAAAYAABQCXmFCXlXAACIAAAeAABQCX7FCXyDCXrXAACICXxjCXulAAF-CXwVAAF6AAAYAAAeCX6VCX1XAACICX5jCX4lAAEAAAB4AAAeAAAYAABQCYCfCYBDCYAFAABIAABQAAAyCYMDCYLFCYKjCYHlAAF-CYJXAAGSAAB6AAFQAABQAAAyCYdTCYcVCYbjCYSfAACKCYaDCYVlAAEACYZFCYYXAACIAAHSAABQAAH6AAFoAAAYCYrfCYqjCYpVCYilAABsCYoFCYnDCYmXAAD-AAHSAAAyAABQAAAYAAFoAAE2CZUfCZTTCZINCZHDCY6FCYzXAADkCY1hAABICY5VCY4jAACKAAAeAAAYCZChCY9XAAGwCZBjCZAVAACKAAAYAAAeCZGjCZFVAACKAAAYAAFsAAAACZOhCZNDCZMFAABIAABQAAAACZSjCZRVAACKAAAYAAFoAAAICZ0TCZzDCZqNCZpVCZojCZhFCZchAAF6CZeXAADkCZglAAEqAAEmCZnhCZkXAAGQCZmlAAFqAAEmAAHaAAEKAAAYCZyFCZxjCZwVCZvhAAF6AABKAAAYAAEKAABQAAAAAAAICfrDCcmHCa3fCaaFCZ7hAABICaJNCZ-LAAACCaITCaBVAAB2CaHXCaEjAAAwCaGlAAB6AACUAAAMAAAICaZXCaQTCaNVAAB2CaPlAAB6AACUCaUVCaTlAABOAAFqCaYlCaXjAAAwAAGEAACUAADqCa2NCapTCaeVAAB2CaoXCalhCaijAAAwCaklAAB6AACUCanjAAAwAAF8AAAMCa1LCashAABKCa0XCaxVCawlAABOAAFuCazjAAAwAAF8AADqAAAIAABQCcLTCbqLCbRNCa8FAAACCbGhCa_VAAB2CbFXCbCjAAGICbElAAHCAACUAAAMCbIVAAB2CbQXCbPlCbObCbNnAAAoAAHQAADeAACUAAAMCbdhCbcFCbVVAAB2CbbXCbYjAAFsCbalAAGeAACUAAAMAABQCbpXCbgVAAB2CboFCbnlCbmbCblnAAAoAAHOAADeAACUAABQAADqCcKXCbtVAAB2CcJlCb8hCbxFAAGeCb7NCb0ZAAAQCb6jCb5bCb4nAAAoAAHoAADeAABkAABQCcIFCcHNCcAZAAAQCcGjCcFbCcEnAAAoAAHoAADeAABkAABKAAHaAACUAADqCclLCcghCcVFCcQjAAFsCcUlCcTVAAGiAACKAABqCcfNCcYjAAGqCceXCcdlCccVAAIOAACKAABqAABuAABQCckNCcjFAAACAAEsAAE2AAAICeKFCdlLCdkXCdBhCcwTCctjAAGCCcvlAAGeAAEGCcyfAABICdAjCc_VCc-bCc9ZCc8lCc7nCc6pAABeAAFKAAEuAAE6AAAaAADeAAAYAAFQCdDNAAACCdjVCdUTCdTjCdIfAABuCdSbCdRZCdQlCdPnCdOpAABeAAFkAAFmAAFqAAAaAADeAAFoCdifCdhbCdgjCdfZCdelCddnCdcpAABeAAFkAAFmAAFqAAAaAAFoAADeAAE2AAAYAADqCdzfCdyTCdxXCdqhAABICdsjAABuCdwNCdvlAAB6AAEGAAFoAADqAAAICeJTCeIjCeHVCd4hAAF6CeGNCeFXCeEbCeDZCeClCeBnCeApAABeAAB-AAHmAACkAAAaAADeAADqAABKAAAYAAEKAAAICfqNCfJLCemhCelXCeUTCeRjAAGICeTlAAHCAAEGCeWfAABKCekjCejVCeibCehZCeglCefnCeepAABeAAFKAAEuAAE6AAAaAADeAAAYAAFQAADqCfIVCfHjCe4TCe3XCesfAABuCe2bCe1ZCe0lCeznCeypAABeAAFwAAFyAAFuAAAaAADeAADqCfGfCfFXCfEbCfDZCfClCfBnCfApAABeAAFwAAFyAAFuAAAaAADeAADqAAEsAAFsAAAYCfVfCfUTCfTXCfOjAABuCfShCfRlAAB6AAEGAAFsAADqAAAICfpTCfoVCfnjCfmhCflXCfkbCfjZCfilCfhnCfgpAABeAAB-AAHmAACkAAAaAADeAADqAAHaAAEKAAAYAAAIAABQChtTCgofCgnXCgSHCgHFCgGLCf7NCf0jAABuCf2hAABKCf4VAABiCf6lAAB6AACUCgDhCf-jAABuCgAVAAGcCgClAAB6AACUCgFlAAB6AAFqAAAACgRNCgQLCgLhAABKCgNjAABuCgPlAAB6AAFuAAAAAABQCgaNCgZLCgWjAABuCgYlAAB6AAEGAAAACgmFCglVCgejAABuCgkLCgjhCgilAAB6AAEGAAFoAAAAAAAYAABQAADqChsLChNNChMXCg5HCg0FCgvjAACaCgzlCgyVAABiAACoAADCCg4hCg3lAAHCAAIAAABIChLlCg8hAAHCChKFChJnChIVChHZChGbChFjChEpAABeAAICAAAwAADeAAAaAAAYAADwAABIAAIAAADqChrFChqhChZHChYXChXlChUVAAGiChWjAAFsAACoAAIAAADqChpXCholChnnChmVChlZChkbChjjChipAABeAAICAAAwAADeAAAaAAAYAADwAAIAAADqAAH6AABQAAAAAAAyCvcPCn1HClYTCjbVCh0DAAB2CiWLCiDfCh4jAACKCiANCh7FAABiCh9hAABKCh_XAACIAABACiCXAACIAABACiNNCiGFAABiCiMhCiJXAACICiLlAAEAAAC-AABICiVBCiQJAAAmCiSXAACICiUlAAEAAAC-AACGCi-FCinNCighCibfAAGcCidlAAB0CifXAAAEAAC-CiiXAAAECimjCillAAB0AAC-AABACizhCiqfAAGcCiyJCixBCiujAAFsCiwXAAAGAABAAACGAAAUCi9fCi2jAACKCi8XCi7BCi6JAAAGAAAWAAG6AABAAABKCjOfCjBjAACKCjNNCjGhCjFXAAGwAABACjMXCjLBCjKJAAAGAAHEAAA2AABAAAACCjaJCjZBCjYNCjXhCjUjAAFoCjWXAAAGAABAAABIAAACAACGAAAUClXjCkGfCjjLCjgXAABuCjilAABsAACcCjlDAAAwCjxhCjuNCjpXAABuCjrFAAFsCjtlAAFqAACcCjwFAAFsAAACCj_NCj2FCj1lAACyAACcCj4XAABuCj-BCj9lCj8JAAEGAAHEAACcAAA2CkFJCkElCkDBAAEGAAG6AACcAAAWCkqLCkTDCkQhCkLFAAFsCkNNAAGqCkPlAAECAACcCkSlAAECAACcCkVXAACICkplCkgFCkZNAACyCkfBCkcJAAEGCkehAAFsAAAWAACGCkoBCkjJAAEGCknNCkmhAAFqAABIAAEEAACGAACcClWJCk_BCk2hCkvNAAFoCkxFAAFsCk1DCk0lAAEGAACcAAACCk-NCk5FAABQCk9DCk8lAAEGAACcAABIAABKClNFClINClHDClEXAADkClGlAACyAACcAACGClMDClLhAAFsAABKAACGClVDClUNClThClSlAAFqAACcAAA2AACsAACGAAAUAAA6Cn0fCmhLCluDCldjAAAwCltVCloNClhFAAACCljhAABKClllAABOClnXAABEAABAClqlAABOClsXAABEAABAAAA6CmEjClxlAABsCl7FCl0NAACgCl6BCl3JAAEKCl5hAAFsAAAWAAAyCmDBCl-JAAEKCmCNCmBhAABKAADUAADYAAAyCmgVCmVFCmMNCmJlAAB0CmLXAAAEAABACmUXCmPhAAHWCmTBCmSJAAAGAAAWAAAyAABACmfhCmYNAABKCmeBCmdJCmcXAAAGAABAAADYAAAyAADUAAA6CnXNCm2FCmrDCmmlAAD0CmqXCmpVAAAEAACcAAC-CmxVCmuXAAAECmwlAAB0AAC-Cm1jCm0lAACyAACcAAA6CnEDCm5jAAAwCnDVCnCXCm9hAAIeCnBBCnAJAAAGAAAIAAA2AABAAAA6CnWhCnNjCnIlAAFqCnMBCnLJAAFoAAAIAAAyCnVVCnUXCnTBCnSJAAAGAAAIAAAyAABAAAA6AADUCnzhCnmDCnbjAAAwCnlVCneFAABICnkJCnjBCniXAAAGAABAAAA0AAAIAAA6CnyFCnpjAAFsCnxVCnwXCnvBCnuJAAAGAAAIAAAyAABAAAA6AAACAAC0AAASCsVfCrAjCoxTCn-LCn7lAABsCn9XAABuAAC-CoAVAACKCoYhCoDXAABuCoXBCoOJCoNlCoIDAADCCoKNAAFqCoMFAAFuAAACAACcCoWDCoTNCoSlAAFqAACcCoVFAABIAAD6AAE0AAAYCowBColJCogDCodXAABuCoflAADCAACcCokFCojNAABQAAIQAAHeCovNCouDCotFCoqXAABuCoslAAD0AACcAAHeAAE0AAAWAAAYCpxLCpgDCo1lAABsCpNhCpCBCo5FAABICo7JAAAACo9NAABKCpBVCpAXAAD-AAC-AACECpMVCpFFAABICpHNAABKCpLJCpKXAAD-AAC-AABQAAAYCpfVCpYBCpRJAAAACpXNCpUFAAACCpWXAAD-AAC-AAAWCpeFCpbNAAACCpdXAAD-AAC-AAA2AACcCpilAABsCpwVCpvBCpqhCpnNAABKCppXAAD-AAC-CpuFCptXAAD-AAC-AADUAAAyAAB2CqlDCqOBCqNJCp8FCp3lAADCCp5NAABQCp7hAABIAAC0Cp-lAADCCqGhCqBNAAH6CqFVCqEXAADAAAC-AABiCqMVCqLNCqKXAADAAAC-AAC0AACcAAAICqgNCqfVCqYFCqThAABICqVXAAIMCqXlAAD0AAC-CqehCqbXAAGQCqdlAAFqAAC-AAA2AAAYCqkFCqjhAABIAAC0AAA0Cq_JCq-BCq5hCqwFCqrlAAFuCqvVCquXAAHAAAC-AAB2Cq4NCq3VCq0XAAGQCq2lAAFqAAC-AAB2AAACCq9FCq8NAABQAAC0AADUAAAyAAAICsUBCrzDCrcJCrRFCrGhAABICrIlAAIACrQXCrLTAAGMCrNLAAAACrPNAABQAAC0AABACrbhCrUNAAH6CrWLAAAACraTCrZXAAGMAABAAAC2AAFsCruNCrlFCrgLAAACCrkTCrjXAADkAABAAAAICrthCroLAABKCrsTCrrXAAGwAABAAAAIAAFsCryFCrxhAABIAAAWAACACsTTCsALCr7hCr4NAABKCr6XAACIAABACr_VCr-XAACIAABAAAA6CsSJCsLhCsKXCsFNAAGwCsJFCsIVAAIwAAA6AAACAABACsRVCsQFCsPNAABQAAGqAAFsAAA6AAFcAADWAABUCvbTCumDCtvBCtKJCsnFCscXAAGMCsmlCsfhAAFuCshVAADMCsjLAAAACslNAABQAABKAAC-Cs9VCsqXAADKCssLAAAACs2NCsxhCswlAADMAAC-Cs1jCs0lAADMAAC-AABACs8jCs7hCs6lAADMAAC-AABKAABACtJhCtALAAAACtINCtDXAAGMCtHjCtGlAAFqAACcAAA6AAD8AAHeCtuLCtVFCtONAAACCtUhCtRXAACICtTlAAGYAAC-AAAWCtlNCtchCtZXAACICtblAAFqAAC-CtkVCtjjCtglAAEACtiXAACIAAC-AAFsAAHeCttVCtsjCtplAAEACtrXAACIAAC-AACAAAD6AAAUCulVCuKLCt9FCt8jCt1hAAF6Ct3NAAACCt5lAAEACt7XAACIAAC-AABUCuJhCuIjCuBNAAGKCuHZCuElAAEACuGXAACIAAC-AAAaAABUAAA2CuYFCuXjCuOhAAF6CuWNCuVnCuSXAADkCuUlAAEqAAC-AABYAABKAABUCukNCujhCuijCuhnCueXAAGQCuglAAFqAAC-AABYAABUAAA2AACsAAAYCvaVCu9LCu8jCuzhCusNAAGKCuyBCuvlAAEACuxXAACIAAC-AACGCu7BCu6FCu3lAAEACu5XAACIAAC-AABIAACGAAAwCvZJCvYBCvNFCvMjCvJhCvENAABQCvGXAAHACvIlAAFuAAC-CvLNAABQAABKAAAwCvXNCvWhCvVjCvSXAAGQCvUlAAFqAAC-AAAwAABIAAACAACGAAAUAAAiAAASC_kJC5XBCzILCwbNCv6HCvtjCvkhAAFoCvmfAAEKCvsTCvpFAABQCvrDAAAAAABIAAASCv5VCvwTAAAmCv4fCvzhAABKCv1DAAAACv3FAABQAADUAAASAAA6Cv8DAAAACwQfCwLTCwGjCwBhAABKCwDVAACKCwFFAABQAAHeCwIhAABKCwKFAABQAAFsCwNFAABQCwPhAABKAADUCwaTCwZVCwYjCwVhAAGKCwXFAABQAABIAAAwAAAiAAASCxVHCw6fCwfjAAEKCwthCwsVCwjDAAAACwlFAAHaCwnTAAAmCwrXCwqlAAEIAADcAABAAAA6Cw5XCw4VCwxDAAAACwzTAAAmCw3FCw2lAAEIAAFqAADUAAA6AAA-CxUTCw9DAAAACxLhCxEFCxBVAAAmCxDjAAFsAAA6CxKXCxHVAAAmCxJjAAEMAAA6AAD2CxTXCxOVAAAmCxSFCxRjAAEMAAA6AABIAAA-AAASCyHFCxYDAAAACxyfCxbhAAHaCxxXCxiTCxfjAABuCxhlAAB6AAFqCxwVCxvZCxubCxtjCxslCxrnCxqpAABeAAFkAADoAAFqAADWAABCAAAQAAB2AAA-CyGTCyFVCyEjCx3hAAIkCyDXCyCbCyBZCyAlCx_nCx-pAABeAAFkAADwAAFqAAAcAABCAAA-AAAwAAAiAAASCyJDAAAACyzfCygTCybhCyWVCyPjAACKCyVXCyUZCyTlAAB6AACyAAA8AABACyaXCyZjAABuAAA6AAAECyfVCyejAACKAAFsAAHeCyyhCyxVCywZCyvnCyuXCytjCysbCyrlCyqpAABeAADmAADcAADaAADWAADkAADoAAAQAAB2AADUCzHTCzGhCzFVCzEXCzDZCzCnCzBjCzAbCy_lCy-pAABeAAD4AAD0AADyAAAwAADwAAAcAAD2AAAiAABIAAASC3cTC01fCz4jCzjhCzWHCzPDAAAwCzRVAACKCzTFAAFsCzVNAAFoAAACCzYVAACKCzaXAABuCzeNCzdDAAH6AABECziFCzhDAABIAABEAAAECzlVAACKCzvNCzoFAABQCzuHCzrDAAAwCztXAABuAAISAAHeCzzHCzyXAABuAAA-Cz3FCz2XAABuAAA-AAHeC0YhC0XVC0CHCz9DAAB2Cz_FAAGcC0BNAAImAAACC0KNC0FDAAH6C0JXC0IlAAB6AAECAABAC0SFC0RXC0ODAABIC0QlAAB6AAECAABAC0WXC0VlAAB6AACyAABAAAA6C0mNC0bFAABQC0lHC0gDC0fVAAB2AAA6C0kXC0jlAAB6AAF-AABAAAFsC00XC0vHC0sDC0rVAAB2AAA6C0ulAAB6AAFqC0zFC0ylAAB6AAFqAAFsAAA-C2NNC12jC1dDC0-hC07VAAHqC09XAAIuAADEC1QVC1BHAAB2C1DFAABQC1PXC1OZC1NbC1MlC1LnC1KpAABeAAB-AAFyAACkAADGAAHUAADEC1clC1TFAABQC1bHC1aXC1ZbC1YnAAAoAACYAADGAADEAAHeAACcC1jHC1ghAAFoC1iFAABQAABIC11VC1mFAABQC10hC1zXC1ybC1xZC1wlC1vnC1upAABeAAB-AADwAACkAAAcAADGAADEAABIAAAiC2MXC2LlC2CHC2BVC18hAAHKC1-DAAB2C2AFAABQAABIAAA6C2KDC2FFAABQC2JhC2IVAAIqAAA6AAFsAAAwAABsAABAC2pHC2ohC2nXC2eDC2TVAAB2C2djC2WFAAFsC2clC2bbC2anAAAoAACYAADGAACcAAA6C2mFC2hjAAFsC2llC2kVAAGiAAA6AABsAAACAADEAABKC3HFC3GhC2_jC2wDC2vXAAGCAADEC2-VC29XC28bC27ZC26lC25nC24pAABeAAB-AADwAACkAAAcAADGAADEAAAiC3FXC3EDC3DlAAGeAABsAAAwAABAAABKC3bDC3ahC3ZVC3YjC3XZC3WnC3VXC3UbC3TlC3SpAABeAAB-AACkAADGAADEAACiAADIAACgAAD8AABKAAACC5WfC4dNC38DC37lC3oHC3jhAAH6C3ljAAAwC3nVAABOAAA6C3qFAABQC3shAAH6C36jC35VC34XC33ZC32bC31nC30pAABeAAC8AAFyAACOAAHUAACIAAHeAAFsAAC6C4IHC4HlC4EhC4BjAAFoC4DVAAHKAAA6C4GFAABQAADUAAC6C4cVC4bjC4MFAABQC4ahC4ZXC4YbC4XZC4WlC4VnC4UpAABeAAC8AADoAAC6AAAQAACOAACIAADUAADWAAB2C5VhC44FC43lC4mHC4jjAAFsC4lVAAGiAAA6C4oDAABIC42VC41jC40bC4zXC4yZC4xnC4wpAABeAAC8AADoAAAQAACIAACOAADWAAB2AAC6C5CHC5BDC5AlC49jAAAwC4_VAABOAAA6AAC6AAACC5UDC5TVC5SjC5RZC5QnC5PXC5ObC5NlC5MpAABeAAC8AAC6AACOAACIAAC4AACMAAC2AABiAAACAAC0AAASC8zHC78DC6tFC58fC5dhAABIC5tNC5gLAAACC5mTC5jjAAAwC5lVAAB2AAA6C5slC5pjAAAwC5rVAABOAAA6AAC6C5vjAAAwC57XC50TC5zVAAB2AAA6C56LC55VC54lAABOAAFqAAA6AAC0AAA-C6sTC6VLC6ANAAACC6GhC6DVAAB2C6FjAAFsAAA6C6UXC6JVAAB2C6TlC6MZAAAQC6SjC6RbC6QnAAAoAACYAABCAAA6AACcAAA-C6rXC6chC6ZjAAFsC6blAAGeAABsC6eVAAB2C6qlC6pNC6iZAAAQC6ojC6nbC6mnAAAoAACYAADGAAA6AABKAACcAADEAAASC7XNC68fC6xjAAAwC67VC60TAAB2C64LC63hAABKAAA2C66lAABOAAC6AAA6C7WTC7FLC7AVAAB2C7EhC7DjAAGqAAA6AAA2C7VXC7IVAAB2C7UhC7TlC7MZAAAQC7SjC7RbC7QnAAAoAACYAADGAAA6AACcAAA2AADEAAASC7xTC7wXC7ffC7cjAAAwC7elAAB6AABMC7hVAAB2C7vlC7uhC7tLC7mZAAAQC7sjC7rbC7qnAAAoAACYAABGAAA6AACsAAA2AABaAABWC77fC76lC71jAAAwC75XC74VAABOAAA6AABAAABaAAASC8qLC8VFC8UTC8TfC8IjC8DNAACgC8FhAAFsC8HXAABuAAA-C8SVC8LNAABiC8NhAAGcC8RXC8QlAAB6AAFqAAA-AAA6AACGAAAyC8hNC8gTC8ffC8cjC8bhAABKAAA2C8ehAABKAAA2AACGAAAyC8pTC8oXC8nfC8mlAAB6AABaAACGAABWAAAyC8yTC8xfC8wXC8vlAAB6AAG8AAHyAACGAAAyC_bDC-GFC-FjC9cTC9bVC86fAACKC88hAAF6C9MLC8_NAAACC9LXC9KbC9JZC9IlC9HnC9GpAABeAAFkAABYAAFqAAAaAABCAAA-C9aNC9ZXC9YbC9XZC9WlC9VnC9UpAABeAAB-AABYAACkAAAaAADGAADEAABKAAAYC-EfC9xLC9wVC9hNAAACC9jhAABIC9vXC9ubC9tZC9slC9rnC9qpAABeAAFkAABYAAFqAAAaAABCAAA-AAAYC-DVC90hAABIC-CNC-BXC-AbC9_ZC9-lC99nC98pAABeAAC8AABYAAC6AAAaAACOAACIAAC0AAAYAAASAABUC-yNC-xhC-wjC-dTC-cVC-NfAACKC-PLAAGKC-bXC-abC-ZZC-YlC-XnC-WpAABeAAB-AABYAACkAAAaAADGAADEAAAYC-vfC-gLAABKC-uVC-tXC-sbC-rZC-qlC-pnC-opAABeAAC8AABYAAC6AAAaAACOAACIAAAYAAASAABUAAA2C_ahC_ZVC_YjC_HTC-4fAACKC_GLC_FZC_EnC_DXC_CbC_BlC_ApAABeAABcAABaAABGAABWAABYAAAaAACsC_XLC_WfC_VZC_UnC_TXC_SbC_RlC_QpAABeAABcAABaAABGAABWAABYAAAaAAASAAA0AABUAAAYAAA2C_jfC_iTC_hjC_gVAACKAAAYAABUAAAyAACGDEOXDB_TC_qfC_plAAB6AADiDB-LDA1NDAMHDABDC_wFAAACC_yVAAB2DAAlC_1hAAHCC__BC_4ZAAAQC_-jC_9bC_8nAAAoAACYAADeAAA6AAA2AACUDALlDAIFDAFjAACaDAHVAABiAAA6DAKhAAHCAABIAADiDAiDDAhlDAQhAAHCDASFAAACDAgBDAfVDAeZDAdbDAcjDAbnDAapAABeAADsAAFyAAFsAADeAAHUAAHeAAA2AADiDA0BDAzVDAyjDAnhAAGIDAxnDAwZDAvbDAulDAtpAABeAADsAADiAADeAAAcAADwAAAwAAAiAACGDBVFDBUhDA7DDA6lAAGeAADiDBDHDBClDA_VAAGiDBBjAAFsAAA6AADiDBTBDBSVDBRjDBQbDBPZDBOlDBNnDBMpAABeAADsAADwAADiAAAcAADeAAAwAAAiAACGAAAWDBpHDBoDDBnlDBmhDBbVAAB2DBlBDBeZAAAQDBkjDBjbDBinAAAoAACYAADeAAA6AABQAAAWAADiAAEEDB9BDB8VDB7DDB6hDB5ZDB4jDB3nDB2bDB1lDB0pAABeAADsAADiAADeAACCAACAAADuAAAWAAEEAAD6AABQAAAUDENfDEMLDDLNDCqDDCPHDCGFAAACDCOlDCJhAABKDCLVAABODCNjAAAwAAA6AADiDCjBDCilDCTFAAACDCVhAABKDChVDCgZDCfbDCejDCdnDCcpAABeAADsAAFyAAFsAADeAAHUAAHeAADiDCpVDCmFAAACDCohAABKAAA2AAAYDC2HDCzFDCylDCvVAAE-DCxjAACgAAA6AADiDC1hAABKAADUDDKBDDJVDC6hAABKDDIFDDHjDDGbDDFZDDElDDDnDDCpAABeAADsAADoAADiAAAQAADeAADWAADUAAB2AAAyDDrFDDqhDDXHDDWlDDRDAABIDDTVAAGiDDVjAAFsAAA6AADiDDZDAABIDDpBDDoVDDnjDDmbDDlZDDklDDjnDDipAABeAADsAADoAADiAAAQAADeAADWAAB2AAAyAAAWDD3HDD2DDD1lDD0hDDxVAABODDzjAAAwAAA6AAAWAADiAADYDELVDEKhDEJBDEIDDEHZDEGjDEFnDEEbDEDlDECpAABeAADsAADiAADeAACCAACAAADuAADYAABQAAAWAAD6AAAIAAASAADq"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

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

theorem checked_035 : witnesses035.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses035.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_033
#print axioms checked_034
#print axioms checked_035

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_036 : witnesses036.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses036.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_036

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04019
