module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1664, 1920, 1984, 2016, 2016, 1792, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 144, 258, 260, 296, 304, 513, 514, 552, 560, 580, 584, 592, 1025, 1026, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[68, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [40, 80, 272, 288, 528, 544, 1040, 1056], [130], [129], [513], [514], [132], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24588, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24980, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065364, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145740, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105748, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3146132, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3149972, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6168, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24682, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105450, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25074, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨28914, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105842, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2107668, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2105536, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨408, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨468, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45196, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨47116, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨170, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨24768, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1065304, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2105510, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24742, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨45222, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2107045, ⟨[(2,6), (3,6), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨42917, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨46757, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨306, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1539, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9222, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨2106528, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨46240, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17418, ⟨[(1,7), (3,7), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8709, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨221349, ⟨[(2,6), (3,6), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114117, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1179986, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1115986, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1196192, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨198144, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨1122816, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨196611, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨393376, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨262424, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065126, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065152, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9554, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1188864, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨204, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨12608, ⟨[(2,8), (4,8), (2,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2106378, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1311040, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1319946, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨28820, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1185088, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨329226, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨221856, ⟨[(2,6), (3,6), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327689, ⟨[(0,7), (3,7), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2171392, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨3276810, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2170885, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49176, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨266264, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344576, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨16905, ⟨[(0,7), (3,7), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨214025, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081664, ⟨[(2,6), (4,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20504, ⟨[(3,7), (4,7), (3,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2129944, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2237440, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨3145834, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨7133184, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4325394, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655378, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199178, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2228234, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨229906, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201234, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393226, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201504, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4899, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2569, ⟨[(0,7), (3,7), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33297, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4625, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5408, ⟨[(1,8), (4,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589841, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4259857, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3082, ⟨[(1,7), (3,7), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33810, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5138, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162697, ⟨[(0,7), (3,7), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4261394, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591378, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2164234, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3232, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17568, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1069376, ⟨[(2,6), (3,6), (2,8), (4,8), (3,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨40980, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12308, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2328, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10252, ⟨[(2,7), (3,7), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2723, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081458, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1071218, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4274, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49450, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨213514, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5258, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4745, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨26900, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9312, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨3145920, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201354, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨227441, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655498, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4260233, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589961, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨34186, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4261770, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (1,9), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨591498, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (1,9), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8803, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1085580, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨199689, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201865, ⟨[(3,5), (4,5), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196777, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨594432, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨592384, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨5243276, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591520, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨606848, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨26918, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨287014, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2107686, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2367782, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2179584, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨330240, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33976, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4261560, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2164384, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨329376, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41408, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4202944, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41176, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10432, ⟨[(2,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4202712, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨336576, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨524440, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4203704, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1320096, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1146897, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1124361, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1130505, ⟨[(2,6), (3,6), (0,7), (3,7), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4203538, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9418, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨2757, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4202516, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310732, ⟨[(2,7), (3,7), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572884, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17093, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1065990, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨336396, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨598548, ⟨[(2,7), (4,7), (0,9), (2,9), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4202610, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065477, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1310826, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572978, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10346, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨336490, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (2,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨598642, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41074, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199877, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1582098, ⟨[(1,7), (4,7), (1,9), (2,9), (2,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1212434, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1191954, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1196042, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1319433, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4203025, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1581585, ⟨[(0,7), (4,7), (0,9), (2,9), (2,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105865, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786456, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526360, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8905, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨2105356, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393324, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨402444, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655476, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨664596, ⟨[(2,7), (4,7), (1,9), (2,9), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179744, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨3270, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17606, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨214213, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1189898, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12402, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199953, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4202816, ⟨[(2,6), (4,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3346, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2833, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114211, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨12480, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1123331, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1126417, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41254, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4202790, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1179654, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨5374240, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4203808, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1147171, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨590115, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1126691, ⟨[(0,7), (1,7), (1,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5308707, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41763, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1581859, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4203299, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1705, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨1581705, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (2,9), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4203401, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41865, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5247116, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨7284, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨283764, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50292, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5236, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196709, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1216672, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1190048, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3276960, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1212600, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5374136, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655520, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1969, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1637, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨197041, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5446, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1130897, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,10), (2,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4933, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4325492, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228332, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2230560, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2236512, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨205408, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨221289, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨230004, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199276, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨213612, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201332, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2380, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨202053, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨660480, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1115744, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨3180, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨595045, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨33908, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1188355, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨5242900, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1064972, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4261492, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329324, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2164332, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨591476, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17516, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨340, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4326929, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394761, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2229769, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656913, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨230417, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201745, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2236422, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨41356, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1066080, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨417798, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨680070, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,10), (4,10)], [130]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Bp2HAwPJAZ0bAGhFACqPAAHNAABmABVpAAUDAALjAAGcAANVAABAAAPZAAAOAARRAAAiAATnAAEqAAH0AAgBAAXTAABIAAZhAABMAAbZAAAOAAdRAAAiAAfnAAEqAAEAAAiZAAAOAAkRAAAiABOLAA5jAAoVAABkAAqnAAEqAAsdAAAAAAurAAAGAA4TAAxtAAE8AAzlAABaAA1XAADOAA3fAADIAACUAAA-ABLVAA8rAAAGAA-dAAAAABKhABBnAAEqABDtAAEsABFlAAEuABHXAADCABJfAADIAACUAABYABNnAAEqAAH0ABQnAAEqABUTABThAABWAAGkAACmABXRAAAiABZZAAAOACLVABcDAABAABuLABrTABgBAABIABohABjnAAEGABlrAABCABnlAAEcAABsABqfAADIAACKABtdAAAAAADGACABABxTAABIAB7hAB6jAB1nAACwAB3rAAB-AB5dAAAAAADGAAF8AB_jAB-nAAEqAAEAAACkACKhACJTACEnAAEqACGrAAB6ACIlAAFGAABsAACmAAGQACpjACUDACPnAACYACRrAACcACTdAAAAAADGACiBACdhACYTAABIACanAACwACcdAAAAAADGACfTAABIAChdAAAAAADGACoLAClnAAEqACndAAAAAADGAACuAAByADcDACtVAABAADFLACwNAAAeADApACzjAAGcAC5BAC2TAABIAC4hAABMAABUAC7RAAA8AC9ZAADKAC_nAAFAAAH0ADCRAAA8ADErAAFyAADkADLjADIpAAGcADKdAAAAAADEADZpADSTADPBAABIADRXAADOAADCADYhADVBAABMADXXAADOAADCAABUADbdAAAAAABSAEYBADfTAABIAEPhADipAABMAEMNADxLADmVAADiADorAAB-ADqRAAIOADsjAAHCADuZAADKADwnAACwAAH0ADzRAAIOAEJjAEGVAD3rAAB-AD5ZAADKAD7nAACwAD9dAAAAAD_XAADOAEBfAADIAEDlAAB4AEFtAACyAACUAEIZAADKAACuAELrAAB-AAHIAEOrAAB-AADkAERdAAAAAETXAADOAEXlAEWnAAFsAAECAACEAFYpAEbdAAAAAFNLAEoNAEfjAAF8AEhRAAIOAEjVAADiAEnTAEmhAABWAABYAAA-AEqrAAAGAEslAAE-AE-TAEvXAADOAExhAABWAEztAAE8AE9jAE2VAABkAE4ZAADKAE6fAADIAE8nAAFAAACUAABYAFMhAFBXAADOAFDtAAE8AFLVAFGZAADKAFInAAFAAFKfAADIAACUAAA-AACEAFPXAADOAFXTAFSlAAE-AFWVAFVjAABkAABaAADCAADQAGELAGBNAFcVAADiAFyjAFfXAADOAFxTAFihAAHkAFkrAAFyAFmZAADKAFotAAE8AFqlAAF0AFsdAAAAAFufAADIAFwnAAF4AACUAAA-AF0XAADOAGATAF3ZAADKAF_hAF6rAAB6AF8lAAFGAF-nAAFIAAH0AABYAAA-AGDdAAAAAABgAGMRAGHXAADMAGJNAAIOAGLdAAAAAABgAGajAGXVAGQZAADKAGUhAGTTAABUAACmAGWnAAF6AAGkAGZZAADKAACuAGghAGdZAADKAGfdAAAAAABSAABYAPHDAJGVAHZPAGmLAAAqAHAjAGxTAGqhAABUAGsBAAA-AGuNAAE4AGwpAABkAABMAGzZAAAOAG1pAABkAG3NAAE4AG5nAACYAG7RAAAiAG_hAG-BAABYAAHaAAEAAHCNAAE4AHOBAHFTAAA-AHJhAHIpAAGUAAF8AHLZAAAOAHNRAAAiAACkAHQZAAAOAHSRAAAiAHYpAHXTAHWhAABWAAHCAAHaAAF8AH7jAHcpAABkAHiTAHfhAABUAHhBAAA-AABMAH4NAHlLAADiAHxhAHoBAABYAHqZAAC4AHsrAABqAHuRAABiAHwdAABGAAFMAHzXAAC0AH1dAABGAH3lAACiAACEAH6dAABGAABgAIvLAH-NAADiAISBAIBTAAA-AIJhAIEpAAGUAIGRAAA8AIIdAABGAABgAILdAABGAINRAAA8AIRpAIQnAAFcAAEIAABgAIURAAA8AIspAIpTAIYhAABWAIaZAAC4AIcfAAC2AIenAAFcAIgXAAC0AIidAABGAIklAABuAImrAABqAIotAAE2AACUAIrZAAC4AAHaAIudAABGAABgAI7pAI4BAIzTAAA-AI1hAAGUAI3lAABuAABaAI6lAABuAABaAJDTAI-BAAA-AJChAJBrAABqAAHIAABMAJFdAABGAABSAKgPAJPNAJKLAAAqAJMRAAAiAJOZAAAOAACuAKDjAJmpAJTLAAAqAJdBAJWTAAH-AJYhAABYAJanAACYAJcZAAAOAAEAAJfZAAAOAJhnAACYAJlTAJkhAABWAAH6AAHSAJ6BAJzTAJqhAABYAJsRAAAiAJuZAAAOAJwnAACYAJyLAAAqAACuAJ1hAABYAJ3nAACYAJ5ZAAAOAAEAAJ8LAAAqAJ-nAACYAKAZAAAOAKCRAAAiAACuAKZBAKQTAKHRAAAiAKJZAAAOAKPpAKMhAABWAKOnAAEqAAH0AAByAKYhAKTRAAAiAKVZAAAOAKXnAACwAAH0AABUAKbZAAAOAKdRAAAiAKfLAAAqAACuANMLALZNAKypAKljAAF8AKrBAKoTAAD2AKqhAAGQAABUAKtRAAA8AKvZAAGGAKxnAAFQAAH0AK-TAK1BAAD2AK9hAK4jAAHkAK6ZAAGGAK8nAAFWAAH0AABMALShALHjALCBAABYALErAAAUALGdAAASAAFMALJZAAGGALLRAAA8ALRnALOBAACwALQdAAASAAFMAAH0ALUdAAASALYjALXrAAAUAAESAABUAMXBAL0TALlhALepAABWALgRAAA8ALijAABYALkZAACsAAByALnRAAA8ALvpALqjAAH-ALsZAACsALunAAFoAAH0ALxZAACsALzdAACGAABgAMIhAL_pAL4jAABYAL6RAAA8AL8ZAAGWAL-nAACwAAH0AMBRAAA8AMDjAABYAMHZAMGlAAB4AABsAAByAMWjAMPpAMMXAAGEAMOlAACiAAEUAMVdAMSRAAA8AMUlAACiAABsAABgAABUAM5jAMypAMvTAMchAABWAMeRAAA8AMgZAAFgAMirAAB8AMknAACYAMmdAAFiAMoXAAGEAMqfAAFeAMslAACiAMutAACWAACUAMxXAAGEAAE6AM4dAM1RAAA8AM3lAACiAABsAABgAM7RAAA8ANFZAM-dAACMANETANDhANCpAABWAABgAAGCAAFCANLpANKTANJhAABWAAHyAAHaAAByAOCjANlTANWBANRhAABYANTpAAH-ANVdAACGAADEANgpANZhAABWANbZAAFgANfRANeXAADMAADCAACuANkhANjdAADaAADEAABMAN7hANoBAABYANwpANvNANsRAABOANuZAAFgAACuAAHSAN6NAN5dAN0ZAACMAN4RAN3XAADMAADCAACuAADEAAHSAOBdAN-pAAFiAOAlAACiAAEcAADEAOmTAONBAOKpAOHhAABWAOJXAACoAADCAOMdAACGAABSAObpAOQhAABWAOaNAOVRAOUlAABcAABaAOZZAOYXAAAQAADCAACuAAHCAOlNAOgZAOfdAACMAABSAOknAOjXAAFuAADCAAHOAAF8APGhAO5pAOuBAOrZAAGWAOtnAACwAAHOAO4NAOzRAOylAABcAABaAO3ZAO2XAAAQAADCAACuAAHSAPFNAO-ZAO9dAACMAABSAPEnAPDRAPClAABcAABaAACuAAHOAAF8AABUATBPARiBAPjTAPYhAPNNAAFwAPRVAPQLAAGwAAAeAPTpAABWAPVRAAAiAPXZAAAOAAHWAPaNAAFwAPcZAAAOAPeRAAAiAPiVAPhLAAGwAAAeAAHWAQ7hAQgNAPnRAAAiAQFpAPyLAPrjAAD-APtZAAAOAPvVAADiAPxnAACwAAH0AP0ZAAAOAP2nAACwAP4rAAAgAP6dAAAsAP8XAAEkAP-fAAEiAQAtAACyAQEVAQDjAABkAAHgAACuAQHZAAAOAQJnAACwAQbVAQMLAADiAQajAQPrAAAgAQRdAAAsAQTXAAD6AQVfAAEiAQXtAACyAQZlAAB4AACUAAGcAQfjAQeLAAD-AACuAAGcAQ6LAQjjAAD-AQ5pAQmZAAAOAQonAACwAQ4VAQrRAAAiAQtfAAEWAQvXAADCAQxdAADEAQzlAAB4AQ1rAABCAQ3tAACyAACUAAH0AAGcAAAeARNNAQ-RAAAiARAZAAAOARKLARDVAADiARJjARGpAAF8ARInAAEqAAEAAABUARMnAAEqAAEAARhLARUVARRZAAAOARTnAAEqAAEAARgjARbpARYZAAAOARanAAEqAAEAARdlAABaARfRAAAiAABsAABUAAAeASONARlRAAAiAR5LARoVAADiARujARrpAAF8ARtdAAAsAAFEARwZAAAOAR4hAR3TAR0dAAAsAR2nAAEqAAH0AAA-AABYAR7ZAAAOASJhASITAR_rAAAgASBdAAAsASDXAAEkASHjASGVAABUAACuAAHgAACmASNpASMnAAEqAAGkAABMATALASvVAScjASTpAABkASVRAAAiASXZAAAOASbTASahAABUAABMAAHaASeZAAAOASuhASrTASinAAEGASkrAABCASmlAAEcASoRAAAiASqpAABWAABsAStRAAAiAAHaAABYAS7jAS2pASzZAAAOAS1RAAAiAAHWAS4RAAAiAS6ZAAAOAAHWAS9ZAAAOAS_RAAAiAAHWAAAeAXXBAUkTATNhATGpAABWATMjATJVAABUATLdAACGAAFEAAGcAUbpAT6VATRjAABkATnRATUXAACoATWlAABcATmLATZNAADiATbZAACsATdfAACqATftAAFmAThdAACGATjnAAFoATlrAAFqAACUAABaATpZAACsATrnAAFoAT5LATudAACGATwfAACqATyXAACoAT0lAAFkAT2rAAFqAT4tAAFmAACUAAHOAT8XAACoAUaNAUPRAUAlAABcAUCdAAAuAUOLAUFfAACKAUHtAAFmAUJZAABoAULjAAF8AUNnAAFoAAH0AADCAUZLAUSZAACsAUUfAACqAUWnAAFoAUYjAAF8AAH0AADCAAF-AUddAACGAUjNAUiLAUhVAADiAAFEAABeAABgAWAhAVbpAU8VAUpjAABkAUrlAAB4AU7LAUuZAAGWAUwdAAE0AUyXAAEyAU0fAAEwAU2tAACyAU4nAACwAU6rAAC6AACUAABaAU-ZAAGWAVYNAVRRAVClAABcAVEdAAAuAVQLAVHXAADMAVJfAACKAVLtAACyAVNjAAF8AVPnAACwAAH0AADEAVXLAVUnAACwAVWjAAF8AAH0AACuAVaXAAEyAAF-AV_jAVsVAVfZAAIaAVpNAVirAACQAVkXAAD6AVmdAACIAVoLAADiAABeAVrrAACQAADkAV-dAV3NAVwZAACMAVyLAAHmAV2RAV1XAADMAADCAACuAV9XAV6RAADMAV8ZAAAQAAHWAAF-AAFEAAGcAXIdAWDZAACMAWtLAWaNAWPRAWIpAAAuAWKXAADMAWOnAWNlAABcAAEUAAEAAWRVAADiAWZjAWYnAWVXAAFuAWXlAAFsAAEUAAEAAABUAWsnAWhRAWeXAADMAWglAABcAAEUAWrVAWopAWlXAAFuAWnlAAFsAAEUAWqfAACAAACKAAHWAAEAAW_VAW2jAW1nAWylAAFsAW0XAAFuAAEUAAEAAW-nAW9pAW8RAW7lAABcAABaAACkAAGcAAEAAXHjAXGNAXFRAXEXAADMAADCAACuAAAeAABUAXOVAXNnAXMlAAFsAACEAAEIAXWLAXVNAXUlAXTnAAFsAAEIAACEAAGAAADEAY9NAYWpAX1RAXmLAXdVAADiAXfjAAF8AXhZAABoAXlTAXkhAABWAABYAAA-AXolAABcAXqdAAAuAXwTAXvjAXuVAABkAADEAABaAX0VAXzjAABkAABaAAA-AX_LAX4VAADiAX-TAX7hAABWAX9jAAF8AABYAAA-AYLTAYChAABWAYKjAYFVAABkAYJZAYIXAAAQAADCAACuAABYAYVVAYOjAABkAYUhAYTXAYSZAAAQAACmAADQAABYAAA-AYgLAYZVAADiAYfTAYehAYdjAAHkAAGcAABMAAA-AY8jAY7dAY6hAYzTAYmZAACMAYorAAB6AYwXAYrlAACEAYtRAADMAYvVAABUAACuAYyVAABUAADCAY1ZAACMAY5RAY4XAADMAADQAACmAABMAABeAAGcAZbpAZOVAZBjAABkAZNLAZGTAZFhAABWAABYAZMXAZJZAAAQAZLRAADMAAHaAAE6AAAeAZaTAZRhAABWAZZLAZYXAZVZAAAQAZXRAADMAAHWAAF-AAAeAAA-AZzLAZydAZnRAZgXAADMAZmhAZlTAZkrAAB6AADkAAE6AABMAZpZAACMAZxVAZwTAZvhAZurAAB6AADkAABMAAHaAAHWAABgAAAeAfSPAcBDAbWVAZ5LAAAqAarjAaOhAZ9TAABUAZ_BAABYAaBZAAAOAaDRAAAiAaHpAaGFAAGcAABIAaNNAaKnAACYAaMFAABmAABIAABoAaQZAAAOAaepAaTFAAGcAaVRAAAiAaXnAACYAadTAaaBAAA-AacrAAB8AAB-AAEAAaqTAahBAAA-AajRAAAiAalnAACYAapNAaoFAABmAABMAABoAABWAatRAAAiAavZAAAOAbVNAbGTAa9hAa0BAAA-Aa2nAAC-Aa4dAABGAa6rAADAAa8XAAC0AAHgAa_FAABmAbBBAAA-AbFrAbEpAADkAABMAAB-AbUhAbJFAABmAbTBAbMnAACwAbOdAABGAbQrAAC6AbSXAAC0AAHgAABIAACkAABoAb4jAbZLAAAqAbhpAbcFAAGcAbeRAAAiAbgZAAAOAACuAbxhAboTAblZAAAOAbnRAAAiAACuAbqRAAAiAbsnAACYAbwNAbvZAAAOAACuAADiAb3TAb0RAAAiAb2ZAAAOAACuAABWAcApAb7RAAAiAb9ZAAAOAb_LAAAqAACuAABkAcrFAcYpAcFNAABmAcTBAcIhAABMAcOTAcLZAAAOAcNRAAAiAABoAcQZAAAOAcSRAAAiAABoAcVRAAAiAcXZAAAOAABoAcaNAABmAccRAAAiAcgLAcfZAAAOAABoAckBAcjZAAAOAABoAcqTAcphAcoZAAAOAABoAAGQAAD2AeTBAdYhAdXVAc8jAcxLAAD-AczTAABUAc1RAAAiAc3ZAAAOAc5nAACwAc7fAAIYAAGYAdITAc_LAAGwAdBRAAAiAdDdAACGAdFZAAAOAdHlAAB4AAEMAdKRAAAiAdULAdNnAACwAdPdAADEAdRZAAAOAdTrAAC6AAIcAdWrAAC6AAIcAABAAdwTAdbZAAAOAddRAAAiAdhLAdgVAAGwAABAAdvVAduNAdpjAdmdAACGAdoXAACoAAEKAdrdAACGAdtXAACoAAEKAAAeAABAAeGLAd5jAd4pAd1ZAAAOAd3nAAEqAAEAAABWAeFVAd8dAADEAeElAd_RAAAiAeBZAAAOAeDnAAEqAAEAAACEAABAAeIRAAAiAeSNAeRrAeMZAAAOAeQVAePnAAEqAAEAAABAAAB6AAAeAexLAemjAefpAeYRAAAiAeeVAebZAAAOAedNAAF8AABoAABAAelVAekTAejhAABUAABMAABIAABAAewVAevhAeuTAerdAADEAetlAAEcAAIiAABIAABYAABAAezRAAAiAfRTAfKhAe3ZAAAOAfJNAfCdAe7rAAESAfBVAe-nAAEIAfAjAABUAAIcAABAAfIVAfHXAfGlAAEUAAEMAAEKAABAAAAeAfQpAfPNAfOrAADkAAB-AAAeAABMAABIAtWNAmpLAiiFAgTpAfYDAAAeAf8VAfbdAAICAfxhAfeBAABMAfgjAAF8AfiXAAH4AfklAAE-AfmTAAH2AfofAAH8AfqZAAHAAfsnAAFAAfurAAAGAfwtAAIAAACUAfzRAAIOAf5TAf2jAAF8Af4BAAHSAABYAf7nAAFAAAEIAf-jAAF8AgMBAgBhAABMAgLTAgERAAIOAgGdAACGAgIZAACsAgKnAAFAAAH0AABUAgORAAIOAgQnAAFAAgSrAAAGAACQAhtVAhETAgthAgYjAABUAgaDAAAeAgcBAAHSAgeXAAH4AggdAAIMAgiZAAHAAgklAAIGAgmfAAH8AgonAAIKAgqrAAIIAgstAAIEAACUAgvDAAAeAgxBAAHSAgzZAAHAAhDjAg2XAAH4Ag4fAAH8Ag6lAAF0Ag8dAAIMAg-nAAF4AhArAAHeAhCtAAHcAACUAABYAhGDAAAeAhshAhJZAAHAAhbjAhMBAAHCAhOXAAH4AhQfAAH8AhSlAAF0AhUdAAIMAhWnAAF4AhYrAAHeAhatAAHcAACUAhrBAheXAAH4AhgfAAH8AhilAAB4AhkdAAIMAhmnAACwAhorAAC6AhqtAACyAACUAAH-AABWAihjAiKhAiFTAhyDAAAeAh0BAAHCAh2XAAHqAh4ZAAHuAh6dAAHsAh8lAAF0Ah-fAAHoAiAnAAF4AiCrAAHeAiEtAAHcAACUAiHDAAAeAiJBAAHCAAA-AigTAiNDAAAeAifBAiQXAACoAiSZAACsAiUfAACqAiWlAAF0AiYdAACGAianAAF4AicrAAHeAietAAHcAACUAAGUAABWAABkAkyDAjRpAimjAAF8AioRAAA8AjCVAivhAisTAAH2AiuBAAGQAABIAixdAABGAi_TAi0fAAC2Ai2XAAC0Ai4ZAAC4Ai6lAAFOAi8rAACSAi-BAAA-AAB-AjBnAAFQAAEIAjOBAjFhAAGQAjNTAjIZAACsAjKfAACqAjMnAAFQAAH0AABUAjQrAACSAACQAkXTAj-hAjpVAjWBAAA-AjYjAABUAjaXAAC0AjcdAABGAjeZAAC4AjglAAB0AjifAAC2AjknAAC-AjmrAADAAjotAAC8AACUAj9jAjsBAABYAjuXAACaAjwdAADaAjyZAACgAj0lAACiAj2fAACeAj4nAACYAj6rAACcAj8tAACWAACUAABkAkWBAkBVAAA-AkVjAkERAAA8AkGZAACsAkIfAACqAkKnAACYAkMXAACoAkOdAACGAkQlAACiAkSrAACcAkUtAACWAACUAABkAABMAkxhAkwBAkbjAABYAkvVAkeRAAA8AkgZAAC4AkifAAC2AkknAACwAkmXAAC0AkodAABGAkqlAAB4AksrAAC6AkutAACyAACUAABkAABIAABWAmIBAlThAlMjAlLVAk4TAABUAk6ZAAIaAk8pAAF8Ak-XAAD6AlAfAAIYAlClAAB4AlEdAACIAlGnAACwAlIrAAC6AlKtAACyAACUAABAAlQdAlPpAAE0AAGcAlSlAAB4AAIiAl3TAlqjAlpVAlYZAACsAlaXAACoAlcpAAF8AlefAACqAlglAAISAlidAACGAlknAAIWAlmrAAIUAlotAAIQAACUAABAAlsdAACGAluXAACoAl2VAl1lAlyZAACCAl0nAAFsAAIkAAIiAABAAl_dAl-pAl7RAAAuAl9VAAIgAABAAABWAmDjAmCpAAF8AABWAmHlAmGnAAFsAAEIAACEAmcpAmRRAmMjAAF8AmOdAAAuAmQlAABcAAIiAmTjAAF8AmbVAmWdAAIgAmahAmZTAAH2AABIAABYAABAAmoTAmnhAmmjAmjZAmiVAABUAABAAmlVAABUAABAAAGcAABMAABIArvVAoQDAnvjAnIhAmvTAABUAmxBAABYAm1pAm0FAAGcAABIAm3XAAC0Am5ZAAC4Am7dAABGAnHFAm-lAACiAnAfAAC2AnCnAACYAnErAACcAnGtAACWAACUAABIAnYpAnLRAABOAnNdAABGAnVTAnQBAAA-AnSrAAB8AnUFAAGcAAB-AnXrAAB8AAB6AnuTAnbBAAA-AndXAAC0AnfZAAC4AnhfAAC2AnjlAACiAntFAnmdAABGAnonAACYAnqrAACcAnstAACWAACUAABMAABWAoNpAnydAABGAoChAn5TAn2BAAA-An4lAAB0AABaAoBlAn8RAABcAn-BAAB4AoAFAAE-AABIAABaAoMTAoFXAAC0AoJFAoIlAAE-AABaAoLBAAA-AABKAAB2AoPXAAC0AAHGAqaFApLpAo0BAoVhAABMAotTAoYRAAIOAoadAACGAoqjAodnAAFAAoflAAE-AohrAAAGAojtAAIAAolXAACoAonZAACsAopfAACqAACUAoslAAE-AABaAovRAAIOAoxnAAFAAozdAAICAAEIAo2RAAIOAo4nAAFAApATAo_hAo8dAAICAo-jAABUAAHOAAGkApKhApJZApEdAACMApGlAACCApIXAAAQAADQAACmAAGkAqFjAp0BAphTApQhAABUApSXAACoApUZAACsApWfAACqApYlAAISApadAACGApcnAAIWAperAAIUApgtAAIQAACUApzhApkXAAD6ApmZAAIaApofAAIYApqlAAB4ApsdAACIApunAACwApwrAAC6ApytAACyAACUAABWAp2RAAIOAp-TAp5hAABUAp9ZAp8nAAH0AAGkAAGmAqEhAqDZAqCnAAH0AAGsAACmAABWAqHRAAIOAqRBAqMTAqLXAACoAAHGAqQhAqPlAAB4AABaAABWAqZTAqYhAqXXAqWnAAECAAHOAAHGAABYAAH-ArIBAq5jAqihAqfTAABUAqhdAACIAAAyAquTAqrRAqmZAACsAqoXAACoAqqdAACGAAAyAqtdAACGAAAyAq4dAqxZAACMAq1RAq0fAACAAAA0Aq3fAACAAAA0AAAyArHdArGrAq9hAAC6Aq_TAACGArFpArCRAAAuArEZAACMAACkAABWAAAwAAAyAraRArVjArUdArNZAACMArTTArQhAABUArSfAACAAAA0AABIAAAyArZpArYdAAAuAAAyAAGcArmjArlTArehAABUArkdArhZAACMArjfAACAAAA0AAAyAABIArudArtrArsTArrhAAESAABYAABIAAAwAAAyAstjAsKDAr3pAr0RAABOAr2rAAB8AABCAsBhAr8TAr7XAACaAADCAr-BAABYAsAlAACiAAEuAsJTAsIXAsFRAADMAsHZAAAQAACuAADCAABWAssFAsNRAAIOAsfBAsWhAsRpAABMAsVZAsUlAAB4AAEuAACuAsaTAsZZAACsAACuAserAsdpAAAGAABWAABCAsrTAskpAsjdAAICAADEAsqhAspZAsoXAAAQAADCAACuAAGUAAA-AABAAtVpAs-FAsxRAAIOAs3hAs0BAABMAs2rAAAGAABCAs9TAs8ZAs7dAACMAADEAACuAABUAtCRAtBdAAAuAADEAtUDAtNTAtMZAtHBAACsAtLrAtKdAACMAADEAABCAACuAtThAtSBAtRrAAC6AABCAABIAABUAABAAABkAumDAuPjAt4VAtpTAtchAABUAteBAAA-AtipAthdAABGAAAsAtmRAtlXAAC0AAEkAtoZAAC4AABoAttpAtsdAABGAAAsAt3hAtwBAABYAt0RAtzXAAC0AAEkAt2ZAAC4AABoAABWAt8pAt7rAAB8AAAgAuOLAt_RAAA8AuNZAuGTAuDhAACgAuFdAACMAAAsAuMhAuJBAABYAuLdAACMAAAsAABWAABoAADiAubVAuURAuTXAAC0AAEkAuYpAuXdAABGAAAsAuadAABGAAAsAulLAueRAAA8AukpAujZAuidAACMAAAsAABoAABkAADiAviLAvTpAu8FAuzBAushAABMAuwTAuvdAACGAAAsAuydAAICAAAsAu3RAu2XAADMAAEkAu7ZAu6dAACMAAAsAABoAvKBAvBhAvAdAAE0AAAsAvFTAvEXAACoAAEkAvJdAvIZAACMAAGSAAAsAvORAvNXAADMAAEkAvSZAvRdAACMAAAsAABoAvdRAvYBAvXXAADMAAEkAvcdAvbXAADMAAEkAAAsAvhZAvgdAACMAAAsAABoAwOFAvzpAvuBAvnhAABMAvrTAvqdAACGAAAsAvtrAAAGAAAgAvyTAvxrAAAGAAAgAAD2AwNjAwMVAwBBAv8TAv5hAABUAv7ZAACsAAGSAwAhAv_ZAAIaAAGSAABWAwFRAwEXAADMAAEkAwLTAwKZAwJhAABUAAGQAABoAAD2AADiAAF8AAAeBLDDA48FAzJbAwUVAABAAxgLAwXNAAAeAw_pAwajAAGcAwgBAwdTAABIAwfhAABMAABUAwwTAwjhAABWAwlPAAAqAwndAAAAAwprAAAGAwrXAADOAwvRAwufAAGYAAIYAAGIAw-hAwzPAAAqAw1dAAAAAw3rAAAGAw5XAADOAw9RAw8fAAGYAACqAAGOAABUAxBPAAAqAxFBAxErAAFyAADkAxJRAxIrAAFyAADkAxXhAxOTAxNrAAB6AADkAxSjAxRrAACcAADkAxWZAxVXAADOAAGOAAByAxbjAxadAAAAAABgAxfTAxedAAAAAABgAABUAyMjAxjpAAGcAx5PAxmNAABmAxyTAxthAxqBAABIAxsdAAAAAAIgAxvBAABIAxxdAAAAAAIgAx4hAx1BAABYAx3dAAAAAAIgAAH2AyDTAyAhAx9rAAB6Ax_dAAAAAADEAyCdAAAAAADEAyJhAyGrAACcAyIdAAAAAADEAyLdAAAAAADEAykPAyPNAABmAyjpAyWBAyTTAABIAyVhAABMAABUAyeTAyZhAABWAydZAycfAAAmAAIYAAIaAyiZAyhfAAAmAACqAACsAAF8Ay6pAyrBAyoTAABIAyqhAABMAABUAyzTAyuhAABWAyyRAyxdAAAAAADEAAHUAy5hAy4RAy3dAAAAAADEAAHQAABUAy-TAy9dAAAAAABSAzIhAzDBAzCrAAB-AAHIAzHRAzGdAAAAAABSAAHQAABUA1ZpAz8NAzNLAAAeAzPPAABmAzjVAzSjAAGcAzUdAABGAzYTAzXlAAE-AABaAzihAzbBAABMAzfRAzelAABsAABaAzhXAAC0AAGOAAB2AzljAAGcAzxhAzoBAABMAzsTAzrrAAAGAABCAzwRAzvlAABsAABaAAHQAz7TAz2BAz1dAACGAADEAz6RAz5lAABsAABaAAHUAABUA04PAz_jAAGcA0lVA0YTA0LhA0EBAAA-A0GdAABGA0ILAAAqA0KrAAAGAAHiA0NdAABGA0PBAAA-A0RZAADcA0TLAAAqA0XRA0WXAAC0AADoAABoA0adAABGA0ghA0dBAABMA0fZAADcAACsA0iZAADcA0kLAAAqAAHkA0tBA0ohAABMA0sTA0rLAAAqAADiAABUA0xTA0wLAAAqAADiA03hA02tA01ZAAG4AACsAAFmAABUA06jAAGcA0-VA09dAABGAAAsA1YLA1HBA1ChAABMA1GTA1FdAACGAAAsAABUA1RTA1MhA1LrAAAGAAAgA1QZA1PrAAAGAAAgAAGSA1XhA1WZA1VrAAAGAAAgAACsAABUAADiA2vNA2SVA13TA1mhA1fLAAAeA1hjAABUA1jPAABmA1lXAAC0AAHGA1oBAAA-A1qPAABmA1sLAAAeA1yjA1xZA1wnAAH0AACwAAGWA12RA11XAAC0AAHGAAHUA2RhA2CBA17jAABYA19PAABmA1_LAAAeA2BXAAC0AAHGA2ELAAAeA2GPAABmA2OjA2JXAAC0A2NZA2MRAAHWAAGOAACsA2QXAAC0AAHGAABWA2ujA2VLAAAeA2XPAABmA2jhA2cTA2bXAACaAADCA2eBAABYA2iRA2hXAAHwAADCAAHQA2tTA2oBA2nXAACoAADCA2sZA2rlAACiAAEuAAGWAABWAABkA3nPA3WVA3BTA24hA21jAABUA23LAAAqAAF8A26BAAA-A28LAAAqA3AjA2_ZAADcAAGWAAF8A3VhA3IBA3FjAABYA3HLAAAqAAF8A3KLAAAqA3QRA3PjA3OZAADcAACsAAF8A3UjA3TZAADcAABoAAF8AABWA3mjA3hhA3aBAABYA3eTA3dLAAAqAADiA3gLAAAqAADiA3lTA3kLAAAqAADiAABWAABkA4djA4ChA3vTA3sVAABUA3udAADaAAAsA3xBAABYA31RA30rAACcAAAgA4BZA36VA35XAAC0AAEkA4ALA3_fA3-rAACcAAAgAACKAADiAABoA4cTA4PBA4GVAAA-A4OLA4LRA4KdAACGAAAsA4NdAACGAAAsAADiA4TRA4SrAACcAAAgA4bdA4aZA4XVAABGA4ZrAACcAAAgAABoAAAsAABWA47LA4wRA4lTA4kVA4jdAABGAAAsAABkA4vhA4qBA4prAAC6AAAgA4uVA4tdAABGAAAsAABkAABWA46VA41TA40dAABGAAAsA45hA44dAABGAAAsAABWAABkAAF8BEAbA-1NA7SPA5BLAAAqA53BA5ETAAFwA5GVAAE4A5shA5jpA5cRA5LjAABYA5NdAAAsA5PrAAAgA5RtAADsA5TZAABoA5VXAAEkA5XfAACKA5ZlAABsA5bnAADuAACUA5ejAABYA5grAAAgA5iXAAEkAAHgA5nRA5mtAADsAAIAA5pjAABYA5rZAAGSAACuA52jA5zpA5wrAAAgA5ydAAAsAAESA51nAADqAAFAAABUA55VAAE4A6ppA6UjA59rAAAgA5_dAAAsA6JRA6GTA6DhAABWA6FtAAEgAACyA6IZAABoAACsA6RTA6MhAABWA6OXAAEkA6QZAAGSAACuA6TXAAEkAAGOA6eRA6bTA6YhAABWA6aZAABoAAIaA6dZAABoAACsA6kTA6hhAABWA6jZAAGSAACuA6ohA6nZAAGSAACsAABUA7RhA7GTA65jA6uZAADmA6wdAAAsA6yXAACaA60rAAAgA64RA63tAAEgAAIAAACuA7DRA68ZAABoA7CnA6_dAAAsA7BtAAEgAAIAAAFAA7FZAAGSAACuA7KRA7JtAAEgAAIAA7OjA7NZAAGSAACsA7QZAAGSAACsAABMA9EpA7zLA7WjAAF8A7eBA7ZTAAD2A7bhAAGQA7dVAADiAABUA7gVAADiA7qTA7jhAABWA7nRA7mZAABoAAIaA7pXAAFSAAGIA7yhA7vRA7uZAABoAACsA7xXAAFSAAGOAABUA8NjA72VAABkA8CTA75hAABWA77BAAH-A7_RA7-dAAFiAADEA8BXAAGEAADCA8KhA8FBAABYA8JRA8IZAABoAACsAAHQA8MdAAFiAADEA8lVA8WBA8RTAAA-A8ThAAGUA8VlAABuAABaA8ghA8ZTAABWA8dRA8clAABsAABaA8fXAAC0AAGOA8kRA8jlAABsAABaAAHUA81TA8ohAABWA8wBA8tRA8slAABsAABaA8vXAACoAADCA80RA8zZAABoAAIaAAHUA9DhA8-BA87RA86lAABsAABaA89XAAEyAADCA9CRA9BZAABoAACsAAHQAABUA9oLA9VBA9ITAAD2A9KrAAAUA9ShA9RRA9OVAADiA9QZAABoAAAMAAAKA9UdAAASAAESA9nhA9gTA9ZrAAAUA9bVAADiA9fRA9eZAABoAAAMAAAKA9irAAAUA9mRA9lZAABoAAAMAAAKAABMA-ejA9_VA90BA9trAABqA9vTAAA-A9xhAABYA9zdAABGAAESA9-hA93TAABUA95rAABqA99ZA98RAABoAAAKAAAMAABMA-NhA-GTA-DrAAB6A-FXAACaAADCA-IBAABYA-MRA-LZAABoAACsAAHQA-XTA-WBA-RrAACcA-VRA-UXAACoAADCAAAKAABMA-dBA-cnA-brAACcAAEaAAEGAABMA-iVA-hrAABqAAHIA-qBA-prA-mTAAFqA-ohAAC6AABUAAHIA-0hA-vTA-urAAB6AAHIA-zRA-yZAABoAACsAAHQAABMBAjVA_mBA-5TAAA-A_HjA-8pAABkA_EPA-_hAABYA_BLAAAqA_DnAADqAAFAA_GrAABqAADkA_ZLA_KPAAAqA_UpA_NhAAGUA_TRA_QdAABGA_SlAABuAACEAAAkA_YRA_XdAABGAABgAAAkA_lpA_chAAGUA_knA_flAABuA_jRA_idAABGAACEAAIOAAF4AAF8BAIpA_pjAABkA_5LA_sPAAAqA_0TA_vhAABWA_zRA_ytAAGgAACyAAAkA_4RA_3dAABGAAFCAAAkBAHhA_8TAABWBACPBABRBAAZAADcAACsAAIOBAGRBAFXAAC0AAE6AAAkAAHCBAYPBALLAAAqBAXjBAWhBAPTAABUBAVRBASrAABqBAUZAADcAACsAAIOAABMAAF8BAiRBAhhBAeTBAdrAABqAADkBAgdAABGAABgAABMAAAkBCvLBBcBBBJpBA0jBApTAAH-BArhAABYBAtPAAAqBAzRBAwdAAFiBAyrAAB8AAESAAAkBBATBA3hAABWBA_RBA6PAAAqBA8ZAACmBA-nAAGsAAH0AAIOBBIhBBHRBBEnAAGkBBGZAAGmAAH0AAIOAABUBBLPAAAqBBbRBBQTBBPrAAFqAADkBBUhBBTrAAC6AADkBBadBBZjBBYrAACcAADkAABUAABgAAAkBCAjBBvpBBgPAAAqBBqTBBjhAABWBBpRBBmrAAB8BBotAAGeAACyAAAkBBuRBBtdAAFiAAFCAAAkBBxPAAAqBB_RBB4TBB3hBB2rAAB6AADkAABMBB-dBB9hBB8rAACcAADkAABMAABgAAAkBCghBCNTBCEpAABWBCMRBCLnBCIPAAAqBCKrAAB6AADkAAFAAAIOBCfRBCQPAAAqBCYpBCXZBCWdBCVfAADYAACqAAFCAACsBCedBCdnBCcfAADYAACqAAFAAABgAAIOBCuTBCtpBCsRBClPAAAqBCrZBCqdBCpfAADYAAIYAAGCAAIaAAIOAABMAABUBDhjBDMpBDBTBC0hAABWBC2BAAH-BDAZBC5dAAFiBC_PBC-fBC9nAADqAACwAAG-AADEAAHABDLBBDEhAABYBDIPBDHnAADqAAIKBDKdAAFiAADEAAHSBDcTBDRhBDQdAADaAAIgBDbBBDYPBDXRBDWZAADeAAHAAAIOBDadAACGAABgAABMBDghBDfBAABYAAHSAAH2BD5BBD4pBDtTBDmhAABWBDqPBDpZAADeAAHABDsXAACoAADCBD3hBD0PBDzZBDynAADuAAF4AAHABD2XAAEyAADCAABUAAF8BD_hBD-TBD9pAABWAAF8AAHSAAHCBHyBBFlPBEuhBEFjAABYBEjVBEITAAA-BEKLAAAqBEeNBEVpBEOdAABGBESRBERfAACKAADIBEUXAAC0AADgBEdtBEYRAADsBEaXAAC0BEcrAAC6AAAcAAE8BEiRBEhtAADsAAE8AAIOBElLAAAqBEtNBEspBEpdAABgBErrAAC6AACQAABkAADiBFKTBExVAAA-BEzLAAAqBFJNBFEjBFBpBE4dAABgBE6rAAB8BE-RBE9ZAADeAADKBFAXAACoAAAcBFDZAADeAADKBFIpBFHZAADeAADKAABkAADiBFYjBFNLAAAqBFRVBFQnAADqAAFIBFXNBFWpBFVrAAB8AAB6AABWAADiBFkVBFbLAAAqBFjNBFipBFfdAABGBFhrAADkAAB6AABWAAHkAABUBHDNBGepBF3hBFqjAABYBFsLAAGQBF0VBFvdAABGBFzRBFylAABsAABaAAACBF2dAAE0AADEBGRTBF6VAAA-BGELBF9jAAF8BGBRBGAZAACmAADKBGDrAACSAAAIBGIjBGHdAACGAADEBGORBGNZBGMdAACGAADEAADKBGQdAACGAAACBGXdBGUjAAFiBGWVAABGAABUBGdrBGajAAB8BGcLAACSAAB2AAB6BGyjBGhhAABYBGxTBGkVAAA-BGuRBGpLBGoZAACmAADKBGtZBGsXAACoAADCAADKBGwdAACGAAACAABWBHCVBG1TAAA-BHBhBG-LBG7RBG6ZAACuAADKBG9dAABGAAACBHArAAC6AAHIAABWAABkBHxRBHeLBHRhBHIjAABYBHQdBHLTAACGBHNpAAE0BHPVAABGAABkAAAsBHVTBHUZAACmAADKBHddBHcrBHZjAACcBHbVAABGAABUAAAgAAAsBHwVBHnjBHihAABYBHkTAAA-BHmdAABGAAAsBHpTAAA-BHvhBHupBHtdAABGAAAsAAF8AAHkAADiAAAkBLCTBJvhBIcPBIJVBH4jAABUBH6LAAAqBIENBH9dAABGBH_XAAC0BIDRBICZAADcAADKAADgBIIRBIHnAAD0AAF4AAIOBITjBIMLAAAqBISNBIPdAADaBIRZAADmAADKAADiBIZNBIYpBIXrAADkAACQAABkBIbLAAAqAADiBJSNBIrjBIgdAADaBIiVAABUBIqLBIlpAAF8BIpRBIoZAACkAABwAAACAADEBI_VBI2pBIvdAABGBI1RBIylAABsBI0LAAH2AABaAAACBI4dAABGBI-RBI9ZBI8LAACuAABSAABwAAACBJFLBJEpBJDrAACSAACQAABkBJRpBJMRBJLZBJKnAAEAAAF6AADKBJQrBJPdAAESAAACAAAIAABkBJuRBJbjBJWVAABUBJaLBJZdAADaAAAsAADiBJnLBJgVBJfdAABGAAAsBJmZBJldBJkrAAESAAAgAAAsAADKBJtVBJspBJrdAABGAAAsAAF8AADiAAAkBLBpBKcNBJ3jBJ0LAAF8BJ2rAAB8AAB-BKNVBKAPBJ7LAAAqBJ9dAABGBJ_rAADkAAB-BKILBKDdAABGBKHRBKGZAACuAABwAAACBKMRBKLdAABGAABKAAHUBKRLBKQrAACSAAB-BKVPBKUrAADkAAB-BKbRBKaZBKZdAADGAABKAADKAAHUBKsPBKljBKgLAAAqBKkVBKjrAAB8AAB-AADiBKpVBKoLAAAqAAHCBKrLAAAqAADiBLARBKxjBKwrAAB8AAAgBK_LBK2VBK1ZAACuAADKBK-ZBK9rBK8dBK7fAADYAADIAAAsAAAgAADKAAHCAAAkAABMAABIBeNFBSkbBOXBBLITAABIBMWhBLLpAABMBLtNBLOPAABmBLcLBLRjAAHCBLTVAADiBLVrAAB-BLXXAADOBLbZBLaRAABoAAGMAAC4BLqjBLlVBLgrAAB-BLkRBLjZAABoAADWAAA8BLpRBLoXAADOAADCAAA8BLsrAAB-AAHIBMLjBL8VBL5PBLyLAAD-BL0rAAB-BL4RBL3fAAIeAADSAAA8BL7rAAB-AADkBMCLBL_PAAD-BMBrAAB-AADkBMIPBMHRBMGfAAIeAAC2AAA8BMKdAAAAAABgBMVLBMOrAAB-BMURBMTPBMSfAAIeAAFeAADkAABOAAF8BNkVBM5jBMoLBMbNAADiBMjPBMepAABkBMgrAABCBMidAAAAAAESBMlpAABkBMndAAAAAABgBMqpAABkBM0NBMtPAABmBMvXAADOBMzZBMyRAABoAAA8AADWBM2dAAAABM4rAACQAAESBNLLBM8NAADiBNCpBM_dAAAABNBrAAAGAAESBNEdAAAABNKPBNJfBNIZAAAmAACgAACeAABgBNVPBNONAABmBNUpBNTZBNSfAAAmAACeAACgAAF8BNdpBNcZBNZdAAAABNblAAE-AABaAACgBNjNBNiZBNhRAABoAAA8AACgAAF8BOAPBNnNAABmBN3pBN2jBNxLBNsXAADOBNudAAAABNwlAABaAACEBN1ZBN0fAAAmAAC2AAC4AABUBN_jBN-LBN9RBN8nAAHOAAC-AABQAAH2AABUBOSLBORjBOINBOFrAAFyBOHdAAAAAAESBOOpBOLdAAAABONrAAAGAAESBOQdAAAAAABgAABUBOWjBOVdAAAAAADEAABUBQtVBPkLBObNAADiBO3jBOepAABkBO0PBOnhBOiTAABUBOmZBOlfAAAmAACqAACsBOzfBOqZAAAmBOsrAABCBOudAAAABOyTBOxRAAIeAADGAACsAAEwBO2rAACQAADkBPNpBPMhBO7TAABWBPBPBPAZBO_fAAAmAACqAACsBPDdAAAABPFrAAAGBPHXAADOBPLRBPKZAACuAACsAAGOAABYBPjhBPaTBPXPBPSrAABCBPWRBPVnAAEGAACYAABOBPZrAAB6AADkBPiRBPfPBPefAAIeAACqBPhZAACuAACsAABOAABYBQEjBPnpAABkBP3NBPqPAABmBPyhBPtTAABUBPxZBPwXAADOAADQAACsBP2RBP1ZAABoAADWAAA8BQDhBP6TAABUBQCZBQBfBP-XAAAoBQAPAAAmAADQAACqAACsAAGQBQepBQRPBQINAABmBQQhBQLTAABWBQPZBQOfAAAmAACqAACsAABYBQdhBQUTAABWBQcRBQbZBQYNAABoBQaXAADOAADQAACsAAA8AABYBQsNBQhPAABmBQrhBQmTBQlrAAB6AAHIBQqRBQpZAABoAACsAAA8AABYAAF8BSjTBRehBRBNBQyPAABmBQ-LBQ1jAAHkBQ3pAABWBQ5XAADOBQ9ZBQ8RAABoAAGMAAC4BRAXAADOAADCBRDpAABWBRbLBRQjBRHdAAAABRJXAADOBRPRBROPBRNZAACkAAC4AABgAAGMBRaRBRZfBRYZBRVPAAAmBRXrAAB6AADkAAC4AAC2AABOBRddAAAAAAIgBSijBSLLBRwNBRjPAABmBRlpAAF8BRnrAAFyBRtRBRqXAADOBRsZAABoAAC4BRvXAADOAAGMBSCpBR3PBR2ZBR1fAAAmAAC2AAC4BR5rAAAGBR7dAAAABR9XAADOBSBtBSARAAGeAAGMAACyBSKfBSHPBSGZAAAmAAC4BSJdAAAAAABgAAC2BSZpBSUPBSPNAABmBSTRBSSfAAIeAAC2AAA8BSYRBSXdAAAAAADEAAA8BShNBSgRBSdPAABmBSfXAADOAADCAAA8AAGQAABYAAA-BXiNBUvpBToBBSphAABMBTLTBSsPAABmBS6VBSvLAAHSBS5RBS0jBSzZAAByAADWBS2dAACGBS4lAABsAABaAAA8BTGLBS9jAAF8BS_dAACGBTDRBTCZAAHaAAC4BTFXAACoAAGMBTKRBTJdAACGAADEAAA8BTfVBTULBTPjAAF8BTRdAAICBTTrAAAGAAB6BTWPAABmBTcjBTbRBTaZAAByAADWAAA8BTedAAICAAB2BTnjBTiLAAF8BTkPAABmBTmrAAAGAABCAABUBUOVBT9LBTsjAAF8BT8hBTvTAAH2BTxdAAICBTzPAABmBT5RBT2XAAHwBT4ZAACuAACsBT7XAAH4AAGOAABYBUNRBUAPAABmBUEjBUDZAAByAADWBUITBUHlAABsAABaBUMhBULlAABsAABaAABYAAA8BUuTBUbjBUSLAAF8BUUPAABmBUaRBUZZBUYdAADGAADEAAC4AAA8BUthBUePAABmBUmLBUhlAAE-BUlnBUkrAAAGAACQAACYBUsRBUrZBUqdAADGAADEAAC4AAA8AABYAAA-BWDBBViVBVJjBU-hBU1LAAHCBU3TAABUBU5PAABmBU9ZBU8RAAHyAAA8AADWBVITBVBLAAHSBVDPAABmBVHZBVGRAAHaAAA8AADWAABWBVVLBVMTAAHSBVUhBVPPAABmBVTZBVSnAAH6AACYAAFgAABWBVXPAABmBVbTBVaXAACoAAHGBVhhBVgZBVfrAAC6AAHIAADWAABWBWCjBVxLBVmhAAHCBVwTBVpPAABmBVrXAACoBVvZBVuRAAHaAAGMAAC4AABWBVzPAABmBV5TBV4ZBV3XAACoAADCAAC4BWBhBWAZBV_RBV-XAAHwAADCAAA8AAC4AABWAABkBXJTBWyhBWdVBWULBWJjAABUBWLPAABmBWNXAAH4BWTZBWQdAAIMBWSnAAEAAACYAAFgBWWjAABUBWYPAABmBWcZBWbnAAEAAACYAADWBWxjBWoLBWhXAAHqBWjdAAHsBWnZBWmnAAEAAAFcAAC4BWqPAABmBWwZBWvXBWunAAEAAAFcAADCAAC4AABkBXIVBW_LBW-jBW3PAABmBW9ZBW6RAACuBW8dAAIMAAHYAAGWAABYBXHjBXGRBXFZBXEnAAH0AACwAAGWAAA8AABYAAGUBXhhBXgVBXXLBXWjBXPPAABmBXRXAAH4BXVZBXURAACuAAGOAACsAAH-BXfjBXeRBXdZBXcnAAH0AAFoAACsAAA8AAH-AAA-AABWBbEpBaBLBY-PBYZVBX4BBXphAABMBXrTAAGwBXxjBXudAABSBXwrAAAGAAB6BX3ZBX0dAADEBX2rAAAGAAB6AACgBYMjBYHTBX8hAABUBYAZBX_tAAG4AACyBYCdAABSBYGRBYFtAAEEAACyAABoBYLZBYKtAAG4AAFmAACsBYYhBYTTBYQdAADEBYSnAAEGAACYBYXtBYWZAAG4AACsAACWAABYBYtjBYmBBYdhAABMBYhTBYgZAADeAAC4BYltBYkRAAEEAABiAAC8BYsTBYrRBYqtAAEEAAE2AABiAAA-BY1BBYwhAABMBY0TBYzZAADeAAC4AABUBY9TBY8hBY7ZBY6tAAG4AACWAAC4AABYAAA-BZMBBZBhAABMBZFTBZEdAACGAAAsBZJVBZIrAAAGAAAgBZLrAAAGAAAgBZoTBZbRBZWhBZVZBZSjAACkBZUdAAICAAAsAAGSBZajBZZrAAAGAAAgAABYBZnVBZghBZfdAAICAAAsBZmtBZlZBZkdAAICAAAsAABoAACyAABiBZ4hBZ3VBZuRBZtZAACuAACsBZ2tBZ1ZBZ0XBZzdAAICAAAsAAEkAABoAAEgAAA-BaAVBZ_ZBZ-tBZ9rAAAGAAAgAACyAACsAAA-BajPBaUBBaFhAABMBaLTBaKVBaJZAADeAAGGAADiBaTVBaSjBaRZBaQtAAG4AAFKAAGGAAHkAADiBaiTBahVBachBabZBaatAAG4AAFKAAGGBagtBafZAAG4AAGGAACyAADiAAD2BbDVBayBBanhAABMBarTBaqdAACGAAAsBaxjBawZBavdAAICAAAsAADWAAHkBbCTBbBRBbAZBa7jBa4hAABUBa6dAAICAAAsBa_hBa-nAAEAAACYAABYAADWAAA8AAD2AADiBdoLBc_VBb6PBbljBbOBBbLhAAD-BbNTAAGwAABWBbaTBbRhAABUBbVRBbUZAACuAAGWBbZZBbYnAAHOAACwAABoBbkhBbfRBbeZAACuAACsBbjZBbinAAHOAAFoAABoAABWBbxTBbuhBbpBAAGwBbtRBbsnAAEGAACYAABOBbwBAAGwAABYBb5hBb4BBb3RBb2ZAACuAAFgAABOAAH-AABWBcWRBcJTBcGjBb_hAABUBcDBBcCrAAIUAAAgBcFZAACuAAGSBcIZAACuAAFgBcVhBcSBBcPjBcOrAAC6AAAgBcRZAACuAAFgBcUZAACuAACsAABWBc-jBchBBccTBcbdAACGAAAsBcghBcfdAACIAAAsAABWBcvTBckhAABUBcuZBctdBcsfBcrtBcqnAAH0AACwAACyAACKAAAsAABoBc9hBc8ZBc7fBc6tBc5XBc4dBc3nAAH0AAFoAAAsAAEkAAEgAACKAABoAABWAABOBdnjBdUPBdLBBdEhAAD-BdKTBdJRBdIZAADeAAC4AABiAABWBdTTBdShBdRRBdQnAAHOAAFcAABiAAGUAAA-BdmRBdfTBdahBdZZAACkAAC4BdeBBdddAACGAAAsAAGUBdlhBdkBBdjrAAC6AAAgAAA-AABWAABiAABkBeMVBeLjBeGBBd5PBd0hBdvTAABUBdzRBdyZAAD8AAGGAAA8Bd4TBd3ZAADeAAGGAABWBeFRBd-TBd9dAACGAAAsBeEhBeDZBeCdAACIAAAsAADWAABWAAA8BeKTBeJhAABUAAGQAAD2AAF8AADiBmJbBi4NBgbPBfkBBeTTAAFwBe7hBeqpBefjBeYLAAD-BeeRBebVAABkBedZAABoAAC4AAA8BejRBeitAADsAACWBenVBemLAADiAAA8BepXAAEkAAGMBe6jBezVBeuLAADiBeyRBextAADsAAIAAAA8Be1LAAD-Be5RBe4tAADsAAIAAAA8AAGcBfZjBfIVBe_LAADiBfHRBfCpAABkBfEZAABoBfGtAAEgAAIAAAA8BfQpBfLLAAF8BfPRBfOZAABoAAC4AAA8BfYnBfVRBfUtAAEgAAC8BfXLAAHOAAA8AAC-BfjVBfcLAADiBfiRBfhpBfgZAABoAACgAAGcAAA8AABUBgEpBfzVBfoLAADiBfyRBfrjAABkBfxhBfuTAABWBfwZAABoAACsAABYAAA8Bf_jBf2LAAF8Bf-RBf9TBf6hAABWBf8ZAABoAAC4AAA-AAA8BgDTBgChAABWAABYAAA-BgahBgRTBgQjBgJLAAHkBgLVAABUBgPRBgOZAABoAAC4AAA8AAGcBgZVBgULAADiBgYRBgXtAAEgAAIAAAA8AAA-AABMBh1pBg8VBgfjAABkBghLAADiBgvhBgkTAABWBgqBBgpRBgolAABsAABaAAA8BguRBgtZAABoAACsAAA8Bg7BBg2TBg1RBg0lAABsAABaAAA8Bg6RBg5ZAABoAACgAAA8AABYBhaTBg_hAABWBhRBBhMLBhHRBhEjAAF8BhGZAABoAAC4BhJjAAF8BhLXAACoAAGMBhQRBhPZAABoAAC4AAA8BhZjBhULAAF8BhYRBhXZAABoAAC4AAA8AABYBhshBhrBBhmLBhfjAAF8BhjRBhiZAABoAAC4BhlXAAEyAAGMBhqRBhpZAABoAAC4AAA8AAA-Bh0jBhvLAAF8BhzRBhyZAABoAAC4AAA8AABUBi3jBiMVBiBBBh6rAACQBh8LAADiBiARBh_ZAABoAAAMAAAKBiLhBiETAABUBiGLAADiBiKZBiJRAABoAAA8AACsAABMBiaLBiVBBiQrAAHiBiURBiTZAABoAAAMAAAKBiZTBiYhAAHkAABMAAA-BisBBirdBieTAACGBikhBijZBiiRAABoAAA8AAC4BiqZBipnBioRAABoAAA8AAC-AAC4AABeBi2TBi1hBi0dBizZBiyRAABoAAA8AAC4AABeAABMAAA-AAGcBkypBjvVBi8jAABkBjuLBjJTBjAhAABWBjIBBjDPAAGwBjHRBjGtAAGgAACWAAAkAABYBjhhBjWBBjRPBjQRBjPtAADsAACWAAIOBjVRBjUtAAGgAACWAAAkBjcPBjbRBjaZAACuAACsAAIOBjgRBjfZAACuAACsAAAkBjtBBjoPBjnZBjmRAACuAAIOAACgBjsRBjrZAACuAACgAAAkAABYAAAeBkxLBkgBBkFTBj0hAABWBkAPBj9jBj8RBj5XAACoBj7ZAADeAAC4AAIOBj_ZAADeAAC4BkERBkDXAACoAAF-AAAkBkRhBkMPBkJjAAD-BkLnAADuAACYBkQRBkPXAAEyAAF-AAAkBkfjBkWPBkVnAAHOAAC-BkeRBkdXBkcdBkbtAAGeAAC8AAGAAAF-AAAkAABUBkwTBkjhAABWBkvjBkqPBkpRBkonAAHOAACwAAIOBkuRBkttAAGeAACyAAAkAABYAAA-AAAeBmILBlZVBlIPBlHjBk-BBk5TAAGwBk7hAAD-Bk9nAAHOAAFABlGhBlBTAABUBlFRBlEZAACuAACsAAIOAABMAAGcBlYRBlXjBlOBBlNrAACQAADkBlSTBlRhAABUAABMBlWhBlVZAACuAACsAABMAAGcAAAkBmHRBl4BBl3jBloPBljTBlghAAD-BliZAADeAAC4BllhAAD-BlnnAAHOAAC-Bl2dBlrTAACGBlvhBlurAAC6AADkBl1nBl0XBlzrAAHgAADkAAF-AAC-AABgAAGcBmGjBmFTBmEhBl_PBl-dAAB2AAFEBmDdBmCrAAB6AADkAABgAABMAAA-AAGcAAIOAAAeBodLBocVBnRjBmmPBmZBBmQhAAD-BmSTAAGwBmYpBmVdAABSBmXrAAHIAAB6AABWBmlTBmchAABUBmkpBmfNAAF8BmjRBmiZAACuAADKAAIOAABMAABIBnCNBmppAAF8Bm9BBm0TBmthAABUBmxRBmwZAACuAADKBmzdAACGAAACBm8hBm5RBm4ZAACuAADKBm7dAACIAAACAABWBnBTBnAhAABUAABMAABIBnQRBnHTBnGZAACuAADKBnPBBnMhBnLZAACuAADKBnOZAACuAADKAABIAAAkBobpBn4PBnfTBnchBnXdAADEBnZBAAGwBnbnAAEGAACYBneBAAGwAABYBnrhBnqBBnjdAADEBnnRBnmtAADsAACWBnprAAC6AAIcAABIBn3BBnudAADEBn2rBn1ZBnyRAACuBn0XAADCAADgAACgAAB6AABIBoQNBn7dAAIgBoBhBoARBn_ZAACuAABwAAACBoHTBoGRBoFZAACuAABwAAACBoPnBoOBBoNRBoMZAACuAABwAAACAABIAACYBoaRBoVBBoUZAACuAADKBoZTBoYZAACuAADKAABIAAAkAAGcAABABp1NBp0VBpzRBpYpBpDBBoujBonhBomZAAByAADKBorTBoqZAAByAADKBotZAAByAADKBo-PBo1hBoydAABgBo0lAABsAAIiBo7TBo4dAABgBo6ZAADeAADKBo9rAADkAAB6BpCdBpBZAADGAADKAAAyBpXTBpIjBpHZAAByAADKBpQPBpPhBpMdAABgBpOlAABsAAIiAABYBpWhBpVZBpUdAADGAAAyAADKAABYAABIBpyjBptBBpkhBphPBpeTAABUBpgtAADsAAE8BpjdAACIAAAyBpsTBprZBpoPAADeBpqdAACGAAAyAADKAABWBpxTBpwhAABUAABMAABIAAGcAAA8AABAAAAeCjeJCIrDB1iFBtnbBrULBp9NAAAeBp_VAABABqBRAAA8BqdpBqEjAAGcBqKBBqHTAABIBqJhAABMAABUBqUhBqNTAABWBqPZAADKBqTPBqSdAAAyAACGAADeBqYPBqXdAAAyAACIBqcTBqbtAAE8AADsAABUBqzBBqgTAABIBqwjBqpPBqkhAABYBqmZAADKBqodAAAyAADGBqrhAABYBqvdBqulAAIiAABsAABgBqyZAADKAAByBrJjBq6PBq3dAAAyBq5ZAADKAADGBrEhBq_TBq-rAAB6AADkBrDdBrCZAADKAADeAABgBrIdBrHlAAIiAABsAABgBrRhBrOTBrNZAADKAAByBrQZAADKAAByBrTZAADKAAByBrWVAABABsijBrZpAAGcBr9PBrmNBrdRAAAkBrjBBrgTAABIBriZAADKAACuBrlZAADKAACuBr8dBr3hBryTBrrnAACYBrtBAABIBrvRAAACBrxZAABwAACuBr0RAAACBr2ZAABwAACuBr5RAAACBr7ZAABwAACuAAIgBsXTBsMhBsBBAABIBsLdBsErAAB6BsGZAACgBsKRBsJXAADgAADCAACuAADEBsOBAABIBsWdBsTRBsSrAAIcAAC6BsVtAACWAADsAADEBsbhBsaBAABYAAGwBshdBsgBBsfnAACYAAEGAAGwAADEBtOPBszNBsmRAAAkBswTBspBAABIBsthBssZAADKAACuBsvZAADKAACuBsyZAADKAACuBtNpBs6BBs3TAABIBs5hAABMAABUBtETBs9hAABWBtBRBtAdAAACAACIBtDZAADKAACuBtMhBtJRBtIdAAACAACGBtLZAADKAACuAABUAAF8BtcBBtRTAABIBtbhBtUpAABMBtaNBtXRAAIOBtZZAADKAACuAAF8AABUBtmhBtlTBtgpAABWBtkdBtjrAAB6AAHIAABSAAGwAAD-Bw5NBvApBtrLAAAeBubVBtuRAAIOBt-BBtxjAAGcBtzTAAA-Bt1hAABMBt7PBt4dAABgBt6rAADkAAB6Bt9dAAFEAAB2BuAjAAGcBuQPBuDdAABgBuPTBuMhBuHnAAC-BuJXAAF-BuLrAADkAAHgBuOrAADkAAC6AACGBuWTBuVhBuUnAAC-AAHOAAD-BuahBuZZAAC4AADeAAD-ButPBueRAAAkBugjAAGcBuqBBunTBukhAABMBumZAACsAACuBuphAABMAABUBusrAADkAACQBuvjAAGcBu5BBuyhAABMBu4TBu1RAAIOBu3ZAACsAACuAABUBu_TBu-hBu9nAAFAAAHOAAD-AAGwBwEVBvDLAAAeBvVBBvGTAAA-BvUhBvJjAABYBvPPBvMRAAAkBvOtAACyAAGeBvRRAAIOBvTnAACwAAHOAABWBvxTBvmhBvZjAABUBvjPBvcRAAAkBveXAAF-BvgdAAGABvitAAC8AAGeBvlnAAC-AAHOBvsPBvpRAAAkBvrXAAF-AAEyBvwjBvvnAACYAADuAAD-BwDhBv4PBv1RAAAkBv3XAAF-AACoBv8jBv7ZAAC4AADeBv-RAAIOBwCXBwBZAAC4AADeAACoAABWBw4jBwHLAAAeBwtTBwWhBwLBAABYBwRPBwORAAAkBwQZAACgAACuBwTZAACgBwVRAAIOAACuBwiBBwdPBwaRAAAkBwcZAACsAACuBwfRAAIOBwhZAACsAACuBwoPBwlRAAAkBwntAACWAAGgBwqRAAIOBwstAACWAADsBw3hBwwBAABYBw2PBwzRAAAkBw1tAACWAAGgAAGwAABWAABkBzXPBx-pBw9jAAGcBxpVBxcLBxLBBxCTAAA-BxEhAABMBxGdAABeBxIZAAC4BxKRAAA8AABoBxNdAABeBxbTBxWhBxRZAAC4BxTnAAC-BxVRAAA8AABoBxYZAAC4BxaRAAA8AABoAACGBxiBBxfTAAA-BxhhAABMAAHkBxorBxlRAAAKBxnZAAAMAABoAAHiBx1BBxshAABMBx0TBxzLBxwZAACsBxyRAAA8AABoAADiAABUBx9rBx8LBx5RAAAKBx7ZAAAMAABoAADiAACQBy4VBybTByKhByDjAABUByJLByGRAAA8ByIZAAC4AABoAAF8ByMBAAA-BySLByPRAAA8ByRZAAC4AABoByajByXRByWXAAGMAAEyByZZAAC4AABoAAF8By3hBymBByfjAABYBylLByiRAAA8BykZAAC4AABoAAF8BysLBypRAAA8ByrZAAC4AABoByyRByxjBywXAAGMAACoAAF8By2jBy1ZAAC4AABoAAF8AABWBzWjBzVLBzIhBy9BAABYBzDTBzARAAA8BzCZAACgAABoBzFRAAA8BzHlAABaAABsBzUTBzPBBzMRAAA8BzOZAACsAABoBzRRAAA8BzTlAABaAABsAABWAADiAABkB0PBBzwpBzbhAABMBzlTBzeVAAA-BzkLBzhRAAA8BzjtAAIAAAEgAADiBznjAAGcBzvLBzuVBzrRAAA8BztZAAC4AABoAABUAAHkB0CVBz3jBz0TAAA-Bz2hAABYAABWB0BLBz6RAAA8Bz8TAAA-B0AhBz_ZAAC4AABoAABWAAF8B0OLB0FRAAA8B0NjB0IhAABYB0MTB0LZAACsAABoAABWAABkAADiB1hTB06hB0djB0UVAABUB0cLB0XRAAA8B0ZpAAGcB0bZAACgAABoAADiB0vVB0opB0hnAAC-B0lRB0kLAAA8AAHOB0ntAAC8AAEgB0uLB0rRAAA8B0tZAAC4AABoAAF8B05LB0yRAAA8B04pB03ZB02tAAIAAAEgAABoAABkAADiB1MpB09jAAGcB1FVB1ELB1BRAAA8B1DtAAIAAADsAAD-B1LLB1IRAAA8B1KtAAIAAADsAADiB1YjB1VRB1SVB1RXAAGMAAEkB1ULAAA8AADiB1XtAACWAADsB1gLB1bRAAA8B1fVB1eZAAC4AABoAABkAAD-AAFwCBMbB8PNB4upB2LLB1oVAADiB1qjAAF8B1wBB1tTAAD2B1vhAAGQAABUB1-PB1zRAAA8B17TB12hAABWB14ZAADWB16dAAAsAACIB19dAAAsAACGB2EhB2BTAABWB2DZAAGGAADeB2KTB2HRAAA8B2JZAAGGAAD8AABUB21VB2OjAABkB2iPB2RRAABiB2ZTB2UhAABWB2WBAAA-B2YrAAAgAAC6B2fhB2cBAAGUB2edAAAsAACGB2hZAAC4AACkB2sBB2lTAAA-B2nhAAGUB2pRAABiB2rnAAFcAAHOB20hB2vTAABWB2xRAABiB2zZAAC4AADeAAD-B37PB3gRB25jAABOB3XBB3KTB29hAABWB2_ZAABoB3BfAACKB3DtAAEgB3FXAAEkB3HdAAAsB3JnAAFoAAH0B3WhB3NZAABoB3PdAAAsB3RfAACKB3TtAACyB3VnAACwAAH0AABUB3dTB3ahAABWB3cdAAAsAACIB3fdAAAsAACGB3uTB3jhAABWB3nBB3mZAACsAACuB3rjB3qZAAFgAACuB3trAAAgAAC6B3yjB3xZAAFgAACuB36hB33BB32ZAAGSAACuB35rAAAgAAIUAABUB4RjB4GTB3_hAABWB4BBAAH-B4DRAABOB4FZAAFgAACuB4KhB4JBAABYAAGwB4QBB4NRAABOB4PnAACYAAEGAAGwB4pBB4eTB4VhAABWB4bRB4YZAABoB4anAAFoAAHOB4dZAACsAACuB4ohB4lRB4iZAABoB4knAACwAAHOB4nZAAGWAACuAABUB4thB4sTAABWAAGwAAD-B5yLB5RPB4yVAADiB5EBB41TAAD2B43RAAA8B45ZAADWB4_jB48hAABYB4-nAACYAAEAB5DhB5CdAAAsAAICAABUB5QhB5NTB5IjAAHkB5KZAADWB5MdAAAsAAICB5PdAAAsAACGAABMB5hBB5UTAAD2B5WVAADiB5chB5ZtAACyB5bZAAGGAAG4B5eZAAGGB5gtAAFKAAG4B5xhB5sTB5lVAADiB5njAAHkB5pZAAGGB5rtAAFKAAG4B5uVAADiB5wZAAGGAADeAABMB62PB6pBB6OTB5_hB54VAAA-B56ZAACsB58tAACyB5-rAAAgAAAGB6BVAAA-B6LRB6EtAAEgB6GZAABoB6IXAAEkB6KdAAAsAAICB6NZAACsAACuB6cRB6RVAABiB6ZhB6UtAACyB6WZAABoB6YdAAAsAAICB6bdAAAsAAICB6ihB6fjAABYB6hrAAAgAAAGB6kZAAGSB6ojB6ndAAAsAAICAACkB61hB6yTB6vVB6urAAAgAAAGB6xrAAAgAAAGB60dAAAsAACGAABMB7cVB7JjB7CBB67TAAA-B69hAABYB6_ZAAC4B7BtAACWAAG4B7IhB7FTAABUB7HZAAC4AADeAABMB7RBB7MTAAA-B7ORAABiB7QtAAE2AAEEB7bhB7YTB7VtAAC8B7XRAABiAAEEB7aZAAC4AADeAABMB7-BB7rjB7ghAABYB7mTB7jtAACWB7lZAACsAAG4B7qdB7pnAACYAAEGAADEB7xTB7uZAACsB7wtAAFmAAG4B79hB76ZB75dB72RAABoB74tAACyAAEEAABSB78tAACyAAG4AABUB8OhB8NTB8IjB8DZAACgB8HdB8GrAAB6AAAGAADEB8MdB8LrAAB6AAAGAABSAAGwAABMB_DpB9wBB8rTB8UhAABWB8WVAAA-B8gLB8ZjAAH-B8bRAAA8B8dZAACsB8fnAAFoAAH0B8ijAAH-B8qPB8pXB8mZAACsB8oRAAGOAACuAAH4AABmB9DhB8uVAAGUB84LB8xjAABYB8zRAAA8B81ZAAGWB83nAACwAAH0B86jAABYB9CPB89ZAAGWB9BRB9AdAAHYAAIMAACuAABmB9ZVB9GjAABkB9QLB9PPB9KZAAC4B9MXAADCB9OnAAFcAAEAAABmB9YXB9XdB9UZAAC4B9WnAAFcAAEAAAHsAAHqB9jLB9ijB9hPB9eZAADWB9gnAACYAAEAAABmAABUB9vjB9uPB9tXB9oZAAFgB9sdB9rnAACYAAEAAAIMAAH4AABmAABUB-SVB9zjAABkB-FLB-EPB9_TB94hAABWB96ZAAC4B98RAAA8B9-XAADCAAHwB-BZAAC4B-DXAADCAACoAABmB-RhB-ITAABWB-QPB-PXB-MZAAC4B-ORAAGMAAHaAACoAABmAAHCB-sjB-hLB-gPB-dTB-YhAABWB-aZAADWB-crAAHIAAC6B-fXAAHGAACoAABmB-rTB-khAABWB-qPB-nZAAFgB-pnAACYAAH6AABmAAHSB-4hB-vTAABWB-3LB-2PB-zZAADWB-1RAAA8AAHaAABmAAHSB_CLB_BTB_APB-9ZAADWB-_RAAA8AAHyAABmAABUAAHCCALBB_mVB_HTAAA-B_bjB_KhAABYB_aPB_TLB_ORAAA8B_QZAAC4B_SdAADEAADGB_ZlB_WnAACYB_YrAACQAAAGAAE-AABmB_lLB_kPB_fRAAA8B_hZAAC4B_jdAADEAADGAABmAAF8B_4LB_pRAAA8B_3PB_0jB_xTB_uhAABYB_wlAABaAABsB_zlAABaAABsB_2ZAADWAAByAABmCAKjB_7hAABYCAJTCAIdCAHPCACRCABXAAGOAAH4CAGXCAFZAACsAACuAAHwAABmAAICAAH2AAF8CBLhCAqTCAXVCAQjAABUCAWLCAVPCAUrAABCAAAGAABmAAF8CAjLCAiPCAdjCAcdAAB2AAICCAfRAAA8CAhZAADWAAByAABmCApjCAodCAnrAAB6AAAGAAICAAF8CBKPCA9VCAyLCAvRAAA8CAxdAADEAACGCA8jCA7dCA4RCA3XAAGMAACoCA6ZAAC4AAHaAACGAAF8CBJLCBARAAA8CBGjCBFdCBElAABaAABsAACGCBIZAADWAAByAAHSAABmAABMCFaBCDFVCBQTAAA-CCWhCBTjAABYCBrLCBepCBXNAAGQCBZRAAA8CBdPCBcXAADCAADOAABmCBkPCBhRAAA8CBjdAADEAAAACBqNCBnRAAA8CBpfAAC2AAIeAABmCCHNCB2pCBvfAAC2CBzPCBydAABgAAAACB1ZAAC4AAAmCCCPCCBrCCAdCB_XCB8tAACyCB-RAAGMAAGeAADOAAAAAAAGCCEZAAC4CCGfAAC2AAAmCCVPCCUpCCTrCCORCCNXAAGMAADOCCSXCCRZAAC4AABoAADOAAFyAAF8AABmCC0NCCzpCCcLCCbdAAIgAAAACCojCCfRAABOCChfAAC2CCjZAAC4CCnPCCmrAADkAAB6AAAmCCydCCxXCCsRAAGMCCuPAABgCCwZAAC4AACkAADOAAAAAABWCDEPCC5LCC4XAADCAADOCDDjCDCpCDBXCC-ZAAC4CDARAAGMAABoAADOAABWAAHkAABmCEPLCDwjCDXpCDKNAAF8CDWPCDNhAABYCDTTCDQRAAA8CDSZAACsAABoCDVrAAHIAAB6AABmCDlPCDahAABYCDkTCDdRAAA8CDfZAACsCDjNCDiXAADQAADOAABoAABWCDvNCDohAABYCDuTCDrZAACsCDtfAACqAAAmAABWAABmCEOpCD_NCD0hAAGQCD-TCD3ZAACsCD5fAACqCD9XCD8PAADQAAAmAAAoAABUCENPCEGhCEDRAAA8CEFZAADWAABoCEMTCEJZAACsCELXAADQAADOAABUAABmAABkCFZNCE-jCEppCEUhAABYCEeTCEXRAABOCEbPCEaZAACsAACuCEdfAACqAAIeCEiPCEhrAADkAAB6CEorCElRAABOCEnnAACYAAEGAABCCErhAABYCE9TCE4PCE3dCE2rCE1XCEyRAAGOCE0ZAACsAACuAADOAAAGAAAACE6ZAACsCE8fAACqAAAmAABWCFYpCFDPCFCrAADkAACQCFRhCFGfAAEwCFQZCFPrCFOdCFLTAACsCFNRAADGAAIeAAAAAABCAAAmCFXTCFUZAACsCFWfAACqAAAmAABUAABkAADiCIqTCHdhCGQVCF1PCFkLCFhjAABUCFjdAADEAAAACFmjAABUCFwNCFrpCFqdAABgAAAACFvdCFurAAESAAAGAAAACF0rCFzdAAESAAAAAAFyCGPNCGApCF5jAABUCF7LAAH2CF9RAABQCF_nAAC-AAHOCGCjAABUCGILCGFZAAC4CGHfAAC2AAAmCGOXCGNdCGMlAACEAABaAAAAAADOAABmCG8jCGrLCGiPCGbpCGWNAAF8CGYZAACgCGaRAAA8AABoCGdZAACgCGhdCGglAABaAAE-AAAACGqNCGlpAAF8CGnZAACgCGpfAACeAAAmAABmCG7NCG2pCG1dCGwPAABgCGyfAACeCG0ZAACgAAAmAAAACG6dCG5rAAESAAAGAAAAAADiCHOLCHNpCHENCHDdCHCrAAESAACQAAAACHMPCHLXCHIZAADWCHKRAAA8AABoAADOAABmAABkCHcNCHVPCHUpCHTdAABgAAAAAABkCHbpCHarCHZdAAESAAAAAABCAABkAADiCIppCIINCHrjCHiLAAF8CHqrCHlRAABOCHnPAADkCHpfAAFeAAIeAAB-CH7VCH2LCHxPCHwdAABgAAAACHzRAAA8CH1fAAC2AAIeCH6PCH5rAADkAAB-AAD-CH_PCH-rAADkAAB-CIHLCIGrCIDRAAA8CIFfAADSAAIeAAB-AAD-CIoPCIbLCIOjCINrAAHIAAB-CIUVCIRRAAA8CITXAADCAADOCIarCIXRAAA8CIZZAADWAABoAAB-CInjCImVCIlrCIkXCIhZAAC4CIjRAAGMAABoAADOAAB-AADiAAHCAABmAABMAABICazFCPwbCL_BCIwTAABICKEhCIzpAABMCJZNCJKPCI3RAAAkCJHjCI6LAAHCCJEVCI9ZAADKCI_rAAAgCJBdAAAsCJDfAADIAADYCJGZAADKAACuCJJrAAAgAAB8CJSjCJPVCJOLAADiAAAqCJRLAAHCAAAqCJYLCJVVAADiCJXrAAB-AAB8AAAqCJ_jCJqVCJnLCJkPCJfRAAHUCJhZAADKCJjdAABKAADGCJmrAAB-AADkCJprAAB-AACSCJ4PCJxLCJuRAAHUCJwdAABKAABGCJ3dCJ0RAAACCJ2ZAABwAACuAABGCJ-LCJ9dCJ8rAAB-AADkAABGAAAqCKDLCKCrAAB-AAB8AAF8CLYPCKjNCKIRAAAkCKcjCKRLCKMVAADiCKOpAAF8CKQdAAAsAABGCKZVCKUZAADKCKWdAAAsCKYrAAAgAAESCKbdAAAsAABGCKiVCKfLAADiCKhdAAAsAADaAABUCLLjCK4VCKzLCKopAABkCKuRCKrrAAAICKtdAAACAAESCKwZAADKCKynAAF6AAEACK1pAABkCK3rAACQAACSCLCpCLBdCK8RAAACCK-ZAABwCLALAABSAACuAABGCLKdCLFRAAACCLJlCLILAABaAAH2AABsAABGCLXdCLWVCLPLAADECLVpCLSRAAACCLUZAABwAACkAAF8AABUAADaCLsVCLjjCLeNCLdLAADiAAAqCLgpAABkCLirAACQAADkCLrLCLmNAADiCLqdCLpZAADKAADmAADaAAAqCL-jCL9LCL0NCLxRAAIOCLznAAF4AAD0CL8dCL7XCL4RAADgCL6ZAADKAADcAAC0AABGAAAqAABUCONPCMwNCMDRAAAkCMXLCMGVAADiCMQjCMPTCMKhAAHkCMMpAAF8CMOdAAAsAABGAAA-CMWhCMVTCMUdAAAsAABGAAA-AABYCMlhCMiTCMbdAAAsCMdrAAAgCMhjCMgVAABUAABGAACcCMkZAADKAACmCMvjCModAAAsCMuTCMtpCMsVAABkAABGAAE0AACGAABYCNWpCNDjCM0VAABkCNCTCM3hAABWCM7LCM6rAAHIAAC6CM_RCM-dAAACAABGCNBZAADKAACuAAA-CNVhCNGTAABWCNUVCNLRCNKdAAACAACGCNRLCNOZAADKCNQXAADCAACoCNTZAADKAACmAAA-AABYCN-hCNlTCNgdCNbrAAB6CNfjCNeLAAB2AACSAAB8CNkjCNjVAABUAABGAAFiCN9VCN0LCNxjCNsRCNrdAAACAACGCNuZAADKCNwdAADEAACGCNzdAADEAACGCN8jCN5RCN4rAAAIAACSCN7ZAADKAACmAAF8AAA-COMjCOLLCOEVCODdAADEAAE0COKdCOHRAAACCOJlAABaAABsAABGAAGQAABYCPFhCOqTCOdjCOSVAABUCOcLCOVNAAHkCOXpAABWCObdCOarAAB6AADkAABGAAAqCOpLCOmVCOhNAADiCOjpAABWCOlrAAB6AAB8COonAAFIAADqAAAqCPEVCPDLCOuNAADiCO0jCOxpAABkCOzZAADKAADeCO4pCO3ZAADKAADeCPCdCPBrCO-RCO9XAAAcAACoCPAZAADKAADeAAB8AABgAAAqAAA-CPvjCPSVCPRLCPKNAADiCPMpAABkCPQdCPPrAACQAAC6AABgAAAqCPuTCPtLCPaNCPXRAAIOCPZtAAE8AADsCPkpCPdtAAE8CPjRCPiXCPhrAAAcAAC6AAC0AADsCPsdCPpRCPoXAADgAAC0CPrfAADIAACKAABGAAAqAAA-AABYCU8NCTPVCRELCQTjCP8BCP3hAAHCCP5TAAHSCP7pAAF8AABWCP-pAAF8CQKTCQBhAABUCQFPCQEXAADCAAEyCQHZAAHACQJnAAF4AADuCQShCQPPCQOXAADCAACoCQRZAAHAAADeAABWCQppCQaTCQXhAAH2CQZBAAHSAABYCQmhCQdBAABMCQhPCQgdAABgAACGCQjRAAIOCQlZAAHAAADeCQodAAIgAADaCQ1TCQsBAAHSCQ0hCQxPCQwdAADEAAFiCQznAAIKAADqAABYCRDhCRCBCQ5ZAAHACRBdCQ8PAADECQ-fAAG-CRAnAACwAADqAAFiAAH-AABWCSYBCR1jCRWhCRJTAABUCRLpAABMCRNRAAIOCRVPCRQZAAIaCRSdAAGCCRUfAAIYAADYAAAqCRqTCRZRAAIOCRpPCRipCRddAABgCRfnAAFACRhfAACqAADYCRkZAACsCRmdAAFCCRofAACqAADYAAAqCR0pCRtRAAIOCRvnAAFACRzPCRyrAADkAAB6AAAqAABWCSHpCSGPCR5RAAAkCSBTCR8dAABgCR-hAABMCSArAADkAACcCSDhAABMCSFrAADkAAB6AAAqCSXPCSOTCSLRAAAkCSNdAAFCAAFiCSWhCSRRAAAkCSVrCSUtAACyAAGeAAB8AABWAAAqCSspCSrPCScRAAAkCSoTCSlhCSgdAABgCSijAABUCSkrAADkAACcCSnrAADkAAC6CSqrAADkAAFqAAAqCTCjCS3TCSwhAABUCSyRAAIOCS2nCS1ZAAH0AAGmAAGkCTBhCS6RAAIOCTAPCS_ZCS-nAAH0AAGsAACmAAAqAABWCTOTCTNhCTMPCTHRAAAkCTLdCTKrAAESAAB8AAFiAAAqAABYAAH-CUNBCTspCTdPCTURAAAkCTWhAABMCTaTCTZdAABgAABGCTcrAADkAABqCTrLCTgjAAF8CTihAABMCTqTCTlRAAIOCTprCToZAACsAADcAABqAABUAAAqCUMjCT9LCTwhAAHCCT8TCT3PCT0RAAAkCT2XAAE6AAC0CT5RAAIOCT7ZAACsAADcAABWCULPCUETCUBRAAAkCUDdAAFCAABGCUKhCUHRAAAkCUJtAACyAAGgAABWAAAqAABkCU7TCUujCUdLCUSpAAF8CUchCUVnAAF4CUblCUYRAAIOCUadAACEAABGAABuAAGUCUtPCUkpCUhRAAAkCUjdAABgAABGCUshCUnRAAAkCUrdCUqlAACEAABuAABGAAGUAAAqCU6pCUzPCUyrAADkAABqCU5hCU4LCU3nAAFAAADqAAAqAABYAABkAAA-CYgPCWvpCWMLCVXjCVUVCVNBCVEhAABMCVKTCVHRAAHQCVJZAACsAABoCVMrAAHIAAB6CVPrAAHICVTTCVShAABUAAC6AAFqCVWrAAHIAABqCV3VCVqhCVhTCVcBAABMCVenAAEGCVgrAAEaAACcCVjBAABMCVprCVmRAAAKCVoXAADCAACoAACcCVyTCVxBCVuRAAHQCVwZAACsAABoAABYCV2rCV1XAADCAACaAAB6CWDBCV6hAABMCWCTCWBrCV-ZAAAMCWARAAAKAABoAABqAABUCWLrCWKTCWJhCWIdAAESAABGAABYAAA-AABqCWgBCWPhAABMCWXTCWWrCWTRAAAKCWVZAAAMAABoAAAUCWfrCWeVCWbRAAAKCWdZAAAMAABoAADiAAAUCWuTCWtrCWmhCWldAAESAAASCWoRAAAKCWsVCWrZAAAMAABoAADiAAAUAAD2CYBLCXojCXRVCXCTCW1hAABUCW7BCW4RAAHQCW6ZAACsAABoCW_RCW-XAADCAAEyCXBlAABaAABsCXQhCXJBCXGRAAHUCXIZAAIaAABoCXNRCXMXAADCAACoCXPlAABaAABsAABWCXhBCXYhCXVRAAHUCXXlAABaAABsCXgTCXdRCXcXAAGOAAC0CXflAABaAABsAABWCXnTCXmhCXllAABaAABuAAGUAAA-CYAVCX1TCXuhCXtdAADEAAFiCX0BCXxRAAHQCXzZAACsAABoAABYCX_hCX-BCX7RCX6XAADCAAGECX9dAADEAAFiAAH-AABWAABkCYfjCYYBCYXVCYOTCYHhAABUCYLRCYKXAAGOAAFSCYNZAACsAABoCYWhCYTRCYSXAAGIAAFSCYVZAAIaAABoAABWAADiCYeTCYdhCYcVAABUAADiAAGQAAD2AAF8CayLCZ9BCZ8VCZNpCYmhAABMCYyTCYvRCYsjCYrZAACsAAGSCYuZAACsAAGSCYxtAAIAAAEgCZAjCY3RCY2ZAACuAAGSCY_ZCY6nAAFACY-dCY9tAAIAAAEgAAAsAABoCZMZCZLdCZKXCZJrCZGRAACuCZItAAIAAAEgAAAgAACaAAAsAADmCZjjCZaRCZVTCZShAABUCZUZAACsAAGSCZZhCZYZAACuAAGSAABWCZeTCZdZAACsAABoCZihCZhZAAIaAABoAABWCZ7rCZ6dCZxRCZqTCZpXAAGOAAEkCZwhCZvXCZuZAACuAAGSAAEkAABWCZ1TCZ0ZAACsAABoCZ5hCZ4tAACyAAEgAABWAAAsAAAgAAE4CaxTCawVCaLhCaCjAABUCaGpCaFnAAFAAADqCaKrCaJdAAESAAAsAAAgCaVpCaSRCaRjCaQZAACuAAGSAABYCaUtAAIAAADsCadRCacjCabrCaaXAAHgAAEkAAAgAABYCavjCaudCatrCastCarZCaqXCapfCaolCannAACUAADuAABsAACKAAEkAABoAADsAAAgAAAsAABYAAE4AAFwAAAqCgnbCeYpCdDNCcMPCbXjCa6LAAF8CbGRCa9VAABkCbDTCbAhAABWCbCdAAAsAABGCbFdAAAsAABGCbSTCbJhAABWCbPBCbMVAABkCbOdAAAsAABGCbRrAAAgAAC6CbUVAABkCbWdAAAsAABGCbzhCbaTAABWCboBCblRCbedAAAsCbgZAABoCbkVCbjrAAAgAACcAABGCbnrAAAgAACcCbyVCbrLAADiCbvRCbudAAAsAACGCbxdAAAsAACGAAA-CcHTCcGBCcDRCb4ZAABoCcAVCb7LAADiCb9fAACKCb_rAAAgAACcCcCXAAEkAAC0CcFrAAAgAACcAABYCcLVCcKdAAAsAADaAABUCceVCcPjAABkCcVhCcSTAABWCcULAADiAAAqCcdBCcaTCcZLAADiAAAqCccLAADiAAAqAABYCc0TCchhAABWCcvBCcuLCcpRCcmjAAF8CcoZAABoAADcCcrjAAF8CctZAACsAADcAAAqCczjCcyLAAF8AAAqAABYCc-hCc9BCc8LCc5jAAF8Cc7ZAAGWAADcAAAqAAA-CdCjCdBLAAF8AAAqAABUCdhVCdGjAABkCdgLCdfPCdUhCdLTAABWCdRBCdOZAAGWCdQlAAEuAACiCdTXAADCAACoCdcTCdbBCdYRAAHQCdaXAADCAAHwAABYCdeXAADCAACaAABmAAAeCd9TCdkhAABWCd0BCdzLCdyPCdrjCdqXAAHGAAC0CdxXCduZAACsCdwRAAGOAAHWAAC0AABmAAAeCd8jCd7PCd6LCd5XAAHGAAC0AAAeAABmAABYCePhCeOBCeNPCeMLCeHjCeERAAHUCeGXAAHGAAC0CeJZAAGWCeLnAACwAAH0AAAeAABmAAA-CeXLCeWjCeVPCeUXAAHGAAC0AABmAABUAAAeCf2NCe7PCe6jCe3VCeeLAADiCewBCenTCeihAABUCekZAACsCemrAAAgAAAGCethCeqZAAGSCesrAAAgAAAGCevrAAAgAAAGCe2hCezTAABUCe1dAAAsAACGAABMCe5dAAAsAABGAAGcCf1jCfQVCfJBCfGTCfBhAABUCfDtAAFmCfFZAACsAAG4CfILAADiAAAqCfPhCfMTAABUCfOLAADiAAAqAABMCfeTCfddCfYhCfXZCfWLAAHkAAAqAADcCfcBCfbZAACsAADcAABMAABGCfshCfrdCfqBCfpZCfoLCflRAABoCfnXAADoAAC0AAAqAADcAAA-AABGCf0BCfzdCfyLCfxrAAHiAAAGAAAqAABGAAA-AAGcCgmLCglPCgSVCgRjCgGhCf9TAABUCgDBCgARAAHUCgClAABaAABsCgFdAADEAACGCgQBCgNTCgKRAAHQCgMlAABaAABsCgPrAABCAAAGAABMAAGcCgkjCgjdCggTCgXhAAB2CgfBCgcRCgbXAAGOAAC0CgelAABaAABsAABMCgilAABaAAE-AABGAAGcAABmAAAeCjdVCiSLChnjChQPCg7pCg4TCgvhAABUCg1BCgyRAAHQCg0dAABSAAAACg3rAAHIAAB-Cg6dAABSAAAAChLBChETCg_hAABUChBRAAHQChDdAADEAAAAChKhChHRAAHUChJdAADEAAAAAABWChPTChOhAABUAABMAABIChmNChTpAAF8ChhBChaTChXZAACsChZfAACqAAAmChghChdZAAIaChffAAIYAAAmAABWChlTChkhAABUAABMAABIAABmCiRpCh8PChzTChuhChtdAADEAAAAChyrChxdAADEAAAAAACcCh3hCh2dAADEAAAACh7rCh6dAADEAAAAAAB6CiQNCiFTCiAhAAH2CiEBCiDdAAIgAAAAAABYCiLhCiKBCiJdAAIgAAAAAABICiPBCiOdAAIgAAAAAABIAABmAAGcCjcNCi1pCi0PCixBCiuRCihhCiejCibTAABUCiddAABgAAAACigdAABgAAAACirTCiojCilZAAByCinXAAGOAADOCiqrAADkAACcCitrAADkAAB6CiwrAADkAAFyCizrAADkAAFyAAAqCjbjCjWBCjHTCi6hAABUCjGPCjFdCjErCjDXCjARAAGOCjCfAACqAAGYAADOAAAGAAAAAAAqCjVhCjUPCjTdCjSrCjRXCjORAAGICjQfAAIYAAGYAADOAAAGAAAAAAAqAABWCjaTCjZhAABUAABMAABIAAGcAAAeAABAC56bC0dPCmaNClLDCkQLCjlFAAAeCkBpCjojAAF8CjqVAADiCj2BCjzRCjuTAAD2CjwZAABoCjyhAAGQAABUCj1XAAEkAADMCj8TCj5hAABWCj7ZAAGSAAIaCkAhCj_ZAAGSAACsAABUCkHBCkETAAD2CkGrAAAgAAAGCkPhCkMTCkLrAAAgAAAGCkOdAAAsAACGAABMCkgpCkXRCkUZAABoCkWdAAAsAACMCkdBCkadAAAsCkcXAAEkAADMCkfXAAEkAADMCk4FCkrBCkoRCklZAABoCkndAAAsAACMCkqXAAEkAADMCk1hCkyTCkvdAAAsCkxZAAGSAACMCk0XAAEkAACoCk3dAAAsAAE0ClCBCk_RCk8ZAABoCk-dAAAsAACMClBXAAEkAADMClKhClHTClGdAAAsAAICClJdAAAsAACGAABMCljjClYVClPLAADiClXRClSpAABkClUZAABoClWdAAAsAACMAAA8ClgRCldpClcdAAAsAABGClfdAAAsAABGCliXAAEkAAC0Cl7VCl4pClnLAADiCl3RClqZAABoClyTClthAABWClxBClwdAAAsAACMAABYCl2hCl1dAAAsAACMAACgAAA8Cl6rAAAgAAB8CmLTCmIpCl_hAABWCmHBCmERCmDZAABoAAC4CmGXAAEkAAC0AABYCmKdAAAsAABGCmZhCmYBCmVpCmSRCmRZAABoAAC4CmUXAAEkAAC0CmXdAAAsAABGAAA-AABUCtILCoDVCnGjCmfpAABkCm3FCm0RCmjDAABACmrTCmmhAABUCmoBAABICmqrAABCAAC6CmtZAACuCmzBCmwrAABCCmydAADEAACMAACsCm2dAADEAAAuCnFRCnAhCm7TAABUCm9ZAACuCm_dAADEAACMCnEBCnDrAABCAAAGAABMAAIOCnqDCnJFAABACnpRCnYBCnNTAAA-CnVpCnQhAAGUCnSZAACuCnUXAADCAAAQCnXdAADEAAICCnihCnfTCncrAABCCnepAABWAAAGCnhZAACuAACsCnopCnlZAACuCnnlAAEuAAB4AABMAAIOCn-pCn1hCnuTAABWCnwXAADCCn0RCnzZAACuAAAQAADMCn7TCn6BCn5lAAEuAACiAABYCn9XAADCAACaCoCRCoBrAABCAAB8AABOCrjDCpaFCotBCocRCoRjCoKdAAAyCoMrAAAwCoOTAABICoQhAABYAAESCoTTAABICobhCoWdAAAyCoaZCoZfAAA0AACAAACMAABUCoijCofpAAGcCohdAAAyAAAuCokdAAAyCosZConTAABICorhCoqfAAA0AACAAABUAACMCo9jCowdAAAyCoyrAAAwCo8hCo7TCo2pAABWCo6RCo5ZAACkAACMAAAuAACGAAC6CpVhCpKTCpBdAAAyCpJZCpGRCpFfAAA0AACACpIfAAA0AACAAACMCpORCpNdAAAyAACGCpUZCpTXCpSdAAAyAACGAACoAACsCpZTCpYdAAAyAACIAABUCqqpCpxjCpwRCpnBCpgTAAH-CpihAABYCpkXAAHGCpmnAAHOAAECCptTCpqhAABWCpslAABaAAB4CpvXAAHGAACoAAIOCqDBCqCRCp7TCp2hAABWCp4ZAACmCp6nAAGsAAH0CqBhCp-ZAAGmCqAnAAGkAAH0AABUAAIOCqXTCqGhAABWCqWXCqVZCqUfCqTlCqSdCqRnCqQrCqPtAACUAACyAAC6AACwAACIAAB4AAIYAAIaAAD6CqphCqoXCqnZCqmfCqllCqkdCqjnCqirCqhtAACUAAIQAAIUAAIWAACGAAISAACqAACsAACoAABUCrCBCrBRCrAnCq5TCqwhAAGkCqyZAACmCq4dCq3lCq2XAADQAAAQAACCAACMCq7hAAGkCq_dCq-jAAHOAABUAAICAAFAAAIOCrihCrLTCrKRCrJnCrIdAAEIAAICAAFAAAIOCrhRCrgdCrRjCrQlAABaAAE-CrfnCrelCrdrCrctCrbXCraZCrZfAACUAACqAACsAACoAAIAAAAGAAE-AAFAAACGAAIOAABMCsFjCropCrnXAAHGAAC0CsEdCr1hCrsTAAB2Cr0XCrxFCrwBAABKAAA-CrzlAABaAAE-AAC0Cr_TCr4lAABaCr-RCr9BCr8FAABIAAE-AAB4AABcCsDBCsClAABaAAB0AAA-AABGCsthCsepCsJTAABWCsdBCscXCsbZCsafCsZlCsQFAABMCsYdCsXnCsWrCsVtAACUAACWAACcAACYAABGAACiAAC2AAC4AAC0AAA-CssRCsrdCskTCsjrAAB6AAB8CsqBCsprCsoFAAB-AAGcAAB8AAA-AABGAABOCtHTCtGBCtDpCtCXCtBZCtAdCs1FAABICs_lCs-fCs9nCs8rCs7tAACUAACWAACcAACYAAC2AACiAABGAAC4AAC0CtFFAABIAAGcAABYAABUCxQFCvBDCtsBCtZpCtOTAABICtQhAABMCtSjAAGcCtWZCtVVAABAAABUCtYVAABAAABUCtlRCtkjCtdVAABACtjdCtghAABYCtiTAABIAAH2AAIgAAF8CtrjCtqdCtplAAIiAABcAAAuAAF8CuihCt_TCt4dCt1jCtylAACECt0nAAEIAAFsCt3pAABWAAF8Ct6pAABWCt-RCt9VAABAAAIgAAAuCuNjCuMdCuLXCuEVAABACuGlAAIiCuKZCuJnAAIkAAFsAACCAACoAACGCuPVAABACuhZCugXCufpCuefCudlCucdCubnCuarCuZtAACUAAIQAAIUAAIWAACGAAISAACqAAF8AACoAACsCuqjCundCumlAAIiAAB4CuppAAGcAAE0CusVAABACvATCu_ZCu-pCu9XCu8fCu7lCu6dCu5nCu4rCu3tAACUAACyAAC6AACwAACIAAB4AAIYAAD6AAF8AAIaAABUCwjpCveTCvFhAABWCvHBAABICvdjCvKVAABkCvcRCvbZCvafCvZnCvYXCvXdCvWlCvVrCvUtAACUAACyAAC6AAB4AABGAAC0AACwAAC2AAC4AAA8AABYCv4hCvhBAABMCv3VCvkjAABkCv2RCv1ZCv0fCvznCvyXCvxdCvwlCvvrCvutAACUAACWAACcAACiAACGAACoAACYAACqAACsAAA8AAA-CwOVCv7jAABkCwNBCwMXCwLdCwKZCwJlCwIfCwHnCwGrCwFtAACUAACWAACcAACYAACeAACiAACgAADaAACaAABYCwiBCwhjCwgXCwfdCweZCwdlCwcfCwbnCwarCwZtAACUAAC8AADAAAC-AAC2AAB0AAC4AABGAAC0AABUAAA-CxPjCxORCw1VCwqBCwprAACQAACSCw0hCwtTAABUCwzZCwyfCwxnAAH0AAFQAACqAACsAAGQCxJhCxIdCw7TCw6nAAEIAAFQCxHfCxGXCxFZCxElCxDrCxCBAAB-AAA-AACSAAFOAAC4AAC0AAC2AABGCxNTCxMBAABIAAGQAAH2AAA8AAF8CzgpCyHVCxUjAABkCxshCxXTAABWCxrDCxaBAAGUCxqXCxpZCxofCxnlCxmdCxlnCxkrCxjtAACUAAHcAAHeAAF4AACGAAF0AACqAACsAACoAAAeCxyTCxxDCxwBAAA-AAHCAAAeCyGDCyFBCyEXCyDZCyCdCyBlCyAfCx_nCx-rCx9tAACUAAHcAAHeAAF4AAHoAAF0AAHsAAHuAAHqAAHCAAAeCyxTCywDCyLhAABWCyvZCyejCyPBAAH-CydXCycfCyblCyadCyZnCyYrCyXtAACUAACyAAC6AACwAAIMAAB4AAH8AAH4CyuBCytXCysfCyrlCyqdCypnCyorCyntAACUAAHcAAHeAAF4AAIMAAF0AAH8AAH4AAHCAAHAAAAeCzJhCzIDCzHBCzGZCy3jAABYCzFXCzEfCzDlCzCdCzBnCzArCy_tAACUAAHcAAHeAAF4AAIMAAF0AAH8AAH4AAHAAAHSAAAeCzfjCzeDCzdBCzcXCzbdCzaZCzZlCzYfCzXnCzWrCzVtAACUAAIEAAIIAAIKAAH8AAIGAAHAAAIMAAH4AAHSAAAeAABUC0cDCz5VCz4jCzrBCzqRCzpnCzorAACQAAAGAAFAAAIOCz3hCzuTAABUCz2RCz1dCz0ZCzznAAH0AAFAAACsAACGAAIOAABMAAF8C0bdC0GhC0FRC0ATCz_nAAEIAAFAC0EjC0DBAABYAAHSAAF8AAIOC0aBC0ZjC0YXC0XlC0WTC0VfC0UZC0TnC0SrC0RtAACUAAIAAAAGAAFAAAHAAAH8AAH2AAE-AAH4AAF8AABMAAICAAAeC3vDC3GFC1fBC1CLC1BRC0kTAABIC0shC0npAABMC0pNAAAeC0rrAAB-AADkC1AZC0vNAAAeC03dC0yVAABAC00XAAEKC02lAAEMAAEUC0_rC06VAABAC0-nC09jAAIcAABUAAEIAAESAAAOAAAiC1OjC1FVAABAC1HhAABYC1JTAABIC1NdC1MlAAIiAAEcAADEC1WpC1RVAABAC1TTAABIC1VhAABMAABUC1eRC1ZVAABAC1dZC1cNAABoAAF8AAAOAAAiC2bhC2ETC1vLC1uRC1lNAAAeC1nrAAB6C1tZC1qVAABAC1snAAEAAAEqAAAOAAAiC19jC1yVAABAC18dC11lAACEC17RC16ZC15nAAEAAAEqAAAOAAAiAADEC1_pAABWC2DZC2CnAAEAAAEqAAAOC2aZC2ZRC2WLC2JVAABAC2LNAAAeC2RjC2QdC2PXAAEKAACoAACGC2VdC2UXAAEKAACoAACGC2YVAABAAAGwAAAiAAAOC2dVAABAC25jC2uTC2tRC2kLC2jrAAIcAAC6C2snC2rdC2qZC2prAAIcAAC6AAAOAADEAACwAAAiC24LC23RC22dC21ZC20lAAEMAAB4AAAOAACGAAAiAAGwC3FLC3ETC3DRC3CZC3BnC3AfAAGYAAIYAACwAAAOAAAiAABUAAD-C3apC3ZNC3YRC3VLC3SBC3NTAAD2C3PhAAGQC3RZAABoAAAOC3UZAABoAAAOC3XZAABoAAAOAAAiAABmC3uNC3hBC3gRC3fZAABoAAAOAAAiC3thC3oTC3nZC3mRAABoAAAiAAAOC3sZC3rRAABoAAAiAAAOAABMAABmC4bVC36jC3zpAABkC35RC34ZC33LAACuAAAqAAAOAAAiC4aLC4TpC4EhC3_TAABWC4DRC4CZAACuAAAOAAAiC4OTC4NRC4MnC4JNAADiC4LZAACuAAAOAACYAAAiC4SZC4RRAACuAAAiAAAOC4ZFC4YRC4XZAACuAAAOAAAiAAGcAAAqC55LC5IjC5HRC5GZC4hNAABoC4xTC4khAACkC4wFC4nBAABIC4vnC4udC4trC4sXAAHgAAC0AAC6AABGAACwAABmC47hC46FC45BC42rAAB-C44pAABMAADkAAA-AABmC5FBC5EnC5DdC5CrC5BXAAHgAAC0AADAAABGAAC-AAA-AAAOAAAiC5mhC5lZC5YpC5NTAABWC5XBC5WRC5VnC5SNAABoC5UFAABMAABmAACYAAAiAAA-C5kFC5jRC5inC5dTAAEAC5hBC5grAAB-AAB8AAA-AACYAAAiAAGcAAAOC54TC53BC52ZC51RC5ypC5tNAABoC5xnC5wFAABIAABmAACYC50FAABIAAGcAAAiAAAOAABYAABUAAAqDNOFDEpDDAwPC8bBC62NC6ZpC6CLAAAeC6EdAABgC6QRC6PZC6IVAAHWC6KTAAHaC6MhAABMC6OrAADkAAB6AACMC6YXC6ThAABMC6VTAAE6C6XrAADkAAB6AADMC6nVC6cTAAA-C6mhC6fLAAAeC6hXAAF-C6lZC6kRAAHWAADMAAAQAABWC61jC6qLAAAeC6yTC6tXAAE6C6xZC6wRAAHaAADMAAAQC60hAABYAABWAABkC7epC7VLC66jAAGcC68dAABeC6-hAABMC7GTC7FZC7CRAACmC7EXAADQAADMAACMC7UZC7TrC7MXC7LVAADCAABUC7SlC7RRC7QVAACuAABUAADMAACEAAB6AACMC7dVC7YTAAA-C7ahAABMC7cjAAGcAAHkAADiC8ARC73LC7sTC7jVAAA-C7rjC7mhAABYC7oXAADQC7qZAACmAAAQAABkC72hC7vjAABYC71VC7yZAACuC70XAADCAAAQAABkAABWC7_VC76TAAA-C7-hC79jAABYAAF8AABWAADiC8QLC8PlC8OdC8JTC8GVAAA-C8IjAABaAABkC8LjAABaC8NVAADEAABkAAAuAABcC8aVC8ZjC8YZC8VTAAA-C8XhAABYAABWAABoAAF8AADiC_PTC90hC8tdC8oVC8hLAADEC8jNAAGAC8llAACEC8nnAAEIAAFsC8qnAAEIC8slAACEAAFsC9zZC9KLC85VC8yjAABUC80NAAAeC82RAACuC84XAADCAADMC9DjC88nAAEAC8-pAAGcC9ARAACkC9ClAABaAABcC9FnAAEAC9JlC9IXAAEUAAFuAAFsC9eNC9NnAAEAC9ZRC9QVAAHWC9UpC9TfAACKAACAC9YXC9XlAAEUAAFsAAFuC9dXC9clAAEUAABcAADMC9qRC9pVC9ijAABUC9knAAEAC9oXC9nlAAEUAAFsAAFuAADiC9ypC9xXC9unAAEAC9wlAAEUAABcAADMAAAuAACMC-apC93jAAGcC-LVC96dAAFEC-CNC99XAAF-C-BRC-AZAAHWAAAQAADMC-KZC-JLC-GRAACuC-IXAADCAADMAAHmAACMC-ZZC-QNC-PrAADkAACQC-YrC-XXC-WdC-VLAABeAADiAACIAAD6AACQAAIaC-6VC-5ZC-gNC-fXAAF-AAEyC-oRC-jLAACuC-nnC-mjAAH0AAF8AACwC-4lC-3dC-sLAADEC-2XC-1fC-0tC-zjC-ynAAH0AACwAAF8AACyAACKAADMAAAuAABcAAGWC_OjC_NlC--LAABaC_MZC_LdC_KXC_JfC_ItC_HnC_GrAACUAAC6AACwAACyAAEwAAEyAAE0AAGWAAB4AABkDAnhC_apC_ZdC_UNAABgC_WLAABeC_YVAAFEAADiAACGC_8VC_7XC_eNAAF-C_qRC_hLAADCC_pZC_ofC_nnC_mjAAH0AAF8AAFoAACqAACsC_6lC_5dC_uLAADCC_4fC_3tC_2ZC_1jC_0nAAH0AAFoAAF8AABoAAFmAACKAAAuAABcAACoDAmjDARRDAQZDAPnDACLAAHODAOdDANfDAMXDALlDAKrDAJtAACUAAFmAAFqAAFkAACoAACqAACGAAFoAACsDAlXDAklDAVLAABaDAjNDAiZDAhfDAgtDAfdDAenDAdrAACUAAFqAAFoAACGAAFmAACqAACsAADiAABcAACoAABkDAvpDAqjAAGcDAuVDAtdAAFEAACGAABUAABWDCQBDBlNDA0LAAAeDBGVDA7jDA6ZDA5RAAHWAAAiAAAODBBpDBARDA_ZAAHWAAAOAAAiDBFZDBERAAHWAAAiAAAODBajDBZZDBKhAABYDBOTDBNRAAHaAAAiDBYnDBXrDBWlDBVRDBUpAABsAABWAAAiAAEcAABCAAEGAAAODBkpDBjRDBiZDBfTAAHaDBhhAABMAABUAAAOAAAiAABkDCPRDB8LDB7ZDBuhDBrpAABMDBtnAAGkAAEqDBwTAACmDB6rDB5dDB4XDB1jAAHgDB3VAACuAABUAAEkAAAsAAAgAAAODCOVDCJjDCIZDCBhAABYDCDTAAA-DCHdDCGnAAH0AAEqAAAsAAAODCNpDCMdAAFEAAAsAAF8AADiAAAiDEQTDC5hDCoNDCVLAAAeDCjVDCYjAABUDCepDCdlDCcRAABsAAAiAABaDCiZDChnAAEAAAEqAAAODCnZDCmnAAEAAAEqAAAODC4RDC3ZDCuLDCtnAAEAAAEqDC2VDCxjAABUDC1pDC0nAAEAAAEqAAF8AADiAAAOAAAiDDVNDC8LAAAeDDUjDC_pAAGcDDTZDDSnDDDVAAH0DDRRDDQfDDPXDDOdDDNlDDMrDDLtAACUAACyAABCAAB4AADEAADCAAEWAAAiAACwAAAOAAD-DEPRDDypDDxZDDwnDDfVDDcjAAGcDDeLAACuAAD-DDvLDDijAAGcDDurDDtdDDsXDDrfDDqtDDplAACUAAB4AACyAAEiAAD6AAAsAAAgAADiAACwAAAODEGLDEFZDEEnDEDrDECdDEBXDEAfDD_tDD8VAACuDD-jAAHgAABkAACyAAEiAAEkAAAsAAAgAACwAAAODEOjDENZDEMVDELnAAH0AACwAADiAAAOAAD-AAAiDEchDEbNDEaZDEZRDEWVAAHWDEYLAAAeAAGwAAAiAAAOAAFwDEoNDElVDEkpDEjRDEiZAAHWAAAOAAAiAABWDEnLAAAeAAGwAAFwDKrVDJSPDGnLDFyjDFPTDEwhAABUDE-pDEzNAAF8DE7ZDE2nAAHODE4RAACuDE6lAABaAABcDE9dAABSAACMDFKBDFBNAAHSDFHRDFEZAACuDFGXAADCAAAQDFJlAABaAABcDFOZDFNnAAHOAACwAAGWDFpBDFcpDFTNAAF8DFZZDFWnAAHODFYXAADCAAFuDFbdAABSAACMDFohDFfNAAHCDFlRDFiZAACuDFkXAADCAAAQDFnlAABaAABcAABWDFtpDFsdAABSAACGDFxhDFwXAADCAACoAABWDGQTDF7hDF2dAADEDF6pDF5lAAEcAACiAAFiDGPBDGIpDF_NAAHSDGBdAADEDGHZDGERAACuDGGXAADCAADMAACMDGKNAAHSDGORDGNZAACuAAFgAABOAABYDGgBDGXpDGUhAABMDGWdAADEAADaDGfhDGeZDGbRAACuDGdXAADCAADMAAFgAABWDGmhDGlpDGkdAADEAACGAAH-AABYDIbNDHeBDG9jDG8RDGzZDGupAAByDGwTAAHaDGyhAAHyAABWDG7dDG2TAAFCDG4hAAGCDG6pAABgAABWAACMAAA8DHFpDHAdAABgDHERDHDlAABsAACiAAA8DHJTDHIXAAE6AAGEDHdhDHcRDHbZDHarDHZnDHYdDHXXDHWfDHVlDHUtAACUAACWAACiAAFeAAGEAAFiAACYAAB8AAFgAAA8AABWDICTDHvhDHijAABUDHqpDHldAABgDHpRDHolAABsAACiAAA8DHuXDHtlAAEUAACiAAGEDH5pDH4RDH3jDH0ZAAByDH2lAABsAAB4AABYAAA8DIBjDIARDH_ZDH-nAAH0AACwAAGWAAA8AABYDIShDIRRDIKpDIJZDIIdAABgAACGAACsDIQjDIPZDIOnAAH0AAFoAACsAAH-AAA8DIapDIZRDIYjDIXZAAByAACsAABYAAA8AABWDJDpDI4TDIlhDIkdDIhjAABUDIjrAAESAAAUAAASDIxjDIwZDIvRDIqnAAH0DIuBDItdAAFMAAASAACwAAA8AAGGDI3BDI2rDI1dAAFMAAASAAAUAABYDJCBDI7hAABMDJBjDJAZDI_nAAH0AAFWAAGGAAHkAAD2DJRjDJMBDJLRDJKZDJJnAAH0AAFQAAGGAAA8DJQTDJPhAABUAAGQAAD2AAF8DKkNDJxjDJcBDJbZDJaRDJZLAACuAAAqAAAiAAAODJmTDJfhAABUDJlRDJkZDJjnAAH0AACwAAAOAAAiDJwRDJvZDJqpAAByDJuhDJtnAAH0AAEqAABWAAAOAAAiDKPpDJ8BDJ7LDJ6nDJ5ZDJ4RAACuAAAiAAAOAACYAAAqDKETDKDhDKCnDKBZAAEAAAAOAACYAABYDKOhDKNRDKMZDKLnDKKLAACuAAAqAACYAAAOAAAiAABYDKjLDKaBDKZZDKYnDKVTAAHSDKXhAAH6AABWAACYAAAODKiTDKhhDKgnDKfZAAEAAAAOAACYAABYAAH-AAAqDKqLDKpRDKoZAACuAAAOAAAiAAAqDMZPDL4jDLFLDK6pDKzTDKydAABSAABGDK5BDK2hAABMDK4rAAHIAABqAAA-DK-BDK9lAABaAABuDLETDLDhDLClAABaAABuAAGUAAA-DL3NDLkBDLjRDLMpDLLdAABgAABGDLQTDLPZAAHaAAC4DLihDLhZDLgfDLfnDLeXDLddDLclDLbrDLatAACUAAE2AABqAABuAABGAAC0AAFcAAC2AAC4AABWAAA8DL2TDLvhDLudDLtRDLqpAABgDLsnAAEIAAFcAAA8AABGDL1pDL0RDLzdAABgAABGAAA8AAGUAAA-AADiDMYpDMTTDL-NDL9dAABgAABGDMSLDMHhDMGXDMFdDMElAACEAACiAABGAAC0DMRBDMQZDMPrDMORDMNdAAFMAABGAABiAABqAAC4AABYAADiDMXhDMWBAABMAAA-AABUAABkDNNLDM0jDMzNDMoBDMnZDMmRDMhpAAF8DMjTAAHaDMlhAAHCAABWAAAiAAAODMyTDMvhDMuZDMtRAACkAAAiAAAODMxpAAF8AAGUAAA-AAE4DNETDNDZDNCpDNBNDNAnDM_RDM8hAAEADM-BAAHaAABYAAAiAACYAAE4AABkAAAODNMhDNLBDNKNDNJpAABMAABkAAE4AAA-AABUAAAqDRGPDQVDDPaBDObpDNwLDNpRDNcjDNXhAABYDNbZDNadAABSAAAAAADKDNgVDNfZAACuAADKDNoZDNlhDNknAAGkAAF6DNnTAACmAABUAADKDNvXDNuNDNtdAABgAAAAAAIOAADMDN0NDNzdAABgAAAADOaVDOFjDOEXDN5TAAA-DODZDN8hAABYDOCrDOBlDOAnAAH0AAFIAAFGAAB6AADKAADODOZXDOITAAA-DOYhDOXrDOWZDOVtDOUlDOTdDOSfDORnAACUAAF4AADIAAAAAAF0AAE8AADKAAFyAAHkAADOAADiDPZdDOoLDOnXDOgTAADQDOmlDOjVAADCDOljAABaAABkAAE-AADODPONDPNrDPMlDO7TDOuhAACEDO6XDO5tDOyVAAA-DO4ZDO3nDO2fAACUAADIAAFAAADKAAE8AADODPLXDPKhDPJtDPAjAABYDPIVDPHZDPGfDPFnAACUAAFAAADIAADKAABkAAE8AABWAADOAAE-AAAGDPYjDPXRDPWVDPTTAAA-DPVhAABYAABWAADiAAIOAAF8AAAADQUTDPlhDPkdDPjXDPglAACEDPinAAECAAFsAADOAAAADQTpDPqNDPprAADkAAB-DQGLDQFRDPwjDPvrAAHIAAB-DP0VDPzZAACuAADKDQErDQDZDQCnDQBdDQAXDP_fDP-lDP9tAACUAACyAAB4AADIAADOAAAAAACwAADKAAB-AAIODQSVDQRrDQQRDQPjDQOZDQNnAAH0AACwAADKAAHCAAIOAAB-AADiAABMAABIDRFVDQuLDQpjDQcpDQbdAABSAAAADQkTDQfhAABUDQjBDQiXAADCAADOAABMDQoBDQnXAADCAADOAABIDQtpDQsdAADEAAAAAAGcDRENDQ1pDQ0RDQzrAADkAAFyAAA8DRDjDQ-BDQ9RDQ8ZDQ7nAAH0AAFAAADKAAA8DRCTDRBhAABUAABMAABIAAGcAAAeAABADTqNDSdpDScRDSbZDRqVDRNjAAByDRjDDRWBDRRLAACuDRVnDRUdAADGAAAAAAEqDRchDRbTDRadAADGAAAAAABIDRiTDRhnDRgdAADGAAAAAACwAABIDRpnDRorDRndAADGAAAAAACcAACYDSaDDSJLDR4BDRvhAAGQDRxTAACmDR3nDR2rDR1lAABsAAFGAAB6AAEqDSITDR_hDR8jAACkDR-nAAEAAAEqDSBjAAF8DSHnDSGrDSFdAADGAAAAAAB-AACwAABIDSNTDSMdAADGAAAADSZBDSShDSRfAACKAADIDSYnDSXrDSWlAABsAAEcAABCAAEGAABIAABAAAAOAAAiDTfDDTUBDTTZDTSRDSpLDSonDSlTAACmDSnhAAGkAABWAAEqDS_jDSuVDStnAAH0AAEqDS-rDS9dDSyhAABYDS8nDS7tDS6lDS5XDS4fAACUAADIAADCAAEuAAEsAAEqAAAAAAAGDTRVDTQnDTPdDTOrDTFTAAA-DTNtDTMlDTLXDTKfAACUAADIAADOAABaAAE8AAAGAAAAAAEqAABkAAAiAAAODTeTDTdhDTcZDTbRDTanAAEAAAEqAAAiAAAOAABMAABIDTpjDToVDTnZDTmRDTlnAAH0AAEqAAAiAAAOAABAAAGcAABm"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 6, 9), (2, 6, 10), (3, 5, 8), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 8), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06632
