module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel06619MaskWindow011

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1408, 1920, 1984, 2016, 2016, 1792, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 144, 257, 258, 260, 296, 304, 514, 552, 560, 580, 584, 592, 1025, 1026, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[68, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [40, 80, 272, 288, 528, 544, 1040, 1056], [129], [130], [258], [132], [257], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24588, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25364, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065748, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145740, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2106132, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3146516, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3150100, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4376, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6168, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨24778, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105546, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25554, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27156, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨24960, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2105728, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨792, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105513, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9408, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨2106378, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨850, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨916, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3146112, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨3392, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5440, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨14356, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨17728, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨34624, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196704, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨30897, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105356, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196937, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1114272, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2171040, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2234386, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1202194, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2168849, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2106688, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨7186, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5138, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4203276, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9548, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨2169012, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1196352, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨330, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196611, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨3277120, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2180099, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1114117, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨196774, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨2180262, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨9222, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨41856, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50194, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2180658, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2183712, ⟨[(0,8), (4,8), (3,9), (4,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17418, ⟨[(1,7), (3,7), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41170, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2196000, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2165280, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162697, ⟨[(0,7), (3,7), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27264, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4202516, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨817, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40980, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨524593, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2165381, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2700, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨9317, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081364, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5242900, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨2170885, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨524568, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41368, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4202904, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9610, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50752, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2195473, ⟨[(3,6), (4,6), (0,7), (4,7), (0,10), (3,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2180689, ⟨[(0,7), (4,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2196035, ⟨[(3,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082240, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3082, ⟨[(1,7), (3,7), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5386, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2180192, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1123424, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨9812, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114214, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨2195570, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3363, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10252, ⟨[(2,7), (3,7), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3462, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1124361, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393507, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1310732, ⟨[(2,7), (3,7), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1188864, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨393606, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327689, ⟨[(0,7), (3,7), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49176, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2584, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2230848, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨280128, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2245632, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨2228234, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49738, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨4203392, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10130, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2249280, ⟨[(1,8), (4,8), (3,9), (4,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2228824, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49705, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨17513, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2163256, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨561, ⟨[(0,7), (4,7), (0,8), (4,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1126944, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114676, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12837, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1198656, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5510, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2601, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨1179749, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1212992, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1180244, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5696, ⟨[(1,8), (4,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1320041, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2129944, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130473, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨524692, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34004, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196805, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨3670602, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (4,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨200069, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨214405, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨202117, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3211370, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1189898, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1130602, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1179654, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨29258, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (4,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨2634, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨1130505, ⟨[(2,6), (3,6), (0,7), (3,7), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1192512, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1123331, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨42762, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1179840, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨660480, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨1065253, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨7133184, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4259857, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589841, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33810, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081984, ⟨[(2,6), (4,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1573504, ⟨[(2,8), (4,8), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨656006, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5243520, ⟨[(2,6), (4,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨262680, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4325394, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393226, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655378, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨660, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41542, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24902, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4326022, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5766, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34438, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨526360, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨680198, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨266264, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786456, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417798, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨41740, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12556, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655626, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6291480, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3177, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393321, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5233, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228329, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082149, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082374, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [130]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1130784, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨199968, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨241958, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨238374, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10772, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197426, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352261, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨614661, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,10), (4,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨205829, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2162794, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41765, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24869, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655680, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393536, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327968, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨590112, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589938, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327786, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4259954, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨527473, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7380, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2891796, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3932180, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397524, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨527572, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4500, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228544, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3670292, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179980, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨1064972, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3146054, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨18008, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34368, ⟨[(1,8), (4,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20504, ⟨[(3,7), (4,7), (3,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199689, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨214025, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201745, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨230417, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33905, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655473, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4325489, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065990, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨396288, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨5243660, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨551089, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2631857, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨811185, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2891953, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨658432, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨231200, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨231177, ⟨[(3,5), (4,5), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196906, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨2262784, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨3276, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393420, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5332, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2228428, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327852, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201908, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162860, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1130819, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1213219, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4210712, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655572, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4325588, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17612, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨34840, ⟨[(3,7), (4,7), (3,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨230580, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590004, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199852, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4260020, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨214188, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2106659, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨27206, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3148806, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨595141, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨4260384, ⟨[(0,8), (4,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4401, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24745, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1065162, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨595040, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨4434, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨524626, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BeuJAl7HAMiFACfRAAGTAAAiAA6NAAJPAAA4AAvpAAMDAABeAAOrAAAGAAQdAAGoAASjAAGmAAgXAAVZAAAOAAdhAAYBAABmAAanAACYAAcVAAAyAADUAAfVAAAyAADUAAohAAnVAAkBAABmAAmbAABYAACAAADUAAuLAAtVAAsBAAAwAABgAADUAAB8AAxDAABeAA3bAA0ZAAAOAA2nAACYAAE2AA5nAACYAAE2ABcbAA9PAAA4ABXpABArAAAGABCdAAAAABUVABFDAABsABHZAAAOABPhABKBAABmABMXAAC8ABOjAADGAADQABTLABSjAADGAADeAAB0ABWZAAAOAAD8ABZZAAAOABbfAACGAAE0ACSpABfrAAAGACHVABoDABjZAAAOABljAAEYABndAAB2AADeAB6hABrBAABmAB5LABuPAAA4ABwdAAFuAB4XABznAACYAB1ZAAAOAB3jAAFwAADeAACAAAASACCLAB9ZAAAOAB_BAAAwACBfAACQAACoACEZAAAOACGdAAGoAAB0ACJdAAGoACNhACMPAAA4AAAmACRLACQZAAAOAAD8AACwACUPAAA4ACeVACdjACaDACZnAACYAAE2ACcnAACYAAE2AAEmAAAmAHrNAFoPACjTAAFEAEfVACmDAAAcADYLACpBAACUADBjACshAAA-ACuXAAHYACwpAAEmACydAAHwAC0lAAHaAC2rAAHeAC4bAAAmAC6ZAAHcAC8fAAEGAC-nAAHsADAtAAHuAAEsADXhADEbAAAmADGXAAHYADIpAABGADKdAAHwADMZAAHcADOrAAHkADQlAAHgADSfAAEGADUnAAH2ADWtAAH6AAEsAABgAEShADxjADcBAAEIADeXAAHYADgpAAEmADidAAHwADklAAHaADmrAAHeADobAAAmADqZAAHcADsfAAEGADunAAHsADwtAAHuAAEsAEHBAD0bAAAmAD2pAABmAD4XAAHYAD6ZAAHcAD8fAAEGAD-tAAEuAEAlAADKAECdAAHwAEEnAAEwAEGrAAB-AAEsAEJXAAHYAELdAAHwAENfAAEGAERlAEQpAADEAAHoAADCAEUXAAHYAEerAEXjAAHeAEZpAAAGAEbbAAAmAEddAAHwAAFuAAB8AFFjAEuhAEjLAAA-AElDAAAcAEnBAAEIAEprAAHeAEtXAEsbAAC8AAH-AAC6AEwDAAAcAE8LAEzBAACUAE1pAAEmAE7bAE4rAABCAE6dAAAAAABkAAEiAE-rAAHeAFCdAFBlAAHaAAGKAFElAAHaAAGKAFVhAFOrAFJLAAHkAFLbAABCAFNpAAAGAADGAFUdAFRpAAGoAFTbAAAAAADGAADUAFjLAFcbAFZdAAAAAFbrAABCAADUAFipAFfdAAGoAFhrAAAGAADUAADGAFnXAFmfAAHyAAHQAAFwAGWTAFrDAACmAF7bAFuXAAC8AF4pAFxVAAC0AFzrAAAGAF1jAAD6AF3dAAAAAADUAF6rAABCAAAuAGVrAGKhAF_BAAB-AGJdAGCpAAAGAGEVAAGsAGGXAADOAGIjAADgAADGAAAeAGMpAAAGAGULAGPBAADoAGTVAGSdAAGsAAAeAAEiAABGAAAgAHipAHfbAGsDAGbVAABsAGdjAAEYAGjhAGgrAAAGAGidAAAAAADUAGlrAAAGAGnXAAC8AGrLAGqdAAAAAADUAAB8AG-BAGvhAABmAG5LAGyVAACOAG0rAAAGAG2jAAD2AG4dAAAAAADUAG7rAAAGAG9XAAC8AAB8AHArAAAGAHCdAAAAAHEXAAC8AHYhAHNVAHIlAADEAHKLAACyAHMjAADGAADCAHXjAHQfAACGAHSlAADEAHUtAACCAHWLAAA-AAC6AADUAHeLAHdVAHcjAADGAABgAABkAAB8AHhdAAGoAAAeAHmbAHlfAACGAACqAHqfAHprAAEAAAAgAABuAMNVALejAIfDAHwXAACsAHypAAEYAH0rAADWAIePAILhAH4BAABgAH6dAAB2AH8LAABoAH-TAAFEAIAZAABUAICbAABsAIElAAFAAIGfAAEyAIInAAFCAIKtAAE-AAEsAINTAAFEAIPdAAB2AIdLAISZAABUAIUbAABsAIWlAAFAAIYfAAEyAIanAAFCAIctAAE-AAEsAAB8AAAuAJ1hAI8BAIjbAAF-AI5PAImLAACUAIoXAAGyAIqpAABmAIsdAAG0AIulAADKAIwrAAB-AIyZAAG2AI0fAAG4AI2nAAEwAI4tAAEuAAEsAI7rAAB-AAAgAJMXAI_bAAC8AJDPAJCLAAH4AAASAJFTAADOAJJpAJIdAAGoAAAeAJLfAAHyAABuAJWpAJVLAJQPAABGAJSbAADGAJUdAAGoAAAeAAASAJoPAJnLAJarAAHkAJcdAAH8AJelAAHgAJgtAAH6AJiZAAHiAJkfAAH0AJmnAAH2AAEsAAASAJ0rAJvTAJsdAADUAJubAABCAAAeAJxbAABCAJzdAADUAAAeAAAuAKFbAJ4XAAC8AJ6pAADGAJ8dAAAAAKELAJ_rAABCAKDPAKCBAACUAAHmAAAuAAFuAKnpAKMTAKJPAAFEAKLrAAAGAAAgAKOrAAAGAKkLAKRdAAGoAKjPAKcXAKVlAADEAKXfAACQAKZnAAFQAKbBAACUAACoAKelAADEAKgfAACQAKiBAACUAACoAAAeAKmfAACQAAB6ALNPAKqTAAFEALILAK7XAKunAAFQAK4dAKxfAADMAKzZAAAQAK1rAADUAK3BAACUAACoAK6BAACUAAHmALFdAK-rAADUALAZAAGwALCBAACUALEfAADMAACoALHBAACUAAHmALMdALLZAAGwAADqAAFuALXTALWLALRXAADOALVdALUrAADUAAAgAAAeAABGALdLALcfALbdAADMAAAeAABuAABGALipALhrAAAGAAGiAMMrALlbAABCAL9TALyhALpLAADmALrBAAB-ALxDALuXAACsALwdAAB2AABcAAASAL8LAL1XAADOAL7dAL4fAADMAL6lAAE8AAGIAABcAAA-AMLPAMGhAMBBAAB-AMFdAMEfAADMAAD4AABcAMKdAMJfAADMAAD4AABcAAEmAABiAMRTAMQXAADOAAAyAMbjAMWbAMVfAACGAAA8AMafAMZrAAEAAABQAAA8AMhrAMepAAAGAMgfAAEAAAA8AAGiAUiDAN_RAMmNAABeAN0VANPjAM4BAMrhAABgAMtZAAAOAMvTAAAiAMxnAACYAMzrAADWAM1LAAAwAM3fAAEyAAB6AM6ZAAAOAM8nAACYAM-TAAAiANArAADWANIhANDLAAHUANHPANGbAACeAADuAACUANObANLPAACeANNpAADGAABmAACWANRZAAAOANTTAAAiANdBANahANXrAAB-ANZdAAB2AADeANcLAAAwAAA-ANnPANgbAACeANmpANjrAAAuANldAAB2AADeAAEgANzpANqdAAB2ANyrANxLANuXAACsANwbAAAoAACAAACUAADeAAEmAN2TAAAiAN8jAN5nAACYAN7ZAAAOAAD8AN-ZAAAOAAD8ASHNAOCTAACmAP2hAOtBAOGLAAASAOIjAABgAOiVAOLdAAB2AONrAAB-AOdPAOQXAACsAOSlAADKAOUbAAAmAOWZAABUAOYfAAEyAOanAAEwAOctAAEuAAEsAOhbAOgpAAEiAAAuAAAeAOkrAAB-AOsdAOpPAOofAADMAAHWAOrpAAEeAAAuAADUAPZLAOwrAAGAAPOPAPFVAO0dAAB2AO2jAAA-AO4XAACsAO6ZAABUAO8bAAAmAO-lAAGQAPAfAAEyAPCnAAGOAPEtAAGSAAEsAPHjAAA-APNdAPKpAABGAPMfAADMAAHWAADUAPYpAPRdAAEWAPXbAPUVAACyAPWjAAA-AADUAAAeAAAuAP1PAPodAPdVAAB2APjjAPgfAADMAPipAAEmAAFqAPlfAADMAPnbAAAUAAGCAP0bAPrVAAAmAPxjAPurAAAWAPwpAAEmAAEqAPzrAAAWAADUAAGEAACUAQ-LAQTVAP6BAAASAP8dAAB2AQEbAP_XAACsAQBPAAAmAQDrAAAoAACKAQSPAQHXAACsAQLjAQKlAAFAAAF6AQRlAQOZAABUAQQnAAFWAAF8AAF6AAAeAQrjAQWBAAASAQiPAQZrAADWAQddAQcpAAEmAABmAQhbAQgpAAEmAABmAACWAQkrAADWAQqbAQppAQoXAAEUAACKAAAuAAAgAQ1PAQybAQvdAAAUAQxrAAAWAADUAQ0BAAASAAF-AQ3BAAASAQ9bAQ8XAQ7ZAAAQAAEQAAEMAAF-ARsPARLdARCVAAB2ARIjARFrAADWARHfAADMAAB6ARKfAADMAAHQARjrARObAAAWARQjAADWARiBARdVARUXAACsARWZAABUARYfAAEAARcpARbtAAFgAAIGAADqARhXARgfAAEAAAHQAAFwAAGEARnVARmXAACsAAB8ARrjARqpAAEmAAFuAADUASGpAR7rARwjAADWAR2VARzdAAB2AR1bAAAoAAAeAR6XAR5fAAEAAAHQAAFwASFbASEXAR_VAACsASBjAAEUASDfAAHyAAB6AAB8AAAgAABGAUBVATWjASLXAACsASNdAAB2ASrhASQBAABgASSrAADWASmPASVlAAFAASbpASYLAABGASabAADGAAGEASlLASeZAABUASgtAAE-ASifAAEyASknAAFCAAEsAAEqASqbASppAADGAAAuAAAeAStrAADWATRLATAbASxlAAFAASzpAADGAS_PAS2ZAABUAS-BAS5fAAEyAS7nAAFCAS9tAAE-AAEsAABmAAAuATQPATDlAAFAATPBATGnAAFCATITAADoATKZAABUATMfAAEyATOtAAE-AAEsAACWAAAeATVTATUlAAE8AAGKAAB8AUArATZdAAB2ATvhATcBAAB-AToLATfTAADmATnpATiXAACsATkPAABGATmbAAAoAAAeAABcATupATrXAACsATtbAAAoAAGEAABcAT_LATyXAACsAT-pAT1bAAAoAT9PAT8lAT5TAAE8AT7nAAFWAAGGAAGIAAAeAABcAAA-AAGiAUNjAUGTAUFXAADOAAAyAUMfAUJrAADWAULdAADMAAA6AAA8AUdTAUYhAUXrAUSBAAB-AUULAADmAUWXAADOAAAyAAGiAUcLAUbXAADOAAAyAAA-AUhfAUgrAAEAAAGiAAA8AeGBAXJRAUmLAAAwAWChAVjVAVCjAUrNAABEAUtXAAGyAUvdAAG0AUxTAAAiAUznAACYAVBPAU2rAAB-AVAbAU5ZAAAOAU7fAACaAU9tAACcAU_lAADKAAEsAAIAAAAcAVETAAAiAVgPAVHrAAB-AVRdAVKNAAA6AVMZAAAOAVObAAAeAVQpAAEeAAEYAVbNAVUZAAAOAVWnAACYAVYbAAAmAValAADKAAFYAVfXAVeZAAAOAADeAADQAVinAACYAAE4AVlTAAAiAVzNAVojAABEAVqnAACYAVyPAVtrAAB-AVxdAVwZAAAOAAEoAADUAAE4AWBfAV2rAAB-AV4dAADMAWAjAV_PAV8XAAHyAV-bAACaAABsAAAcAADUAAGuAWETAAAiAW0NAWlPAWSrAWJjAAGiAWLbAAAgAWRVAWOZAAAOAWQpAAAuAADqAABsAWYVAWVZAAAOAWXdAAA6AAB0AWgdAWfXAWcZAAAOAWefAADMAAB6AAB8AWkjAWjZAAAOAAB0AADUAWzjAWsVAWprAAGiAWrXAAAyAAB8AWurAAGiAWypAWxdAABcAABqAABGAABoAXIPAW_fAW4dAADMAW6rAAEAAW-VAW9XAAHyAAB8AACwAXHVAXGjAXFrAXEbAAAgAAFGAAB6AAA-AAGuAAAcAcxNAaqVAYPLAXOTAADoAXujAXRhAAA-AXTXAAFiAXlPAXWdAADkAXYrAAFoAXalAAFkAXcZAAFmAXebAAAmAXgfAAG6AXinAAG8AXktAAG-AAEsAXndAADkAXtbAXqpAADGAXsfAAG6AACqAAAeAYCPAXxdAADkAX3hAX0bAAAmAX2nAAEwAAFSAX5XAAFiAX7bAAAmAYBlAX-ZAAFUAYAnAAFWAAFSAAFYAYOpAYFdAADkAYNbAYIhAACyAYKXAAFiAYMlAAD-AADIAAAeAAEYAZthAZKjAYvTAYUdAAGsAYWXAADOAYYrAAB-AYaZAAD8AYmPAYdpAAEmAYflAADKAYhfAAGuAYjnAAEwAYltAAEuAAEsAYofAAGuAYqlAADKAYubAYtpAADGAAAuAAAeAYxXAAGyAYzdAAG0AZDPAY2rAAB-AY4ZAAG2AY6lAADKAY8bAAAmAY-fAAG4AZAnAAEwAZCtAAEuAAEsAZJbAZGpAADGAZIfAAG4AACqAAAeAZYTAZNdAAGsAZPlAADKAZRrAAB-AZXPAZUXAADOAZWbAAAmAAFYAADIAZkPAZbrAAB-AZfdAZepAAEeAAEYAZhlAADKAZjbAAAmAAFYAZspAZndAAEeAZrbAZqlAADKAADIAAAeAAEYAZ_TAZwdAAGsAZ6jAZ5pAZ0XAADOAZ2PAAEmAZ4bAADGAAAeAAFuAZ-PAZ9lAAE8AAGKAABoAadPAaMjAaFXAaEnAAFQAAGMAaLrAaIdAADUAaKpAAEmAAFuAAB8AaUdAaPfAADMAaRZAAGwAaTbAAAmAAFyAaWbAAAmAacfAablAaanAAFWAAFSAAFYAAF0AappAaojAalrAaidAADUAakbAADGAAAeAanbAADGAAAgAABoAABGAb0jAbBLAauTAADoAa6PAaxhAAA-AazrAAFoAa3dAa2bAAIKAABsAa5pAAEmAAHAAbAfAa9rAAEAAa_XAAHyAAC-AAFOAbXhAbErAAB-AbOpAbHPAAEmAbNXAbKTAADOAbMbAADAAAAgAAC-AbWPAbVXAbUdAbTfAADMAAFsAAHAAAICAAAuAblTAbepAbbPAAEmAbdXAADOAAC-AbgrAADgAbkPAbjXAADOAAICAAAuAbtPAbopAAEmAbsdAbrfAADMAAFsAAFuAbzpAbyZAbxXAAAQAAC-AADyAABGAcePAb9hAb4rAAB-Ab8pAb7dAAEeAADUAAEYAcXLAcKXAcBTAADOAcFdAcEbAAIKAABsAcJbAcIrAAAkAADUAABsAcOdAcNbAAIKAABsAcWpAcRTAADoAcVrAcUbAAAkAABsAADUAAEYAcdXAcaTAADOAccfAAHyAAHQAAFwAciTAchXAADOAAC-AcwpAcphAcoXAcnZAAAQAADyAAC-AcvLAcuZActXAAAQAAC-AADyAABoAAEYAd7VAdojAc_hAc2rAAB-Ac4XAAGyAc6dAAG0Ac-bAc9pAADGAAGqAAFIAdXLAdCTAADoAdWPAdJdAdGbAAIKAdIfAADMAAFGAdVbAdMrAAAkAdSXAdPnAAFQAdRpAADGAAGqAdUpAADGAAGqAAFIAAAcAdnpAdgTAdbXAADOAdfPAdelAAE8AAGKAAAcAdibAADGAdmdAdlfAADMAAFGAAFIAAC2Ad6rAdrhAAB-Ad5LAduTAADoAd4PAd1dAdybAAAkAd0fAADMAAFGAd3bAAAkAAFIAAAcAAA-AAGiAd_TAd-XAADOAAAyAeFPAeEdAeDfAADMAAA8AAA6AAAcAg2RAeJTAAAiAfnNAfCjAenVAeOrAAGiAeQnAACYAeSZAAAOAeahAeVLAAA-AeZPAeYbAAAmAADuAACUAeePAedbAAAmAACWAemLAelpAeidAAA6AekXAAAyAACKAABmAACUAezpAeqrAABiAesPAAEmAewhAevZAAAOAAFMAeydAABcAABkAe7PAe6bAe3rAAAgAe5dAAAeAAHAAABsAfBhAfAfAe_nAACYAAE2AAE0AABmAfYVAfTPAfGbAAAmAfIZAAAOAfShAfLdAAA6AfNnAACYAfRLAfQpAABGAAEYAADuAABgAfXhAfWnAACYAAE4AABgAfgPAffbAfcrAAAgAfedAAAeAADUAABsAfmpAflhAfknAACYAAE4AABgAAEYAg1PAgKbAfrfAACaAgJVAgCjAfvrAAAgAgBhAfynAACYAgALAf1ZAAAOAf3pAABGAf5XAAFwAf7dAAAeAf9lAAGKAf_tAACcAAEsAAASAACoAgIhAgHpAgGLAABGAAASAAD4AABgAAGuAg0VAgjhAgiLAgPnAACYAgZdAgSpAABGAgUZAAAOAgYjAgXfAADMAAFGAAEYAghXAgcjAAFwAgeZAAAOAggpAABGAAEYAAIAAAASAgzjAgyrAgnZAAAOAgxLAgqdAADUAgwXAgtnAACYAgvfAAEAAAFGAAIAAAASAACWAABgAABsAAAcAkMNAhzTAhaVAg7dAAGsAhJjAhCpAg_PAAEmAhBbAADGAAAeAhILAhFrAADgAhHhAAA-AABmAAEqAhZhAhWLAhNrAADmAhRPAhQpAABGAAEYAhVbAhUpAACyAAAuAAAeAhYlAAE8AADCAABgAhojAhhpAhePAAEmAhgXAADOAAC-AhjrAADgAhndAhmXAADOAAICAAHAAhyhAhrXAADOAhxLAhwpAhvPAABGAAC-AAEYAAC6AABgAjhPAimLAiLhAiGVAh5jAAA-Ah_dAh8ZAAGwAh-pAABGAAEYAiBbAAAmAiFnAiElAAFWAAFYAAFSAiIjAAA-AiKpAABGAAEYAiljAiiVAiXXAiQnAAFQAiSbAAAmAiWdAiVrAADUAACWAAF8AibdAiapAAEmAABmAidbAAAmAihlAignAAFWAAF8AAF6AikpAAEmAABmAABgAjWhAjFdAiqfAADMAi4VAixjAiuZAAGwAiwbAAAmAADuAi3pAi0ZAAGwAi2bAAAmAADuAAEYAjEpAjDbAi8jAAEmAjCXAi_ZAAAQAjBnAAFQAAEoAAC6AABsAAFqAjVbAjUpAjJVAAAmAjTXAjMjAAEmAjSrAjPZAAAQAjRnAAFQAAEoAADUAAC6AAEqAAGEAjcbAjbpAjajAAEmAABgAABmAjgdAjffAADMAAGCAAGEAkLLAj8VAjxjAjspAjnbAADGAjrdAjqrAADUAAAgAAAeAjwfAjvrAAEAAAAuAACqAj7pAj2bAj1hAACyAABgAj6dAj5tAAHqAADaAAAeAAEYAkCjAkBfAkAXAAHyAAC-AAFOAkKpAkJbAkIZAkHXAAAQAAC-AADyAABsAAEYAACUAleVAlFjAk2dAkRrAADUAk1PAk0pAkjTAkWXAADOAkiLAkZtAAE6AkbZAAGwAkdfAADMAkfbAADGAkhhAABGAACWAAASAkzLAksXAknZAAAQAkpfAADMAkrbAADGAAFGAkuZAAGwAkwbAADGAkyfAADMAAFGAAASAAGqAAAcAlEbAk5pAADGAlDLAlCrAlBhAk-TAADmAlAPAABIAAAcAABmAAGqAAASAAFIAldpAlcPAlNTAlMLAlLhAABGAABgAAASAlbLAlarAlVdAlSfAADMAlUhAABGAABgAlZbAlYhAABGAABgAAFIAAGiAAASAAAcAAEYAlqjAlpdAloPAllTAlkXAADOAAAyAlnfAADMAAA8AAAcAAA6Al6pAl5PAlyTAlxLAlwhAABGAABgAAASAl4LAl3dAl2fAADMAAA8AAA6AAASAAAcAAEYBD3FAx-DAp3NAnYVAm3RAmCTAAAqAmEPAAAcAmYpAmHjAAEYAmPLAmKBAAASAmMhAAC2AmOrAAGqAAB-AmRrAAGqAmTfAACQAmXBAmWhAABmAAB6AAECAmmLAmbBAAASAmfhAmenAAGMAAE2AmhbAABsAmjZAAA0AmldAAA6AAEeAmobAABsAm2hAmxBAmsjAABgAmuZAAA0AmwfAAEyAAE0AmzZAAA0Am1dAAA6AAIKAABGAm5PAAAcAm7TAACmAnHpAm-bAABsAnELAnBBAAASAnDfAACQAABuAnGfAACQAABuAnPLAnKBAAASAnMbAABsAnOfAAEyAABuAnXhAnSbAABsAnWBAnVfAAEyAABuAAAwAABGAn-jAnjRAncTAAAqAnePAAAcAngpAAEYAninAAFCAAE2AnlPAAAcAnnpAAEYAnpTAACmAn5LAnshAAA-AnwbAnvtAACCAAE6AnyBAAASAn4rAn3fAn2tAAE-AADaAABuAAAgAn9hAn8BAABgAAAwAABGAo0RAoBTAAAqAodhAoKLAoFnAAGMAoHpAAC2AoJPAAAcAAE2AoWpAoNrAAGqAoPBAABmAoRPAAAcAoVbAoUfAACGAAECAAAkAoYPAAAcAocbAobnAAISAAE2AADGAofPAAAcAorpAoirAAGqAoqBAolLAAASAopbAoofAACGAAB6AABIAAB-AovBAouLAAASAABGAozbAoydAAFIAAEeAADGApShApBLAo4PAAAcAo6TAACmAo8pAAC2ApAbAo_fAACGAACqAADGApLbApETAACmApKBApHfAACGApJrAACWAAHWAAAwApNPAAAcApRBApQpAABmAADGAAAwApmLApVBAAASApbbApYTAACmApafAACGAAHSApdPAAAcAplpApkrAphTAACmApjfAACQAABuAAAgAADGApoTAACmAp2BAprPAAAcAp1pApwbApvfAACGAAHQAp0rApzfAACQAABuAAAgAABGAAAwAt7VArmjAp7pAAEYAq1PAqWRAp_TAAAsAqLhAqCBAABgAqELAABoAqGZAABUAqIbAABsAqKXAAC-AAD0AqNZAABUAqPbAABsAqVLAqSBAACUAqUXAAC-AADAAADqAqchAqZBAABgAqbLAABoAAAwAqeTAAFEAquLAqhbAABsAqjBAACUAqtXAqmZAABSAqsdAqpfAABwAqrlAAHCAADKAAEeAADAAq0BAqxZAABUAqzbAABsAADqAAAwAq3bAABsArPhAq6BAABgArITArDLAq-RAAF4ArCrArBdAAByAAAeAAAgArHrArGdAADUAAIKAAAkArMRArLnAAFCAAE2ArOfAAEyAABuArlLArcBArXRArUTAACEArWnAACIAAE2ArZTAADoArbfAAEyAABuArkXArjrArgZAABKAridAADUAAEeAAB-AADAAABGAtCRAsJPArqTAAAsAr6LAr1pAruhAABGArwZAABUAryrAAAuAr0BAACUAAB-Ar3bAABsAr5ZAABUAAEgAsEpAr9rAAAuAr_fAACQAsDBAsChAABmAAA-AAECAsGZAABUAsIbAABsAAEgAtBpAsgBAsdLAsOTAACEAsQhAABmAsSfAACQAsUZAABUAsWdAAEqAscrAsZbAABsAsbXAAC6AACAAADeAsfhAABmAAA-As0rAsjfAACQAslTAAAKAsxLAsoZAAAMAsqnAAGkAssbAABsAsudAAHAAswXAAICAACAAszXAAICAAD0AtALAs3fAACQAs_hAs6TAADsAs8dAAFuAs-ZAABUAADeAAB-AAFoAAEmAtipAtRhAtGBAABmAtQLAtJTAADsAtLfAACQAtNPAABGAtPbAABsAABuAAAwAtTfAACQAthLAtWbAABsAtaPAtZBAACUAABEAtgrAtfTAteBAADoAABEAABuAAAgAAA-At6PAtlTAAFEAt1hAt0rAttBAtqbAABsAtsdAABkAABcAtzLAtwbAABIAtyZAABUAAEgAAAwAABiAt5LAt4BAACUAABEAAA-AAEmAwrRAuuTAt_PAAAsAuXLAuCBAACEAuKhAuFpAADsAuJbAuIjAAF4AAEmAAAmAuWbAuRjAuOpAAEYAuQdAAACAAEeAuVpAuUrAAAIAAB-AAEmAAAmAutbAuijAubpAAEYAuhhAueBAABgAugdAAACAADkAABGAuqBAuphAumrAAAIAuodAAACAADUAAA-AusrAAAIAAFoAAAmAvmjAvJLAu-PAuzhAABoAu1BAACUAu3pAAEYAu7bAu6dAAAeAAEeAu9lAADIAADKAvApAAEYAvEBAvDnAACIAAE2AvIbAvHfAACGAAE0AAAmAvLpAAEYAvdhAvOBAABgAvYPAvXdAvSbAAAeAvWXAvVZAAGgAAD8AAD0AADkAvcbAvbfAACGAAE0AAAmAvlPAvkbAvhdAAAeAvjrAAAgAACwAACyAABGAwMpAv9LAvyhAvrPAABGAvtBAABmAvvdAAFuAvxfAACQAACgAv2BAv1ZAAIIAAD8Av8rAv5PAAAuAv7fAACQAAGuAAB-AwHrAwCBAwBhAABmAAA-AwGXAwFZAAAMAAD8AAD0AwLBAwKhAABmAAA-AAFoAwqPAwbLAwabAwRBAACUAwXhAwUnAAEEAwWZAAGgAAD8AwZdAAAeAAEeAADGAwphAwkBAwjbAwgdAAAeAwirAAAgAADUAADGAwobAwndAAAeAADkAADGAAA-AAEmAxbjAw-TAwvPAAFEAw9bAw2hAwzBAABgAw1XAAF2AAAyAw6LAw5XAAF2AAAyAw8pAAEYAABGAAAmAxafAxBbAACGAxZPAxIhAxFBAABgAxHLAABoAAAwAxWLAxLpAACQAxNBAACUAxVdAxUXAxTZAxSrAABKAABQAAA0AAAyAAA6AxYpAACQAACyAAAmAAA8AxvTAxqhAxjpAxgLAADsAxiBAABmAAAwAxprAxobAxnXAAF2AAAyAADGAABiAxuLAxtBAADoAABEAAA-Ax5pAx0hAxzfAACQAAA8Ax4LAx3fAACQAAA8AAA-Ax9fAx8bAACGAADGAAA8A-cRA5XNA1wVAzHTAyEPAAAsAyojAyHpAAD6AyRLAyKBAACEAyMhAAA-AyObAAC0AyQdAAA6AAEeAyTbAAC0AyVrAAGiAynhAymBAyZZAAA0AybfAAA8AydnAAEwAyflAAGIAyhXAAAyAyjdAAA6AyltAAEuAAEsAAAkAABGAyqbAAC0Ay4BAytLAACEAyxpAywrAAAKAADWAy3hAy0fAAA8Ay2XAAAyAAEUAABGAzGhAzDLAy8pAADsAy-fAAA8AzAZAAA0AzCXAAAyAAEUAzFdAAA6AAIKAABgA0JjAziPAzXhAzMBAAEIAzOLAAA-AzQZAAA0AzSnAAEEAzUrAAGiAzWfAAEGAAECAzZZAAA0AzbrAAGiAzfLAzeBAACUAAB-AzhXAAAyAAB8Az2pAztBAzmLAAD2AzorAABiAzqhAABmAzsXAAAyAAB8AzvrAABiAzzLAzyhAAA-AAB-Az1bAADGAAAkA0ALAz7BAz6nAACIAAE2Az9hAAA-Az_nAAGGAAE2A0IhA0FBA0EnAAEwAAE2A0HXAAAyAAD0AABGA0nPA0aLA0NBAACUA0ZhA0QbAAAmA0SZAAA0A0UnAAEEA0WpAABGA0YXAAAyAAEUAABgA0mrA0dbAAAgA0fZAAA0A0hpAAAuA0lhA0kXAAAyAAEUAADqAADWA1PBA06LA01pA0shAABmA0uZAAA0A0wbAACOA0ydAAA6A00XAAAyAACAA03bAACOA05nAACIAAE2A1GpA1FrA0-hAABmA1AbAABQA1CZAAAMA1EtAACSAAIGAADWA1OhA1LbA1KrAABQAADWA1NXAAAyAAEUAABGA1vhA1kpA1dLA1crA1VbAABQA1XdAAA6A1ZnAAGMA1bXAAAyAACAAADWA1jrA1gbAABQA1idAAA6AAIKAADWA1obA1nrAABQAADWA1sLA1rXAAAyAAEUA1uXAAAyAAD0AABgA30jA2LpA10TAAD6A12rAABiA18LA15BAAD2A17hAAA-AAB-A1-PAAEmA2GhA2BBAABmA2FbA2EfAACGAAECAAAkA2KbA2JfAACGAAB6AAAoA3BPA2qbA2PTAAAsA2bBA2SLAACUA2UhAAEIA2WrAAAgA2YnAAEEA2atAACCAAIGA2nhA2eLAAA-A2gnAAEEA2mXA2jZAAA2A2ldAAAeAAB2AACsA2prAAAgAAB-A22BA2tLAACUA2vnAAEEA2xTAAAsA2zhAAEIA21rAAGiAAAoA3AhA25LAAA-A27TAAAsA29nAAEEA2_rAAGiAAAoAAEiA3XBA3ILA3FTAACEA3HnAACIAAE2A3WhA3TbA3MrAACWA3OnAAEwA3STA3RXAAF2AACsAAE2A3VrAAGiAAAoAABGA3rhA3iTA3dbA3cXAAF2AACsA3fLAAA-A3hrAAGiAAAkA3kLAAA-A3obA3nfAACGAAE0A3qrAAGiAAAkA3zbA3wTA3vrAAAIAAB-A3yrAAGiAAB-AAEiA4eBA4RbA3-TA35PAAAsA37LAACEA39rAAAIAADWA4QrA4BPAAAgA4DhAACWA4LpA4GnAAGkA4KXA4JZAAAMAAEoAACsA4PnA4OLAACIAABGAAE2AADWA4dpA4crA4VTAAAKA4XnAAGkA4ZhAABmA4bZAAAMAAEoAAAoAADGA5WhA4pPA4iTAAAsA4orA4lpAAAuA4nbAAAgAADGAADWA49bA4uTA4trAAAIAADWA44pA43rA4ynAAGkA42XA41ZAAAMAAEoAACsAADWA48XA47fAACGAAE0AACsA5VpA5UrA5JLA5CTAAAKA5EnAAGMA5IXA5HZAAAMAAEoAACsA5TdA5SXA5NnAAGkA5PTAAAEA5RZAAAMAAEoAACsAAB2AAAoAADGAABgA6lTA5aPAAAsA6CLA5dBAACEA5xhA5gpAADsA5obA5jXAAF2A5njA5mdAAACAAIMAAEmA5wVA5vjA5urA5tdAADUAAAUAAAWAAEmAAAmA51bA50rAAAIAAB-A55pA54rAAAKAAAWA6BVA6AjA5_dA5-rAADUAAAWAAAUAABgAAAmA6UbA6PhA6OBA6HrAAAIA6JdAAACA6NjA6MVAAF-AAB2AADWAAASA6TpA6SrAAAIAAGAAABGA6YpA6XrAAAKAAAWA6khA6jBA6iVA6hjA6grA6fdAADUAAAUAAAWAAEmAAAmAAASAABGA8nhA7iBA7PPA6qLAACUA7AVA61jA6ubAAF-A6wZAAEQA6ynAAEEA60dAAEOAAEaA6_rA64pAAAuA66bAAAgA6-XA69ZAABOAAEgAAEUAADWA7KrA7DbAAAgA7FpAAAuA7JjA7IZAAGgAAD8AADGA7OdA7NbAAAeAAAoAAB2A7RpAABmA7bbA7ajA7VVAAF-A7ZdA7YnAAEwAAE2AAB2AAEmA7hjA7gVA7fnAAEwAAE2AAAmAAEmA8mLA8JPA7mpAABGA74VA7tjA7qnAAEEA7sXAAFwAAEcA7xbA7wrAAAgAADWA7znAAEEA73XA72ZAAGgAAEgAAEUA7-bA77nAAEEA79rAAAgAAEKA8IjA8BnAAEEA8HdA8GXA8FZAAGgAAD8AACsAAB2AADGA8ZpA8WVA8TbA8OjAADGA8SrA8RlAAGKAAFAAADWA8VdAAFuAAAUA8YdAAFuAAB2A8ljA8eVA8dnAAGMAAE2A8kdA8jbA8ifAACGAAE0AAAmAAB2AAEmAAASA9_LA9YpA9LrA8sPAAAuA9CVA87bA8wjAADGA86BA8znAACIA81ZAAAMA83dAAEqA85fAACGAADYAABgA9BdA8-BAAEqA9AjAADUAABgAAAUA9KdA9FBAAEqA9JXA9IZAAAMAAD8AACsAAB2A9XBA9OdAAEqA9WVA9VjA9SbAADGA9UPAACUAAAUAADWAAB2AAB-A9sPA9bBAACUA9rjA9mVA9lrA9gbAAAgA9kXA9jdAADUAAEeAADAAAB-A9qdA9pbAAAeAAEiAAB2AABgA92bA91jA90dA9xBAAGEA9zfAACGAAE0AAIMAAEmA9-VA99jA98dA97rAADUAAAWAAAUAAEmAAAmA-brA-QpA-LVA-KjA-FbAADGA-HdAADUA-JPAAAuAAAUAAA-A-PBA-OZAAAMAAD8AAASA-aPA-TbAAAgA-ZVA-YjA-XdAADUAAEWAAA-AACyAABGAAGABD2NBBjVBAGjA-7PA-iTAAFEA-0LA-lhAAA-A-nBAACUA-ppAAEmA-rbAAAmA-zXA-unAAGeA-wZAAGWA-ylAAHCAADKAADAA-4hA-3BAAEIAAAwA-6nAAHsAAGMA_VTA--bAAC0A_KLA_BBAADoA_DhAAA-A_FpAAD6A_JrA_IdAADUAAAeAAAgA_MpAAD6A_UhA_TBA_SrA_RdAACkAAAeAAAgAAAwAABGA_vBA_ehA_ZbAAF-A_bpAABmA_dfAAG4AABuA_mLA_hbAACOA_jpAAD2A_lfAAG6AABuA_upA_pbAADGA_trA_stAACSAADaAAAgAABGA_3bA_ypAADGA_2LA_1fAACGAACqAAAwBAFLA_-pA_9rA_8dAADUAAAeAAAgBAAhAAA-BAErBADdAADUAAAeAAAgAAAwBA0BBAVLBAKPAACUBAMTAADoBAObAACOBASpBARfAACQAABuBAUfAAG6AABuBAzhBAgbBAZTAAC0BAbPAAAmBAdpAABmBAfrAACWAAAuBAmPBAjTAAFEBAlnAAEwAAFeBAopAABmBAuTBAtrBAsdAACkAAAeAAAgBAyrBAxfAACiAABuAAAgAAHUBBiLBA_PBA-hBA5TAAFEBA7bAAAmBA9nAAH2AAFeAABgBBJTBBCbAAC0BBIhBBHrBBGdAACwAAAeAAAgAABgBBVpBBObBBNhAACyAABgBBUrBBThBBSdAACwAAAeAABgAAAgBBZbBBYfAACGAACqBBhrBBghBBffBBedAACwAAAeAABuAABgAAAgAAAwBC9jBCCPBBvBBBoLAACUBBqhAAEIBBsTAAFEBButAAHuAAIGBBxpAAEmBB1hBB0LAAA-AAAwBCBbBCALBB_dBB-XBB7TAAAaBB9ZAAA2AACuAACsAAB2AAAwAAEiBC8bBChpBCGTAAD6BCOBBCJhAABmBCLLAAD2BCNtAACCAAIGBCgLBCRhAAA-BCTfAACGBCfrBCelBCXnAAGYBCZtAACCBCdXBCcZAAA2AACuAACsAADKAAB-AAAwBCvTBCqLBClBAADoBCnhAAA-BCpXAAF2AACsBCuhBCtXAAF2AACsAABGBC3hBC0BBCzfAACGAACqBC2fAACGAACqBC7LBC6fAACGAACqAABGAACeBDhhBDWbBDDBBDCrAACWAADWBDVLBDITBDHXAAF2AACsBDMPBDLrAABIAADWBDSpBDRXBDQZAAA2AACuAACsBDUfAACGAACqAAAwBDgPBDbLBDapAABGAADGBDfBBDepAABmAADGAAAwAACeBD1BBD0LBDxbBDwXBDnTAADoBDpPAACUBDtpBDsZAAA2AACuBDvfAACGAACqAACsBDzPAACUAACeAAHUAABgAABeBVrDBN8BBHVNBFoRBD9LAAASBElVBEATAAAqBEMjBEDhAABgBEFrAAGiBELPBEIZAAA0BEKbAAAmAABCAAHkBEUhBEPdAAA6BETbBESpAAEiAAGoAAAABEcPBEXbAAAmBEZZAAA0BEbdAAA6AAAABEkrBEfZAAA0BEjpBEiXAAAyAACMAABGAAHkBE5jBEwpBEpTAAAqBErrAABiBEthAABgBEvPAAEmAAHkBEyTAAAqBE0hAABgBE4PBE3rAAGiAAAGAABGBE7TAAAqBFRhBFIpBE_nAAEwBFHXBFErBFDZAABOAAEoBFGdAAHmAADUAAHOBFKnAAEwBFQPBFPbBFOrAAAgAAAGAADGAAE2BFdPBFYrBFVbAAAgBFXpAAAuAADGBFcbBFbdAAAeAADUAABCBFnpBFmXBFlrBFiZAAIQBFknAAISAAEoAAHkAACMAABGBFqLAAASBGghBFtTAACmBGRbBGApBFxVAAEiBFzjAABgBF1nAAEwBF_XBF6rBF5ZAABOAAEoBF-PBF9fAAB4AAHWAAA4AAHOBGQPBGDVAAAmBGFjAABgBGPrBGIfAAB4BGKnAAEwBGOXBGNZAABOAAEoAAHOAAAGAAA4BGfPBGUjAABgBGYVBGXfAAEyAAFaBGerBGdXBGcZAABOAAFcAAC8AABCAAA4BHUPBGjTAACmBGvbBGmVAAAmBGsjBGppAAEmBGrtAAE-AAHEBGufAAB4AAHQBHHpBGyjAAEmBG2VBG1fAAEyAAFaBHGXBHFfBHEtBHDZBHCdBHBlBHAnBG_rAAEsAABCAAGMAAGKAAAAAAFcAABWAAFaAAC8BHTdBHSrBHNVBHMZAABUAADqBHRjBHQtAAE-AABWAADGAAAGAAAAAAA4BKhVBI0jBHZhAABgBIHLBHoRBHdXAAC6BHnbBHgTAACEBHipAADGBHmPBHlrAAAgAAAGAACMAAC8BICbBHrpAADGBIBPBIAdBH5XBHwnAAFCBHyZAABABH0TAACABH2fAABwBH4lAAHCAADEBH7nAAFCBH9fAABwBH_rAADUAAAGAAGoAAA4BIGPBIFZAABUAAFcAAA4BItpBIKbAADGBIiPBIZTBIOnAAE2BIQfAAEyBIYXBITZAABSBIXRBIWrAAAuAABCAAFcAAC8BIhXBIcZAABSBIgRBIfrAAAuAABCAAFcAAC8BIsrBIrRBIqXBInZAABKBIpdAADUAAAAAAC8AAA4AABCBIzPBIydBIxrAADUAAAGAAGoAABGBJ8RBJTLBI4TAACEBJKpBJDhBJArBI9PAAAuBI_XAAC6AACMBJCXAAC6AADQBJFXAAC6BJJrBJIPAAAuAACMAADQBJSPBJRrBJObAAAgBJQZAABUAAEgAAAGAAEmBJpPBJebBJXTAADcBJdhBJarAAAgBJcpAAEiAAAGAAA-BJipBJhrAAAuAABCBJohBJnrBJmdAABkAAAAAAAGAAA-BJ7hBJ6pBJ5rBJufAACiBJ2XBJxZAABOBJzbAAEiBJ1dAABkAAAABJ4bAAEiAAC8AAHeAAEmAAA-BKgpBKfPBKOhBKBbAAEiBKNrBKKTBKFLAABGBKHfAACiBKJZAABUAAFcBKMfAACiAAFaAABCBKSTBKRLAADoAAA-BKeLBKbbBKarBKZnBKYlAAHMAAGIAAGGAAGiBKdZAABUAAFcAAA-AAA4AAGmBM5RBL2jBK9LBKmTAACEBK0PBKphAABgBKvbBKsdAAAeBKulAADCAADSBKzdBKyZAAIIAAD8AAAABK8dBK3hAABgBK7XBK6ZAAIIAAD8AACMAAHwBK_hAABgBLfPBLUTBLPpBLMbBLFfAABuBLHtAADaBLJrAAAgBLLdAAAeAACwBLOrAAAuAABCBLTbBLSdAAAeAAGoAACyBLarBLXbAAAgBLZpAAAuAACyBLedBLdbAAAeAABCAACwBLtTBLsbBLrpBLqdBLpXBLmZAABMBLonAAFCAAIOAAHYAAHwAABGAAAmBL1pBL0rBLzXBLyZAABKAAD8AACMAAHkAABGBMcPBMLTBL6LAACEBMGpBMDbBL-fAABuBMArAAAgBMCdAAAeAADUBMFrAAAuAABCBMKbBMJdAAAeAAGoAADGBMRrBMObAAAgBMQpAAAuAADGBMbdBMWLBMVbAAAeAABCBMahBMZbAAAeAABCAAA-AADUBMqLBMfTAACEBMppBMoXBMndBMkhAAFuBMmZAAIIAAD8AAHwAACMAAEmBM4hBM3pBM2XBM1rBMwZAABOBM0TBMznAAEwAAEoAAD8AAHeAAHYAAEmAAA-BNdjBNcbBM9hAABgBNbPBNKTBNBLAADoBNFpBNEnAAE2AAGMBNJdBNInAAFCAAGMAAA6BNadBNRLBNQZBNPXAABAAAAyAAA0BNZZBNYXBNXfBNWtAAE-AAIGAAA8AAAyAAA0AAA6AAA4AABYBN7PBN6pBNpTBNobBNjLAADoBNnhBNmnAAEwAAGGAAA-AABYBN5bBNwhBNvrBNunAAEwAAGGAAGiBN4LBN3dBN2XBN1nAAHGAAGGAAAyAAA6AAA-AABYAAGmAAA4BQyNBP3RBOkVBOBTAAAqBObhBOQLBOFjAAA-BONbBOIPAAAmBOKpAACyBOMnAAGMAAE2BOPdAAA6AAAABOUjBOTXAAAyAAD0BOaPBOXbAAAmBOZZAAA0AADuAACUBOjrBOejAAGiBOgbAABQBOidAAA6AAAAAAB-BO8jBOxpBOoTAAAqBOqrAABiBOuLBOthAAA-AAB-BOwPAAEmAACUBO7hBO0LAAA-BO2TAAAqBO6PBO5rAAGiAAAGAACUAABmBPihBPRLBPATAAAqBPCnAAGMBPKpBPFPAABGBPJXBPIZAAIQAAEoAACMBPQPBPPbBPOrAAAgAAAGAADGAAE2BPTTAAAqBPhPBPabBPXrAAAgBPZdAAAeAADUBPgXBPfrBPepAAAuAADGAABCAAC8AACUBP2bBPpPBPmTAAAqBPorAAAgAAB-BP1LBP0pBPzXBPuTAAAqBPwZAAIQBPynAAISAAEoAAGyAABmAACUAAF-BQxLBQMhBP7TAACmBQLPBQGbBP_VAAAmBQBjAAA-BQDrAABIBQFpAABGAAAGBQIpAABGBQKtAAGSAABWAAA4BQibBQhpBQUVBQRTAACmBQTPAAAmAAA4BQajBQXTAACmBQZPAAEmAAA4BQgPBQdTAACmBQffAAB4AAHSAAA4AABmBQwpBQlTAACmBQvPBQojAAEmBQuVBQtrBQsZAABUAAFcAABCAAF-AAA4AABmAAAwBSwVBRZjBRUbBQ3pAADGBRThBRIRBQ_TBQ8LAAF4BQ-PAADcAACUBRDPBRCrAAAgAAAGBRHXBRGnAAFCAAE2AACMBRSLBRRrBROTBRNdAAByAAGoBRQPAABIAAA4AAAGAAAwAABmBRYrBRXdAADUAAAAAABCBSnRBSIPBRxpBRqTBRfbAADcBRnhBRiLAABGBRkfAACqBRmrAAAuAABCBRprAAAuAABCBRsrAAAuBRwLBRvhAABGAAB-AAFoBR7bBR0TAADcBR6LBR5hBR4rAAAgAAAGAABmAAD2BSHhBSGLBSFdBSErBSBTAAByBSDfAABwAAD4AAAGAAAAAAD2AABmBSmLBSlhBSkpBSjrBSaTBSPdAAByBSRXAAB8BSZbBSUZAABUBSWfAAB6BSYlAAGKAAHaAAAABSiXBSdZAABSBSfdAAFuBShlAAGKAAHaAACMAAHeAAEmAAEIAACUBSvpBSuLBStPBSshAABGAABEAAA4AAAwAAGmBUsjBUTbBTuRBTTPBTGTBS_pBS8LBS5hAABGBS7rAAAgAAB-BS-dAAAeAADkBTFhBTCLAAF4BTEdAAAeAADkAABmBTIdAAAeBTSLBTNhBTMpAABGAAGoBTRpBTQrAAAgAAB-AABmAADkBTtLBTghBTXTAAF4BTbpBTadAAFuAAHwBTfdBTenAAFCAAE2AAGoBTspBTrXBTmZBTldAABMAAHwBTqTBTpnAAFCAAIEAAD8AAHYAABmAACUBUSLBT_TBT-PBT5pBT0hAABGBT4XBT3dAACAAAA6AAAyBT9hBT8rAABIAAAGAABmAAA4BURPBUIpBUHZBUGdBUFXAABMAAAyAAA6AAA0BUQdBUPhBUOZBUNrAABIAAAGAAA0AABmAAA6AAA4AAAwBUrRBUqLBUjhBUYTAAF4BUiPBUbpAABGBUhdBUgrBUflAAGKAADEAAAGAAAAAAAmBUppBUoPBUnrAAAuAABCAAAmAABmAACOAABYBVgRBVTLBVGhBU7PBUypAABGBU6bBU3TBU2rAAAgAAAGBU5dAAAeAAGoAADGBVBTBVArBU_XAAB8AAHYAAHeBVFpBVEdAAFuAAHwAAEmBVSPBVRbBVQpBVNTBVMrAAAgAAB-BVPrAAAgAAB-AABmAAF-AAEIBVfPBVebBVbTBVapBVZrAAAgAAFoAAD2BVddAAAeAADkAACOAACUBVqhBVpbBVopBVnLBVmPAABGAAA4AAAwAAGmAABYAABEBcxNBZ6VBXxjBWaRBVxrAAGiBWBLBV-BBV1TAACEBV3nAACIBV9pBV6hAAA-BV8bAADGAABCAAAGBWAhAAA-AAB-BWJTBWIpBWFPAAEmBWHbAADGAABCAAAGBWVhBWQBBWPpBWObAADGAABCAAAGBWUbBWTpAADGAAAGAABCBWZPBWYbAAAmAABCAAHkBXaBBWtLBWeTAADoBWkbBWhpAADGBWjPAAAmAAA4BWsPBWnhAAA-BWppAAEmBWrtAAG-AABWAAA4BXHhBW4TBWzpBWyPAAEmAAA4BW3rBW2dAACkAAGoAAAGBW-bBW7pAADGBW9PAAAmAAA4BXGPBXBpAAEmBXFrBXEZAAG2AAFcAAAGAAA4BXZPBXQTBXLpAAEmBXPdBXOlAADSAADEAAFuBXSbAAAmBXUpAAEmBXYdBXXrAADUAAAGAAAAAAA4BXibBXdpAADGBXhLBXghAAA-AABmAAAwBXoTBXndBXmrAADUAABCAAAABXwLBXvPBXshAAA-BXupAAEmAABmAAA4AAAwBZPRBYuBBYLLBX2TAACEBYKpBX_hBX6bAACyBX8nAACIBX-dAAA6AAAABYHbBYCPAAAmBYEZAAA0BYGXAAAyAACMBYJXAAAyAAC8AAEYBYfTBYWPBYPbAAAmBYVpBYSfAAA8BYUrAAAuAABCAAEYBYehBYZdAAA6BYdrBYcbAABQAAAAAADWAABoBYnPBYibAAAmBYmrBYlpAAAuAAEYAABCBYthBYspBYrXAAAyAACMAAEYAABoBZOhBY7TBY4bBYzPAAAmBY3LBY2pAACyAAEYAACUBY6dAAA6AAAABZFPBY-bAAAmBZEpBZBLAABGBZDrAAAuAABCAAEYBZNLBZMpBZJdAAA6BZLbAACyAAAAAAEYAACUAABgBZTbBZSPAAAmAAA4BZjTBZehBZddBZcrBZZLAACwBZbBAACkAAAwAABCAAAABZiBBZhLAADoAAHUAABgBZ5PBZyBBZrhBZqpBZpnAAEwAAFeAAEYBZxLBZwpBZvZAAFmAAFcAAEYAAHUBZ4LBZ3hBZ2pAABGAAEYAABgAAAwAAA4BbkjBarRBaopBZ_rAABiBanbBaOTBaDPAAEmBaJLBaGBAACEBaIhAAA-AAB-BaNhBaMdAABcAAB2AAHkBacLBaRhAAA-BabBBaUPAAEmBaWnAACIBaaXBaZZAAIIAAFMAACMAAB-BaePAAEmBamhBalBBakXBajdAABcAAB2AACMAACUAAHkAAAoBaqrAAGiAAAGBbjbBawpBavPAAEmAAA4BbiPBbhdBbcBBbBLBbAXBa_rBa4TAACABa6nAAG8Ba8hAAA-Ba-ZAABAAACuAAAGAACsBbLhBbKrBbJXBbGTAACABbIZAABOAACuAACsAAAGBbbXBbOTAACABbalBbZtBbYfBbXZBbWnBbVrAAEsAAAGAAGMAACuAAFsAAHEAADEAACsBbgLBbfhAAA-AABmAAAwAAB2AAA4AABsBcwbBcBPBcApBbrRBbqrAAAgAADWBbzhBbuLAABGBbyBBbxnAAEwAAFeAAAwBb_BBb-LBb9nBb4TAADoBb8rBb7XAAHIAACsAADWAAFeAAHUAABgAAEYBcvRBcihBchpBcOLBcLTBcIBAACEBcKdAAFuAAB2BcNnAAGMAAE4BcaTBcZBBcYXBcXrBcUZAABOBcWnAAEwAAEoAADWAACsAACUBcgXBcfBBcenAAEwAAE4AACUAACMAAEYBcuLBctBBcmTAACEBcspBcrXBcqZAAIIAAFMAACMAAEYAABgAABoAAA4AABsBetRBesPBd3pBdOTBdBLBc4hAABGBc6BAACEBc-bBc9rAAAgAAB-BdArAAAuAABCBdLbBdErAAAgBdKjBdHVAADGBdJdAAAeAAB2AADWBdNrAAAuAABCBdqbBddLBdShAABGBdUrAAAgBdcBBdXdAAAeBdbVBdajAADGAADWAAB2AAB-BdfrAAAgBdphBdoBBdlVBdkjAADGAADWBdndAAAeAAB2AAASAAGABd2VBdzhBduLAABGBdyBBdxrAAAuAABCAAASBd1rAAAuAABCAABsBeLbBeELBeBTBd8BAACEBeAhBd_rAAAgAAAGAABmBeDdAAAeAAGoBeKhBeJBBeIrAAAgAAAGAAASAAC2BerVBeqjBefhBeaBBeVLBeSTAACEBeUXAAFwAAC8BeZrBeYdAADUAAAAAAAGBeeLBedXAAFwAAC8AAASBepBBeoLBejTAACEBendBemrAADUAAAGAAAAAAC2AABmAAEYAABsAAAcAABeCXiHB5nFBn0DBgvNBe0RAABeBe2PAAAcBfspBfZbBe6VAABsBe8jAAEYBfIhBe_BAABmBfBLAAC2BfHTBfEdAAAABfGrAAAGAADUAACEBfOBBfLLAAASBfNXAAC8AAFwBfULBfRrAAAGBfTdAAAAAADUBfYTBfXXAAC8AAFwAACEBfhLBfchAAC2BfeBAAASBfgrAAAGAAAgBflTBfkdAAGoAAAeBfrBBfohAABmBfqrAAAGAAAgAACEBgWTBf7bBfwVAABsBf0hBfzrAABCAAAuBf6LBf3BAAASBf5rAABCAAAuAABGBgJLBgIrBf_hAAGABgBBAAASBgFVBgEdAAB2AAAeBgHjAADWAADGAAAgBgVhBgUrBgNBAAB-BgTdBgQVAAB2BgSjAADWAADGAAAeAAAgAABGBgkLBgbbBgarAABCAAAuBgjrBgejAADWBgiVBghdAAB2AAAeAADGAAAgBguhBgtBBgqbBgprAABCAAAuBgsrAAB-AAAgAACEAABGBjnVBh-jBgzbAABsBhjPBg2RAAA4BhEhBg5LAABoBg7BAABgBhDTBg-pAAEYBhAXAACMBhCZAAFMAAIIAACEBhGpAAEYBhaLBhPTBhKXAACMBhMBAACUBhOnAAE4AAEwBhRBAACUBhTXAACsBhVrAADWBhZZBhYnAAEoAAEwAABOBheTBhdnAAE4AAGMBhiBBhhdAAB2AAFuAACEBhlpAAEYBh7RBh0hBhpBAABgBhrLAAHUBhtnAAFeBhzTBhwrAADWBhyXAACsAAHIAADoBh6LBh3BAAAwBh5nAAFeAAEwAABGBh9rAADWAAAgBi4RBiBbAABsBi1pBiEPAAA4BiGdAAB2BiMBBiJLAAAwBiLhAABmAAA-BioLBifhBiQXAACsBieTBiTlAADEBiVtAAHEBiXfAAFsBiZZAACuBibnAAGMBidrAAAGAAEsAACABihrAAAGBijXAACsBinTBimZAACuAABOAACABiqXAACsBisrAAAGBi0TBiznBiyhBixZAACuAABAAAA-AAG8AACABi3PAAA4AAEmBi8pBi7rAAAGAAGiBjmrBi_bAAAoBjZTBjMLBjLPBjEhAAHkBjGBAACUBjIXAACMBjKdAAB2AABcAAEmBjYhBjPBAAB-BjXPBjWnBjTXAACMBjVZAAFMAAIIAACIAAEmAAA-BjlPBjgLBjdhAAHkBjfdAAB2AABcBjkBBjjhAAB-AAA-AACEAAEmAABiBlxjBkURBkRbBkCTBjtPAAA4Bj1BBjwLAAAwBjyhAABgBj0pAAEYAABGBj9hBj4LAAHUBj6pAAEYBj8ZAAFcAAFmBj_pAAEYBkBnAAFeAAEwBkIhBkFBAABgBkHLAAHUAADoBkKdAAAABkMrAABCBkQLBkPBAAAwAACkAACwBkTPAAA4AAAmBk2BBkXhAABgBkrTBkiPBkbLAACUBkdpAAEYBkhdBkgbAAAAAACyAAA6BkqbBklpAAEYBkpLBkorAABCAAAuAABGAAAmBkvbBkudAAAAAAA6Bk1PBkyLAACUBk0pAAEYAACyAAAmBlaLBlHTBlAPBk7hAABoBk9pAAEYBk_XAACMAAAyBlGbBlDrAABCBlFpAAEYAAAuAAAmBlRPBlKhAABoBlQdBlNrAADWBlPbAAAAAABQAAA6BlZbBlUpAAEYBlYfBlXrAABCAAAuAAA8AAAmBlwTBldpAAEYBlphBlibBlhXAAC8AAAyBloPBlnZBlmXAACMAAAyAAA0AAAmBlvbBlunBltdAAAAAAA6AACIAACyAACEBnJRBmKBBmDbBl-TBl3LAAAwBl5PAAA4Bl9hBl8pAABmAAEmAAA-BmAdAAAABmCrAABCAADUBmJpBmGLAAAwBmIhAABmAAA-AADGBm4LBmfhBmOPAAA4BmYTBmXbBmWpBmTdAAAABmVrAAAGAADUAAEmAAAmBmepBmbdAAFuBmdlAADEAADSAAEmBmvTBmqbBmjPAAA4BmppBmmrAAAGBmoZAAFcAAG2AAEmBmupBmtPAAA4AAAmAADGBm1pBmyrAAAGBm0dAAGoAACkBm3PAAA4AAEmBnITBnDbBm8PAAA4BnChBnBpBnAtAABWAAG-AAEmAAA-BnHpBnGPAAA4AAAmAADGAADoBnzrBnkLBndTBnShBnPPAAHkBnRbAABCAAAmBnYBBnVbAABCBnXpAAAGAADGBnapAAAGBncbAABCAADGBnfpAAAGBnjPBnibAABCAADGAAEmBnoBBnnhAAB-AAA-BnyTBnxnBnspAAAGBnwhBnvbAABCAADGAAA-AACIAACEAAGiBvkBBsvNBqyVBo3jBoERBn7hAABEBn9bAABYBn_pAAGmBoBLAAAwBoDPAAA4AABGBoSLBoHPAACUBoJbAACOBoNTBoMdAADkAAAeBoPpAAD2BoRrAAFoAAAgBoghBoVPAAEIBoXbAAF-BoZpAABmBodTBocrAAB-AAAgBofrAAB-AAAgBosPBonTBokpAAEmBomdAAHwAAFuBoprAAHeBorXAAHYAAB8Bo2pBovbAADGBozTBoydAAGoAAAeBo1rAAAGAAAgAABGBpRbBo6RAABYBo8LAACOBpEhBo_pAABmBpBPAAAmBpDrAABCAAAuBpQTBpHPAAAmBpPpBpKdAAAABpMrAAAGBpOlAADEAAGKAABGAAF4Bp3RBpULAAAwBpoTBpXPAAA4BphpBpadAAA6BpchAABmBpeZAAA0BpgrAAAGAABIBpjZAAA0BpldAAA6BpnXAAAyAABMBpqPAAA4BpwpBpthAABmBpvrAAAGAABIBp2hBpzXAAAyBp1dAAA6AACAAABGBqTPBp6LAACUBqIhBp9pAABmBp_XAAHYBqFZBqCTAAD8BqEnAAIEAAFCBqHdAAHwAABMBqSTBqPpBqMdAAGoBqOnAAE2AAFCBqRdAAHwAAFuAAF4BqhTBqgdBqXLAADkBqdhBqapAABmBqcrAAB-AAAgBqfpAAGoAABGAAAeBqppBqkhAABmBqoLBqndAADkAAAeAAF4BqtLBqsdAADkAAAeBqxhBqwrAAB-AAAgAABGBsKjBq9RBq2pAAGmBq4LAAAwBq6PAAA4Bq8hAABEAABGBrdPBrALAACUBrChAAEIBrEpAAEmBrGrAAHeBrQTBrJXAACMBrPZBrOdBrNlAAHaAAGKAAFuAABSBrcdBrbXBrUbAAAABraZBrZfBrYlAAHaAAGKAAB6AABUAAB8AAByBr1pBrsbBrhhAABmBrjLAAD2BrldAAAABrnrAAAGBrrTBrqfAAD4AABwAAByBr0TBrvLAAD2BrxhAABmBrzrAAAGAAAgAADcBr9TBr8rBr5LAAFoBr7hAAB-AABGAAAuBsJbBsChBsBrAABCAAAuBsILBsHfBsGrAABCAAAuAACqAABGAADcBsQbBsNrAABCBsPdAAAAAADUBsupBsThAABmBsfRBsWLAAAwBsYrAAAGBscTBsbPAAA4AABIBsedAAGoAAByBspTBsmPBsjXAACMBslnAAE2AAFCBsorAAAGAAAgBstLBssPAACUAADcAAF4AADGBtrRBsyLAAAwBtYhBtDbBs2pAABmBtCTBs5PAAA4BtBjBs8VAAF-Bs-rAABCBtAZAAFcAABUAAEmAACmBtFpAABmBtTVBtOjBtJPAAA4BtNTBtMfAAHSAAB4AACmBtSTBtRPAAA4AAEmAACmBtXTBtWPAAA4AAAmAACmBtqTBtbPAAA4BthbBtgpBtftAABWAAGSAABGBtpVBtojBtnrBtmpAAAGAABGAABIAAA-AAAmAACmBu_VBuojBuDhBtwbAAF-Bt-PBtzLAACUBt1pAABmBt3XAAGyBt9TBt8ZBt7nAAEoAAISAAIQAAAqBuCTBuBrAAB-AAAgAAAqBuVLBuUTBuHPAACUBuPbBuKXAAC8BuMrAABCBuOpAADGAAAuBuTrBuSdAADUAAAeAAAgAAAqBunTBumnBufpBuaPAAE2BucbAADGBuerAAAGAAAgBulPBuiXAACMBukZAAEoAAIQAABGAAGMAAAqBu0pBurhAABmBuzLBuyTBuvPAACUBuxrAAAGAAGiAAAqAAA-Bu-TBu9rBu6LBu5PAACUAAEmBu8hAAB-AAA-AABiAAAqBvjTBvKhBvDrAAB-BvJjBvIbBvHdAAAAAAA6AABQAAGiBvWLBvTjBvOPAACUBvSbBvRZAADuAAA0AAAmBvVXAAD0AAAyBvijBvbbBvadAAAAAAA6BvhPBvgpBvfnAAE2AAGMAACyAAAmAAA-AAAqB2MNBzBVBwqRBwHjBvqPAAA4BvspAAGmBv-TBvvbAABYBv5hBvyLAAA-Bv0dAAA6Bv2XAAAyBv4nAAGGAAHGBv7rAAGiBv9nAAGGAAEwBwAbAABYBwGLBwDhAAA-BwFnAAGGAAEwAADoBwJbAABYBwphBwMPAAA4BweTBwPdAAA6BwZLBwSZAAA0BwUXAAAyBwWfAAA8BwYtAAIGAAE-BwbZAAA0BwdXAAAyAABABwoLBwlpBwidAAA6BwknAAGMAAFCBwnnAAGMAAE2AADoAABgBxujBxJPBw8LBwvhAAA-BwxpAAEmBwzXAAHYBw1rAAHeBw7ZBw4TAAD8Bw6nAAEoAAEwAABOBxITBw_pAAEmBxBXAACMBxDdAAHwBxHhBxGZAAD8AAIIAAFuAACEBxbTBxWrBxNdAADUBxTLBxQhAAA-BxSbAABCAAAeBxVbAABCAAAeBxabBxZpAADGAAAuAAAgBxtLBxipBxfbAADGBxhdAAGoAAAeBxmbBxlrAABCAAAuBxsfBxrrBxqdAADUAAAeAAAgAABuAACEByoLBynhByIPBx7TBx0pAABGBx2rAAHkBx4XAACMBx6ZAAD8AABKBx9bAAAmBx_pAABGByBdAAHwByDXAAHYByHZByGnAAIOAAFCAABMByUTByPrByMdAACwByObAABCAAAeByTbBySpAACyAAAuAAAgByapByXbAACyByZdAAGoAAAeByebBydrAABCAAAuBymfByltBykrByjdAACwAAAeAAAgAADaAABuAABgBzATByzPBysdAAHwByyhByvXAACMByxZAAD8AAIIAABgBy_hBy6bBy3dAAAABy5ZAAD8AAIIBy-dBy9lAADSAADCAAAeAABgAACEB0vjBzoRBzFpAAGmBzHPAAA4BzZhBzWTBzLLAAA-BzPbBzOZAAFcAABUBzRrAAGiBzTnAAGGBzVlAAGIAAHMBzYLAAA-AADoBznbBzcrAABCBzgTBzffAAFaAACiBzmLBzlfBzkZAAFcAABUAACiAABGAAEiB0SLBz9PBzshAAA-BzupAAEmBzwrAAHeBz8fBz1XBz0bAAC8AAEiBz7ZBz6bBz5dAAAAAABkAAEiAABOAACiB0JbB0GpB0BhAAA-B0DrAAAGB0FdAAAAAABkB0IrAABCAAAuB0RTB0MhAAA-B0QrB0PpAAAGAAEiAAAgAADcB0uTB0dpB0WPAAEmB0YrAAAGB0cbB0bZAAEgAABUAAAgB0lhB0kXB0hrAADQB0jPAACMAAAuAAC6B0prB0oXAADQAAC6B0tPB0sXAACMAAC6AAAuAACEB2LhB1eLB05pB00PAABGB02dAAGoB04rAAAGAADUB1dbB1GPB09rAABCB0_RAAA4B1BXAAC8B1FZB1EdAAAAAADUAABKB1QTB1JXAAC8B1PZB1MRAAFcB1OrAABCAAAuAABSB1cnB1bfB1UXAAC8B1aZB1XRAAFcB1ZrAABCAAAuAABSAAEyAAE2AADGB1-RB1lbB1iPAAA4B1kZAAFcAABUB19pB1oPAAA4B1qdAAGoB1yXB1xnB1wfB1vrAAAGAADUAABwAAFCB18nB17ZB16TB15fB14lAADEAAHCAABwAACAAABAAAFCAADGB2KXB2BbAAC8B2JTB2IpB2FPAACMB2HrAAAGAAAgAADGAACEAAC6AABgB36RB35LB3EhB2RPAAA4B3DTB24bB2hpB2WdAAAAB2YrAAAGB2eVB2bjAADGB2dtAABWAAE-B2gZAADqAABUB23jB20VB2lXAAC8B2nfAAFaB2ptAABWB2rZAAFcB2tdAAAAB2vlAAGKB2xnAAGMB2zrAABCAAEsB22fAAFaAAEyAAEmB3CVB29jB28fAAHQAAB4B3BpB3AtAAHEAAE-AAEmAAAmAACmB34TB3VbB3IPAAA4B3UjB3RVB3MrAABCB3OXAAC8B3QZAAFcAABOB3TfAAFaAAEyAABgB3npB3YPAAA4B3mVB3ljB3crAAAGB3kfB3jnB3gXAAHOB3iZAAEoAABOAAEwAAB4AABgAAAmB33VB32jB31nB3sXAAHOB3yrB3vPAAA4B3xfAAHWAAB4B30ZAAEoAABOAAEwAABgAAEiAACmAAASB5mLB4_VB4sjB4rTB4WhB4LPB4CpAABGB4EXAACMB4GrAAHkB4KZB4JnAAEoAAISAAIQB4RrB4ObAABCB4QdAADUAAAeB4VbB4UpAADGAAAuAAAgB4gpB4fnB4aPAAE2B4cbAADGB4erAAAGAAAgAAEwB4qnB4jXAAHOB4nrB4mdAADUAAHmB4pZAAEoAABOAAEwAAAqB42pB41TB40hB4xPAABGB4zrAAAGAAGiAABgAAAqB4-TB49rB48hB47PAAHkAAEmAABgAABiAAAqB5lTB5ajB5ThB5MPB5FrAAHkB5LZB5IpAABGB5KXAACMAAAyAAA0B5SbB5RZB5QdAAAAAAA6AAA0AAAmB5ZdB5WbAAAAB5YpAAGoAAEiAAA6B5khB5jrB5ePAAHkB5iZB5hbAABCAAAmAAA0AAGiAABgAAAqAAASCLhDB_ERB5rNAABeB7_VB6mjB6DhB5wBAABgB5yLAAHUB52bB51PAACeAACUB54XAACsB6CTB6BPB5-pB59fAACqAACGB6AZAACuAAA2AACUAADoB6PbB6GPAACeB6MLB6JBAAAwB6LpAADGAABmB6OpAADGAABGB6jBB6SLAAAwB6gTB6dPB6YpB6XfAACqAACGB6aXAACsB6cZAACuAAA2B6frAADWAABIB6iXAACsAAF2B6lrAADWAACWB7iPB6pbAACeB7FpB64TB6xhB6uLAABGB6wfAACqAACGB61BB60fAACqAACGB63fAACqAACGB6-LB67hAABGB69XAACsAAF2B7EBB7DhB7CXAACsAAF2AAA-AADoB7hTB7aBB7JLAAAwB7ZhB7YfB7NrAAB-B7PlAADKB7XnB7WtB7TXAACsB7VZAACuAAA2AACCAAGYAACGAAA-B7ghB7fLB7etAAIGAACCAAD2AABmAAD6B72BB71pB7yhB7nbAAEiB7pLAAAwB7rdAAB2B7tXAACsB7xTB7wZAACuAAA2AAAaB70LAAAwAAA-AAEmB7-LB79hB78TB77tAAIGAAHuAAFEAAEIAACUB9djB8wBB8DLAAAwB8nPB8eTB8TpB8QbB8JrAAAgB8LhAABgB8NfAABuB8PdAAAeAACwB8SfAACqAACGB8bbB8WrAAAgB8YhAABgB8adAAAeAACwB8dhAABgAACyB8mbB8hhAABgB8jrAAAgB8ldAAAeAACwAAC0B8phAABgB8vTB8ubB8tnAAFeAAH2AAAmAAFEB9QLB8zhAAHUB9HbB9CPB9BpB88TB85rAAAgB87fAABuAACiB8-rAAAgB9AdAAAeAACkAABmB9GTB9FnAAFeAAEwAAFEB9PTB9OPB9NpB9MrAAAuAACWAABmAAAmAAC0B9cPB9bTB9abB9XpB9WfAABuAAG6B9ZfAABuAACQAACOAADoAACUB-pPB-QTB93BB9wbB9jLAAAwB9rpB9qhB9nrAAAgB9pdAAAeAADUAAA-B9trAAAgB9vdAAAeAADUB92pB9zLAAAwB91fAACqAACGAADGB-JhB-CLB97pAABGB-BbB9-rAAAgB-AtAADaAACSAADGB-IbB-HpB-GfAABuAAG6AAD2AACOB-PbB-OpB-NfAABuAAG4AABmAAF-B-obB-dLB-cpB-VhAABGB-XBAAAwB-ZrAAAgB-bdAAAeAACkAAD6B-nBB-mhB-lpB-irAAAgB-kdAAAeAADUAAD6AAA-AADoAAC0B_DTB-yLB-vhB-unAAGMAAHsB-xBAAAwAAEIB_ChB_BBB_ApB-_bB-4XAADAB--nB-9ZB-8lAADKAAHCAAGWAAGeAAAmAAEmAACUAAA-AAFECEKNCC9TCA8hB_lLB_KrAAGAB_WpB_NPAABGB_VbB_QVAACyB_SjAAA-B_UdAAEWAADUAAAgB_cVB_ZBAAASB_bZAAD8AAAMB_ejAAA-B_kbB_jdB_iPAAAUAAAuAADUAADGCANpB_6PB_xbB_qVAAAmB_sjAAEmB_udAAAUB_wrAAAWAADUB_zjAAEmB_1dAAIMB_5BB_4fAAE0AACGAAGECAMBB_9jAABgCADVCAAdAAB2CACbAAEiAAAeCAFrAAB-CALbCAIXAADACAKdAAEeAADUAAAgAACUCAbrCAQBAAB-CAadCATVAAB2CAVjAADWCAZbCAYPAAAUAACUAADGAAEqCA7PCAmVCAfdAAB2CAlBCAiXAACsCAkZAAD8AAAMAAEqCAubCApdAAAUCAtBCAsjAABgAADUAAEqCA6jCAxBAABgCA5nCA4ZCA3dCA2fAADYAACGAAEqAAAMAACIAADGAAAuCCCBCA_LAAASCBdPCBOpCBDjAAEmCBLVCBGdAAB2CBIbAAAmCBKfAAE0AACGCBNnAAE2AAGMCBSVCBRdAAB2AAFuCBWbCBVdAAAUAAFuCBcjCBZrAADWCBblAAFAAAGKAADGCCBpCBwVCBrbCBijAADGCBqnCBldAAB2CBnXAACsCBpZAAD8AAGgAAEECBvnCBurAAEKAAAgAAEECB8jCB5bCB4nCB1XAAEUCB3ZAAEgAAGgAAEECB7rAADWAAAgCCAnCB_XAAEcAAFwAAEEAABGCCWPCCVpCCMbCCHjAAEmCCJVAAAmCCLnAAE2AAEwCCOjAAEmCCUVCCRdAAB2CCTnAAE2AAEwAAF-AABmCC8LCCnVCCerCCbdAAB2CCdbAAAoAAAeCCmbCClpCCijAADGCCkZAAD8AAGgAAAuAAAgCCzjCCqrAADWCCypCCxbCCuXAAEUCCwZAAEgAABOAAAgAAAuCC7bCC6ZCC5nCC4dAAEaAAEOAAEEAAEQAAF-AACUCEJPCDiLCDRbCDOpCDDhAABGCDFBAAASCDHVAAAmCDJjAAEmCDLrAAAWCDNdAAAUAADUCDQrAAAWAAAKCDXhCDUpAABGCDWrAAGAAAAICDZBAAASCDhrCDgdCDdjAADWCDfVAAB2AAF-AAACAAAICEIBCD1hCDybCDvpCDoVAAAmCDqjAABgCDsdAAAUCDurAAAWAADUCDxrAAAWAAAKCD0rAAB-AAAICEHpCEAbCD5VAAAmCD7jAAEmCD9rAAAWCD_dAAAUAADUCEGXCEDjAAEmCEFdAAIMAAACAAF2AADsAACEAAAsCHyVCFvjCFGBCEPhAABgCE9PCEqbCETpAADGCEVrAAAoCEhLCEYdAAB2CEaXAACsCEgnCEfTCEeZAAEoAAAMAAAEAAGkCEpTCEonCElXAACsCEnZAAEoAAAMAAGMAAAKCE6TCExpCEuXAACsCEwfAAE0AACGCEzrAADWCE5nCE2XAACsCE4ZAAEoAAAMAAGkCE8rAADWAAAICFFTCFArAADWCFEpCFDbAADGAAAgAAAuAAAsCFUbCFJpAADGCFLrAAAoCFTTCFSnCFRhCFQZAAEoAAAMAABmAAGkAAAKCFoTCFXrAADWCFnPCFmhCFfpCFcnAAE2CFeLAABGAACICFlnCFiXAACsCFkZAAEoAAAMAAGkAACWAAAgCFuPCFtLCFsrAADWAAAIAACEAAAsCHZpCGkPCGPBCF8hCF1bAAEiCF5TCF4rAAB-AAGiCF7rAAB-AAAICGGTCGFLCGCbCGBrAAAkAAGiCGEfAAE0AACGAAA-CGMbCGLLCGKrAAAkAAGiAAA-CGOXAACsAAF2CGfLCGShAABGCGWbCGVrAAAoAAGiCGerCGdnCGaTAAE2CGcXAACsAAF2AAEwAACWCGjTCGinAAE2AACIAACECG8bCGxBCGohAAEiCGwLCGvTCGunCGtrAAAoAAGiAAEEAAAsAAA-CG7LCG6nCG5TCG4hCG3rAAAoAAGiAAEIAAAsAAEEAACUCHYTCHNBCHChCHBrAAB-AAAgCHMLCHLnCHGXAACsCHKZCHJdAAB2AAAeAAA2AAEEAAA-CHXLCHWhCHVrCHUnCHTtAAIGAACCAAEEAAAgAAEIAACUAAAsCHxTCHwrCHrLCHqPCHjhCHgbAAAoCHifAAB6AACGCHpBCHmbAAAkCHofAAECAACGAABmAAEmCHvBCHuhAAB-AAA-AAD2AABiAAD6CKcTCJbjCI-PCIXBCH4hAABgCIEpCIBbCH-LCH9XAAD0AAAyCIAXAAEUAAAyCIDrAADWAABQCIMLCIHrAADWCILbCIKdAAIKAAA6AABQCIOrAADWCIWbCIVdCIUnCITXAACAAAAyAAGMAAA6AABQCItLCIipCIbhAABGCIfbCIeXAAEUAAAyCIhrAADWAABQCIkrAADWCIshCIrbCIqZCIptAAIGAACSAAAMAABQAABmCIzpCIybCIxnAAE2AACIAACOCI9hCI8ZCI7bCI6dCI5XAACAAAAyAAA6AACOAAA0AABmCJMLCJBrAADWCJLbCJKZCJJpCJGhAADqCJIXAAEUAAAyAAAuAAA0AAAgCJaBCJPhAABgCJZbCJYZCJXnCJWpCJVXAAEUAAAyAABGAAEEAAA0AAAmAACUCKDPCJwpCJnLCJghAABGCJkBCJjXAAD0AAAyCJmnAAE2AAEwCJtBCJshCJrnAAE2AAGGAAA-CJvnAAE2AACICJ6BCJ5rCJ2LCJ1bAAAkAADGCJ4hAAB-AAA-AABiCKCLCKBrCKAhCJ_XAAB8AAAyAABmAABiAAD2CKPhCKOZCKNrCKKLCKJXAAB8AAAyCKMBAAB-AACUAAGiAAA0CKbBCKaLCKZZCKYnCKXrCKWfAAECAAEGAAGiAAEEAAA0AAA-AAEICLgPCK9jCK8bCKvBCKihAABgCKmLCKldAAIKAAA6CKupCKtfCKsZCKrXAAEUAAAyAAA0AAA8AADsCK7LCK4pCKzhAABGCK3fCK2XAAEUAAAyAAA8CK6rAADWAAAKAACEAAC0CLfpCLWLCLVbCLUrCLDhAABGCLFBAAAkCLTZCLSfCLRnCLQlCLPXCLOdCLNtAAEsAAEuAAA6AAAyAAGIAAEwAAA8AAA0AAGiAAC0CLeBCLdhCLcbCLbdAAEeAAA6AAC0AAA-AACEAAD6AAAsCTpNCPmVCM3RCMIjCL1TCLspCLpfAAA8CLrbAADGAACGCLyhCLvLAAA-CLxfAAA8AACQCL0fAAA8AACQCL7hCL4LAAA-CL6BAABEAADoCMDpCL-rAABiCMAbAADGCMCXAAAyAAF2CMHLCMGBAAAwAABmAADsCMmTCMLfAAA8CMlbCMOPAAAmCMghCMTLCMSpAACyAACQCMfpCMeBCMXdAAA6CMZXAAAyCMbZAAA0CMdrAABQAABKAACUAACQCMkBCMjLAAAwAABoAABgAACGCM2PCMpbAAAmCMxhCMuLCMtpAABGAAEYCMwXAAAyAAF2CM1BCM0XAAAyAAF2AABgAAFECO1TCN-jCNZpCM8PAAEmCNMLCM_hAAA-CNFBCNCbAADGCNEdAADkAAAeCNHbAADGCNLdCNKrAADUAAAgAAAeCNObAADGCNYBCNThCNSdAAEeAAAeCNXnCNWZAAD8AAGgAAEEAACUCNpLCNgrCNdBAAFoCNfhAAA-AABmCNmBCNjXAAD0CNlZAAD8AAAMCNohAAA-AABmCN1hCNyBCNtrAAB-CNxPCNwfAAGuAACQAAAuCN0ZAAD8AAIICN9PCN8BCN7dCN6fAACgAACQAAFuAABmAABGCOcLCObpCOKhCODPAABGCOFbAACyCOJdCOIrAACwAAAgAAAeCOaBCORPCOObAAAmCOQfAAE0AACGCOTdAADkCOZbCOWXAAD0COYZAAD8AAGgAAAeAABgAAEYCOoPCOnpCOkBCOhbAAAmCOjfAAE0AACGCOmnAAE2AACIAAEYCO0hCOzBCOypCOvbCOulAADKAADICOxdAAEeAAAeAAEYAACUAABoCPlPCPOLCO5bAAAmCPFjCO-BCO9rAAFoAAAICPAhAAA-CPErCPDdAADUAAACAAAICPNpCPIhAABGCPMBCPLdAADkAAACAABgAAEYCPkBCPdhCPSbAAAmCPYjCPVpAAEmCPXrAAB-AAAICPcpCPbdAAEeAAACAAEYCPjpCPgbAAAmCPijAAEmAAF4AADsAACEAAAsCR8jCQhRCQCpCPrPAAEmCQBTCPyhCPvLAAA-CPxBAABEAACUCP0rAABiCP8BCP3LAAAwCP7bCP6ZAAEgAABUAABICQAbCP_dAABcAABkAABsAAFECQUhCQTfCQGLAAA-CQSbCQPPCQKrAAAgCQMTAABuCQOBAABEAADoCQRBAABEAACUAABsAACQCQgBCQXLAAAwCQfTCQefCQdPCQcbAABuAABsAABGAACQAADsAABmCRbPCQkpAAEmCRGBCQzrCQoLAAFoCQyfCQrhAAB-CQxTCQwdCQvZAADeAABUAAFuAADsAACQCRFfCRETCQ5LCQ4XAAD0AAICCRDZCRCnCRBbCRAdCQ_XAACAAAICAAHAAABsAAGkAAAMAAAKAACQCRKLCRJhAAA-AABmCRaTCRZhCRYfCRXZCRWdCRRrAADeCRVbCRUXAACAAAC6AABsAAEqAABUAACQAABmAACECR7TCRsLCRjpCRiZCRhbAAEgAABsAABUCRrrCRqfCRnBAAECCRphAAA-AABmAACQAAAuCRypCRxbCRwZAAEgAABUAABsCR6hCR5ZCR4rCR3BAAB-AACUAAAuAABUAABGAAAsCTopCSvPCSubCSXhCSCLAABGCSMBCSFXAADACSHrAAB-CSLZCSKdAAEeAADUAABKCSSRCSRTCSQfAABuAAEyAADoCSWTCSVnAAE2AACIAACECStBCSgTCSdRCScfAABuAAEyCSfnAAE2AAFCCSmLCSjrAAAkCSldAAIKAADUCSsRCSprAAAgCSrdAAAeAAByAAF4AABgAABsCTPRCTKhCTJTCS6LCS1BAAAwCS5ZCS4bAADqAABsAABUCTIbCTHBCS-XAADACTGZCTBdAAEeCTFfCTElAADKAAHCAABwAABSAACUAABsAAFECTOBCTNLAAAwAABoAABgCTnTCTchCTbZCTabCTVLAADqCTZBCTYXAADAAAC-AACUAABsAABUCTmBCTlLCTkZCTjbCTiXAAD0AAC-AABsAABUAABoAABgAAAsAAEYCWJVCVkjCUvRCUShCT_LCT-TCTxBAAAwCT9PCT0pAABGCT6bCT3rAAAgCT5fAABuAACQCT8fAAHQAACGAAAcAACmCURBCUMbCULPCUEpAADGCUGrAAAgCUKTCUJfAABuAACQAACmAAAcCUQTCUPfAAHSAACGAACmAAASCUkLCUbbCUaPCUXBAAAwCUZpAADGAABmAAAcCUjTCUeBAAAwCUifCUhrAAHWAACWAACGAACmCUuPCUtTCUspCUpbAADGCUrfAACqAACGAAC2AACmAAAcCVjTCVIhCVHPCU8pCU5BCU2bAADGCU4dAAEeAAFICU7LAABGAAASCVGrCU_BAAB-CVFLCVCbAABICVEfAAB6AACGAAASAAGqAAAcCVcLCVRpCVQPCVNbAADGCVPnAAE2AAISAAAcCVbrCVaBCVZPCVWbAAAkCVYfAAECAACGAAAcAABmAAGqCVinCVhpCVgPAAE2AAAcAAC2AAGMAAAqCWARCV_PCV-pCV9TCVuLCVrhAABGCVtBAAAwAABgCV8hCV5bCV4BCVzrAAAgCV1fAABuCV3tAADaAAE-AAASCV7tAAE6AACCAAA-AACmAAEYAAAcCWITCWHPCWGpCWFnAAE2AAFCAAEYAAAcAAAqCWrRCWqPCWpTCWepCWXLCWQhAABGCWWbCWTBAAAwCWVfAABuAAEyAABsCWdBCWcbCWbfAABuAAEyAABsAAASCWobCWjLCWifAABuAACQCWnBCWmfAABuAACQAAASAABsAACmAAAcCXhTCXgPCXNpCXALCW_bCWyhAABGCW4BCW3ZCW2dAAIKAAA6AAA0CW-jCW9ZCW8fAAE0AAEyAAA0AABgAABsCXMBCXJhCXIbCXHZCXGdAAEeAAA6AAA0AABsCXLnAAE2AAGMAAASCXfjCXYLCXXrCXWfCXTBAAECCXVhAAB6AABmAACQAAGqCXeBCXdhCXcrAAB-AAGqAAC2AAASAAEYAAAcAAAqCw8FCo9DCfaBCcrRCZWNCYFVCX6jCXrpAAEYCXtPAAAcCX1TCXwLAAASCXydAAA6CX0fAAA8AADMCX3LAAASCX5hAABgAABGCX8dAAA6CX-PAAAcCYCTCYBfAAA8AADMCYEXAAAyAADOCYfjCYIpAAEYCYKPAAAcCYaTCYNLAAASCYPrAAGiCYVdCYSbAAFICYUhAABgAABGCYZfCYYhAABgAABGAADMCYcLAAASCYehAABgAABGCYvdCYibAAFICYupCYlLAAASCYnrAAGqCYphAABmCYtTCYsPAAAcAABIAADmAADGCZVrCYyPAAAcCY0pAAGqCZGTCY3LAAASCY_XCY-ZCY9bCY8fAAFGAADMAADGAAGwCZFZCZEfCZDbAAFGAADGAADMAAAQCZUXCZJLAAASCZTtCZSZCZRfCZQbCZPhAACWAABGAADGAADMAAGwAAE6AADOAADUCbwTCaDPCZaLAACUCZqVCZljCZepAAEYCZgbAABsCZiZAADyCZkXAAC-AAAQCZnfAAFOCZpXAAC-AAHyCZ2jCZtpAAEYCZzbCZwdAAAeCZytAADaAAHqCZ1hAABgAACyCZ8pCZ5fAACqCZ7rAAAuAAEACaCbCZ_dAAAeCaBrAAAgAADUAADGCa_LCaQhCaLbCaIdAAGECaKfAAGCAADMCaNpAABmCaPjAABgAAEmCaidCaTbAAGECaVpAAEqCahVCaYXAAC6CagjCabrAADUCafZCaenAAEoAAFQAAAQAAEmAAAmCa-fCaxVCampAAFqCaobAABsCawjCarXAAC6CavZCaunAAEoAAFQAAAQAAEmCa5jCa0pAAEYCa4ZCa3bAADuAAAmAAGwCa9ZCa8bAADuAAAmAAGwAADMCbbhCbCjAABgCbGVCbFpAABmAAEmCbSXCbPdCbObCbLlAAF6CbNnAAF8AAFWAAAmCbRpAABmAAEmCbanCbZbCbWdAAF8CbYrAACWAADUAAAmAAFQCbhVCbgjCbfpAAEYAABGAAA-CbvjCbqdCbpbCbmnAAFSCbolAAFYAAFWAAAmCbuZCbtpAAEYAABGAAGwAAA-CcKVCb9jCb0hAABgCb8XCb3LAAC6Cb5pAAEYCb7PAAC-AABGAADOCcFpCcErCcBdAAHACcDXAAICAADOAADgCcJPCcIXAAC-AADOAAEmCcqdCcdjCcOhAABgCcSLCcRlAADCAAE8CccrCcZPCcWbAAAeCcYpAAAuAACyCcbpAAEYAABGAADmCclpCcgLAAEqCckrCcjhAABmAAA-AADgCcpPCcobAAAeAADGAAEmAAGsCfZTCd8NCcvPAAAcCdbbCcyVAABsCdEhCc1jAABgCc3rAACWCdDZCc6LAAASCdCdCc9XAAIACdBnCdAfAAFGAAEAAACYAADUAAAOCdGLAAASCdanCdRdCdKXAAIACdQjCdPZCdOpAAEYAABGAAAOAAFwCdZpCdYZCdVjAAEYCdXfAAFGAADMAAAOAABGAACYCd7fCdeVAAGuCdmjCdhhAABgCdjpAAD4CdlLAAASAABGCd6rCdphAACoCd5nCdsLAAASCd4ZCd3pCd2XCd1dCd0lCdztAAEsAACcAAGKAAAeAAFwAABGAAAOAACYAAAgAACaCeijCeNVCeGPCeBpAAEYCeDhAABgCeFnAAE4AACYCeIbAABsCeMrCeLdAADUAAAeAAAgCeTPCeQhAABgCeSnAAE4AACYCehbCegZCeXhAABgCefdCeenCebLAADuCedpAAEYAABGAACYAAA6AAAOAAAmCe-VCezpCesPCenhAABmCepfAAE0CernAAE2AACYCeubAABsCeyrCexdAAHAAAAeAAAgCe9rCe8PCe5hCe4dAABkAABcCe7ZAAFMAAAOAAEmAABiCfYrCfXnCfWZCfPhCfMPCfFLAACUCfHpAABmCfLdCfKXAACKAAAyAAA6CfObAACWAAAmCfVLCfSPAACUCfUbAADuAAAmAAA-AAAOAACYAAGiAAAiCmYRCgxNCfoVCflTCfgPAAAcCfidAAA6CfkfAAA8AADMCfnXAAAyAADOCf8jCfrrAAGiCf7hCfuLAAA-Cf6TCfxPAAAcCf1dCf0bAAFIAAAkCf5bCf4fAAFGAADMAAAkAADoAAB-CgmhCgPLCgApAAC2CgITCgHbCgEdAAFICgGfAAFGAADMAADGCgOXCgLPAAAcCgNlAAGKAAE8AADOCglTCgSPAAAcCggdCgVbAAFICgfrCgaXCgZpAAGqAADGCgenCgdpAAGqAADGAAFQAAAkCgkbCgjfAAFGAADMAAIKAADoCgwrCgvXCgudCgrbAAFICgtpAAGqAADGAAG0AAGyAAB-Ci5VChwjChHPChETCg3pAAEYCg_hCg6LAABoCg8ZAADyCg-XAAC-AAAQChBXAAC-ChDZAADyAAAQChGXAAC-AADOChphChQLChLXAAFwChPTChOfAAHQAAHyAADOCheXChbdChUpAAEYChaTChXrAADUChZbAABsAAAkAADoChdbAABsAAIKChoTChldChibAABsChkrAADUAAAkChnbAABsAAIKAADOChvrChspAAEYChudAADUAAEeAAB-CikLCiPhCiCTCh7PCh2pAABGCh4ZAADyCh6XAAC-AAAQCiBpCh-dAAFuCiAfAAFsAADMAAEmCiKpCiJrCiGPAAAuCiIXAAICAADOAADgCiOPCiNXAAC-AADOAAEmCijrCiapCiTPAAAuCiVXAAICCiXdAAHACiZfAAFsAADMCiiPCidXAAC-CihTCigbAAAgAADAAADOAAEmAAB-Ci4TCitPCiofAAFOCisrCirXAAC-AAHyAAEACi3hCi2rCizdCiypAAHAAAEmCi1bAABsAAIKAAFoAAA-AADoClVLCj4hCjnTCjKPCi_pAABGCjBjAABoCjFrCjEbAAAgAADGCjJdCjIbAAAeAADGAADUCjcjCjVdCjUbCjPfAAF0CjRlAAFYCjTnAAFSAAFWAAAmCjbfCjaZCjZbAAFyAAAmAAGwAADMCjkXCjfrAAB8CjjdCjipAAFuAAEmAADUCjmnAAGMAAFQCj3dCjujCjrPAABoCjtlAAGKAAE8CjwpAAFuCj2XCj1PCj0bAAAeAADGAAEmAADOAAGsCkcjCkPTCkEPCj9pAAEYCkDdCkAbAAAeCkClAADIAADKAAEeCkOrCkLdCkKlCkJbAAFYAAAmAADKCkNpAAEYAAEeAAB-CkbdCkalCkZrCkUPAADICkYXCkXbAAFYAAAmAADOAAB-AADKAAGsCk4TCk3XCk2dCknPCkibAAAeCkmpCklfAACqAAG4AADGCk1rCk0ZCkzlCkybCkxfCkwnCkvtAAEsAAEuAAEwAAG4AAAmAADKAAG2AAB-AAG0AAGyClUdClTXClSrClRZClGPClFfClElClBbAAAeClDpAAAuAADGAADKAAGuClQpClPlClOfClNnClMtAAEsAAEuAAEwAAGuAADKAAEmAAD8AAB-AADOAAGsCmXTCl4jCllPClapAAEYClkdCldbAAAeCljhCliXClhlAADIAAD-AAFiAACyAADkCl3dClyhClxXClwbClrlAAFYClvZClunAAFSAAFWAAFUAAAmAAFiCl2bCl1nAAFSAAEwAAAmAADkCmWhCmVXCmEPCmDdCl-bAAAeCmCpCmBfAACqAAG6AADGAADkCmUdCmTrCmSlCmRZCmQbCmPfCmOnCmNtAAEsAAG-AAG8AAG6AAAmAAFmAAFkAAFoAADkAAFiAAA-AADoCo8LCnhhCngTCmxNCmePAAAcCmofCmhVAAGuCmjjAAA-CmlrAAB6CmnbAAFGAAAgCmwdCmvrCmsVAACwCmuXAAB8AAHyAAEAAADMCnBPCm0jAABoCm8VCm7rCm4pAABGCm6dAABqAABcAAGiCnArCm_XAAB8AAAyAAGiCnVrCnQVCnJdCnGjAADUCnIZAAB0AAAOCnLXAAB8CnPZCnOfAAB6AADMAAAOCnUZCnTdAAB0AAA6AAAOCnfjCnebCnZVAABsCndZCncpAADqAAAuAAAOAAAgAAGiAAAiCoBVCoATCnzNCnmfAAGuCnyrCnxdCnqjAADUCnsPAAAcCnwXCnvbAABsAACaAAHyAADMAAB-Cn_jCn-nCn3PAAE4Cn9rCn6dAADUCn8ZAAEoAAAOAAB-AACYAABEAAAiCojjCoiTCoHPCoGnAAE4AACYCohrCoYdCoPNCoMXAADQCoOZAADeAAAOCoXZCoWnCoVbCoUlAAFYAADKAAAmAACYAAAOCogNCofZCoebCodpAAEYAAEeAAAeAAAOAAA6AAB-AAAiCo7NCo6XCo5dCo4TCo3nCoqPAAAcCo2rCotbAAIACo1ZCo0fCoztCoylAAEsAADKAACcAACaAAAOAAB-AACYAAAiAAG0AAGyAABEAAAwCvhRCraNCphVCpWjCpHTCpEfAAA8CpGrAAGiAAEACpNhCpKLAAA-CpMXAAAyAADOCpPrAAGiCpVBCpULCpTXAAAyAADOAADmAAB-CpeTCpZfAAA8CpdrCpcdAAA6AADMAADWCpgXAAAyAADOCqNjCpkrAAGiCqMdCp3hCpoLAAA-Cp2XCprpAABcCp1bCpuPAAAeCpwlAAGICp0TCpznAAGGAAFWAAE8AAAoAACsCqLBCqALCp7pAABcCp_XCp-bAAGEAAAoAACsCqKTCqDpAABcCqJXCqIPCqHbAAAeAAAoAABGAACsAADmAAB-AAB2CrZXCrYdCq7hCq6rCqXLCqUTAAB8CqWlAAGKAAE8CqpbCqaPAAAeCqolCqdBAACWCqnnCqmTCqlZCqkfCqjtAAEsAAE-AAEyAABUAADoAAFCAAFACq5lCq4pCqtPAAAuCq3ZCqwBAABmCq2fCq1nCq0tAAEsAAE-AAFCAAEyAABUAADGAAFAAADWCrXBCrWrCrDPCrAbAAAeCrCpAAAuAADGCrVlCrQpCrHLAAEqCrPZCrOtCrNfCrMnAAEsAAFCAAEyAAE-AABUCrULCrTbAAGEAADGAABGAAFAAADWAABgAAB2AACsCvgTCtthCsmLCr5PCrgpAABGCrsrCrjbAAAgCrlXAAB8CrrVCrqjCrpfAAB6AAHyAAEUAACsCr4jCrzVCrwXAAFwCryfAAHQAAEACr3dCr2bAAAeAAAoAAB2AADWCsbdCsErCsBVCr-jAADUCsApAAFuAAEmCsDXAAB8AACsCsabCsZjCsIBAAGECsOVCsLXAAFwCsNfAAHQAAEACsYXCsXZCsWfCsTpAADqCsVtAAIGAAFgAAEAAABUAACsAADWAAAWCslVCsgjCsffAAHQAADMCskrCsjfAAB6AADMAADWAAB2CtSVCs7jCsyPCsxBCssbAAF-CsuXAAEMCswZAAEQAAAQAAASCs2bCs1BAAF-AAASCs6dCs5rAADUAAAWAAAUCtRBCtGPCtFrCtAbAAAgCtCpAAAuCtEXAACKAAEUAADWCtQrCtNdCtKbAACWCtMpAABmAAEmCtPpAABmAAEmAADWAAASCtsBCtrdCtkbCtXPAAAeCtjXCtgjCtblAAF6CtfZCtenAAF8AAFWAABUCtilAAF6AAFAAACsCtqXCtpPCtorAACKAAAoAAAmAACsAAB2AAASCu3BCuMLCtxPAACUCt_dCt0bAAGECt-VCt5jCt4rAADUAAAWCt9rCt8pAAEqAAEmAAAWAAAmCuLVCuGjCuFfCuEbAAGCAAAUAADMCuKfCuJpAAFqAAEmAADMAAB2Cu2rCuZPCuQpAAAuCuYdCuTbAAAeCuXVCuWjAADUAAA-AACyAAEWCujVCuijCuddAADUCuhpCugfAAHWAADMAABGAAA-Cu1dCu0jCuzXCuyZCuxbCuwlCuvfCuunCuttAAEsAAGSAAGOAAEyAAGQAAAmAABUAACsAAA-AAB2AAGACvfLCvejCvFVCvErCu9dAADUCvBPCvApAAAuAAEeCvDfAAHWAADMAAB-CvddCvcrCvNPCvKbAAAeCvMpAAAuAAEiCvbXCvalCvZbCvYZCvXfCvWnCvVtAAEsAAEuAAEwAAEyAABUAAAmAADKAACsAAB-AAB2AABgAAASAACmCw7NCvuVCvtTCvojCvnZAAD8AAAOCvsnCvrZAAD8AAAOAACYAAAiCwUjCwTZCwSTCwJBCwAPCv1pAAEmCv_dCv4rAADeCv6LAACUCv-XCv9bAACAAAAoAACsAAB2CwIbCwDpAAEgCwHrCwGdAADeAAB2AAAuAACeCwNhCwMLAAA-AAAwCwRrCwQdAADeAAB2AAB-AAAiAAAOCwsBCwrZCwqnCwpTCworCwhhCwcbAACWCwgPCwfpAABmAADGAACeCwnLCwkPAACUCwmbAADuAACeAAHUAADWAAAiAACYAAAOCw6hCw5ZCw4TCw3nCw2rCw1LCw0fAAB6AAEyAAAwAADWAACYAAAiAAAOAABgAABeC7ARC11NCxUVCxRTCxIjCxDrAAGiCxHpCxGfAAA8AAEAAAAGCxObCxLfAAA8CxNrAABQAAEACxQfAAA8AACGCxTXAAAyAADOCyEjCyBpCxYrAABiCyAbCxpTCxcPAAEmCxihCxfdAABcCxhfAAD4AADMCxoBCxldAABcCxnfAAD4AADMAAB-Cx1hCxsLAAA-Cx0XCxvdAABcCxzfCxylAAGIAAE8AADMAADOCx_LCx-BCx5DAAASCx9XCx8dAABcAAB2AACsAAB-AADmAABCCyDrAAGiAAAGC1EDCzvhCzgbCy_pCyaPCyRTCyMLAABGCyOfAABuCyQdAAAeAADMCyTLAABGCyZXCyWdAAAeCyYrAAAgAADUAADOCy-TCyhLCyedAAFuCygZAADqAAGwCyvXCymdCylBAAHmAACUCyurCytZCysBCyrfAACoAADMAACUAAGwAADUCy9nCy0dCyzBAAHmAACUCy8fCy7ZCy6rCy5BAACoAACUAADUAAAQAADMAAFQAAFECzbTCzarCzFLCzEfAAB6AACQCzZdCzIPAAAeCzQXCzPlCzOfCzNBAACoAACUAACQAADECzYlCzXfCzWnCzVBAACoAACUAAFQAACQAADEAAGoAAAGCzfPCzerAAAgAAAGAAFECzuXCztpCzsdCzlLAAFuCzrrCzoPAAAuCzqBAAHmAACUAABCAAAAAADGAAC8C0pBC0aXC0RpC0APCz1rAAAuCz7TCz6bCz5dAAAeAADUAABCCz_dCz-bAAAeAABCAADUC0CLAAASC0QrC0PdC0OlC0NtC0MZC0LfC0KnAAEsAAH2AAH0AAHiAAH6AAHgAAH8AAHkC0TLAAASC0ZPC0YbC0XdAAAeAAGoAADGAABGC0obC0lPC0kTC0hpC0gfAABuAAHyC0jdAAAeAAGoAADOC0nLAAASAAH4AAC8C1DbC0uPC0trAAAgAAB-C1CLC1BXC1ApC0_dC0-lC09rC08ZC07fC06nC05tAAEsAAEuAAEwAAG4AAG2AAB-AADKAAG0AABmAAGyAACUAAF-C10XC1zpC1yrC1JPAAAuC1dhC1cTC1bdC1OLAAB8C1aZC1ZbC1YlC1XfC1WnC1VtAAEsAAE-AAFCAAEyAAFAAABsAABUAAB2AAFEC1xBC1wdC1vLC1uTC1tZC1sbC1rlC1qfC1pnC1otAAEsAAE-AAFCAAEyAAFAAABsAABUAAFEAABoAAB2AABgAADWAAEYAACsC35PC3MTC2BpC1-bC17fAABuC19rAAAgAAEAC2AfAACqAACGC2FbC2EdAAAeAAGoC25DC2oBC2nrC2mdC2lXC2ShC2NLAAB8C2PVAABkC2RjAABgAADGC2eVC2VjAADUC2dfC2clC2btC2aLAAC6AAA-AACCAADEAACGC2klC2jLC2ijAADCAADGAACyAADEAAC8AAAAAAAGC24hC2vLC2urC2tXAAB8AAC8AAAGC23VC22rC21jC20dAADUAAAAAAD2AAAGAACOAABmC3LVC3KjC3FhC3ErC3DXC3ALAAB8C3CdAADUAAAAAAC8AAAGC3JrC3IdAADUAAAAAAAGAAEYAABsC34DC3pbC3QrAAAgC3chC3bpC3ULAABGC3aBC3XVAAEiC3ZdAAAeAAGsAADoAAAGC3oBC3fdAAAeC3npC3mVC3lXC3kjAADGAADgAADOAAGsAAAGAAB-C33XC3upC3trAAAuAABCC32VC31rC30jC3zdAADUAAAAAAD6AAAGAAC0AAC8AACmC6_TC5EVC4fjC4QhC4DLC4AXAAFwC4CfAAHQAAHyC4LbC4GpAADGC4KdC4JrAADUAAAGAAGoC4PdC4OrAADUAABCAAAAC4YrC4TdAADUC4XpC4WbAADGAAAAAAGoC4eLC4dbC4cpAADGAAAGAABCAAHkC43hC42DC4rLC4qrC4ndC4mlAAGKAAHaC4plAAGKAAHaAAHeC41BC40pC4vbAAEiC4zrC4ydAABkAAAAAABCAAEmAACUAAAcC5DLC5CDC5BBC5ArC49XAAC6C4_bAAH-AAC8AAHeAAEIAAAcAAA-C6-DC6NLC5UhC5TXC5KrAAB8C5SjC5RpC5QbC5PdAAFuAAHwAAAmAAAGAAHeAAHYC52jC5hBC5gXC5fdC5efC5blAADCC5dpAAHoAADEAAEGAAHwAAHYC51bC50pC5zXC5yZC5xfC5wtC5vlC5udC5tnC5srAAEsAAB-AAEwAAHwAADKAAEuAAEGAAHcAAHYAABmAAAmC6MBC6LXC6KpC6JdC6IlC6HrC6GbC6FZC6EfC6DnC6CtAAEsAAHuAAHsAAEGAAHcAAAmAAHeAAHaAAHwAAEmAAHYAAEIC69BC6mjC6RhAABgC6lbC6kXC6jpC6idC6hZC6grC6flC6efC6dnC6ctAAEsAAH6AAH2AAEGAAHgAAHkAAHcAAHwAABGAAHYAAAmC68hC67XC66pC65dC64lC63rC62bC61ZC60fC6znC6ytAAEsAAHuAAHsAAEGAAHcAAAmAAHeAAHaAAHwAAEmAAHYAAA-AACUAAAcAAFEC9aTC8nNC8GbC7RpC7QPC7HVAAAmC7JjAAEmC7NDC7MnAAE2AACYC7PnAAE2AACYAAA4C8FrC7eVC7ddC7ahC7XLAACwC7ZZAAD8AAAOC7cPAAAmAAA4AAGoC7-DC7thC7mLC7lZC7kdAAB0AAGoAAAOC7sZC7rBC7qfAACoAACQAAAwAAAOC79BC7wLAAASC78PC77dC70XAACAC76nC75ZC74jAADeAAFwAAAOAACYAAFuAAA4AABmC8EZC8DjC8CdAADeAAB2AAEYAAAOAAAGC8mPC8NpC8MZC8LfAAE0AACGAAAOC8lrC8kdC8TVC8SZAAD8AAAOC8jDC8iZC8bhC8YLAAB0C8ajAADeAADGC8hBC8gXC8fjAADQAADGAAC8AABmAAAOAABsAAAAAAAGAAA4C9ZPC80pC8zDC8ubC8tnAAE2AACYC8yZC8xnAAE2AACYAAAOAABeC9YDC9XrC9WdC9VjC9IXC9BhC88LAAB8C8-VAADUC9ABAABgAAAwC9DVAADUC9HBC9GbAACAAABYAABmC9UZC9NhC9MVAADUAAAyC9TBC9SnC9RVAADUAAAyAACYAABmAAAOAAGmAAGoAAAGAABeAAA4AAAi"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06619
