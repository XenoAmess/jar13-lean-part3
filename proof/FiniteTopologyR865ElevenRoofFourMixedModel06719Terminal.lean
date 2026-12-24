module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel06719MaskWindow013

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1920, 1984, 2016, 2016, 1792, 1536, 0, 0, 0, 0]

def facets : List Nat := [130, 132, 136, 144, 257, 258, 260, 296, 304, 513, 514, 552, 560, 580, 584, 592, 1025, 1026, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[68, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [40, 80, 272, 288, 528, 544, 1040, 1056], [130], [257], [132], [513], [514], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24582, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨396, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25065, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065449, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1064966, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨24768, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1065152, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065123, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨165, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1584, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨1685, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨1945, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25232, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2704, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2316, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3861, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨1068819, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (0,8), (4,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨198, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨3232, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨199824, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨198144, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨8784, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨8854, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3337, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3077, ⟨[(1,7), (3,7), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3267, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨396288, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1188400, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨393376, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2341, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨6156, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196656, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨24677, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9114, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526348, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49164, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4210700, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41872, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨199173, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065061, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114522, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1188864, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨1066080, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨3360, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨458, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41408, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1180105, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114192, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1122816, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨1310912, ⟨[(2,8), (3,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17413, ⟨[(1,7), (3,7), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨214160, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨297, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17040, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4752, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨30825, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26944, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5253, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3145734, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨34181, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196757, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1179744, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨2236512, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨30730, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2171392, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1081734, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41065, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352768, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨205315, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨5280, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2234377, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14346, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41280, ⟨[(2,6), (4,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2170960, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1193993, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201872, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2374, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1065987, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨336390, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10246, ⟨[(2,7), (3,7), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3146122, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3150979, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨10341, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10560, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3670154, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081354, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5242890, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3145920, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨524490, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1619, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨336485, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (2,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1130640, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨205408, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨28684, ⟨[(2,6), (3,6), (3,7), (4,7), (2,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130122, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6291658, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196691, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨33801, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197017, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327824, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1310726, ⟨[(2,7), (3,7), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17603, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5315, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1198368, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨26915, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1179651, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨9219, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨9312, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨287040, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨31753, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199328, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨213664, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201376, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2236419, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨287011, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2170931, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨8755, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨1147152, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1132816, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41744, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨27408, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114163, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1123376, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨213509, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201349, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327952, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393504, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2171952, ⟨[(2,6), (3,6), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2237440, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨330, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081664, ⟨[(2,6), (4,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2261001, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3174, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5226, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1115744, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨262412, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228229, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3145891, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1131008, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨205904, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨327733, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327766, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49321, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2646, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4698, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1181264, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨42156, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40970, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨266252, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655520, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24970, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105738, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9642, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10403, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41379, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162832, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589968, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨615040, ⟨[(3,5), (4,5), (2,6), (3,6), (0,9), (2,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨681088, ⟨[(3,5), (4,5), (2,6), (3,6), (1,9), (2,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨4325792, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41350, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1071209, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12422, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105350, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9382, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨2164384, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330240, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨395824, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨330800, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨279840, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1817, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279312, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨198933, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨2832, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨262437, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨199363, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201411, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨592384, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨49354, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨398336, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨803946, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨7133184, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4325385, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655369, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5129, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393221, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨263957, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨4880, ⟨[(0,8), (4,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨202000, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨267269, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199952, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17708, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201225, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨229897, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4665, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33337, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2613, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨199270, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨229994, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201322, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4325482, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228326, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655466, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393318, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33370, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201504, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16949, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨213606, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16982, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4261482, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591466, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2164326, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨329318, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33898, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4259930, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589914, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162774, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨594992, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨4259897, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162741, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589881, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4261385, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591369, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2164229, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨329221, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5408, ⟨[(1,8), (4,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1196037, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨594432, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨17510, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨345136, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨344576, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨262470, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨33552, ⟨[(0,8), (4,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2229846, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨656986, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4327002, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394838, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1319477, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3395, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨230672, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨214102, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨230490, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201818, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199766, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BgSFAnfDARaNAG1HAAGPAAAkADSLAAJBAAAKAB1JAA8hAAXTAAOVAAAUAAQbAAAsAASjAABAAAUlAAEcAAWXAAEgAAA2AAxVAAajAABAAAcRAAEEAAebAADYAAgpAABgAAilAAEcAAkXAAEKAAmdAAHMAAoZAAEMAAqfAAGuAAsnAAGyAAurAAG0AAwtAAGwAAFuAAzlAAEcAA1jAABAAA5bAA4XAACgAAA2AA7pAABgAABUABgTAA_RAAEEABBVAAAUABDbAAAsABXjABGpAAB8ABIXAAEgABKdAAGkABMlAAGaABOZAAEiABQfAAGcABSnAAGYABUrAAGWABWtAAGUAAFuABfpABadAAAIABclAADKABeXAAEgAAA2AABUABubABjXAACgABtlABmRAAEEABojAAGaABqdAAAAABspAADKAAEWAAFQAB0pABxlAADKABzdAAAIAACIAABiAB3RAAEEADLTAC4hACRVAB8jAAAqAB-dAAHMACAbAADYACCXAAEKACEpAAEOACGZAAEMACIlAAGsACKfAAGuACMnAAGoACOrAAGqACQtAAGmAAFuACnjACUbAAC6ACWpAAB8ACYXAAGOACadAAGiACcZAAGSACelAAGaACgfAAGQACinAAGYACkrAAGWACmtAAGUAAFuACtbACqlAACeACsXAACgAAA2AC3pACwdAAAIACylAADKAC2XAC1nAABGAAFAAAA2AABUADAVAC9pAC8lAADKAADIAC_dAAHMAAC4ADGjADDpAAB8ADFlAAGaAADIADKXADJZAAA-AACYAAAoADRdADObAAAAADQfAABIAABMAABsAFaJADVRAAEEAE1jAEiVADhBADahAADCADcTAAC0ADebAADWADgpAADUAABiAD5hADkTAAAqADmbAAEYADolAAEcADqpAABgADsXAAHqADudAAHkADwZAAHoADyfAAHmAD0nAAGyAD2rAAG0AD4tAAGwAAFuAEPTAD8bAAAsAD-lAAHcAEApAAEkAECXAAEgAEEdAAGkAEGZAAEiAEIfAAGcAEKnAAHYAEMrAAHWAEOtAAHaAAFuAEZbAESXAACgAEUdAAAAAEYlAEXpAABUAAEWAAFQAEdlAEcpAADKAABiAEhdAEgpAAAIAABiAACIAEwhAEpTAEmBAADCAEoXAAEgAAAmAErBAADCAEvXAEuZAAA-AACMAAAmAE0XAEzZAAA-AACMAAAmAFRVAFETAE7hAE6lAAEcAAA6AE9dAAGkAE_XAAEgAFDlAFCpAADKAADQAAA6AFIhAFHlAAEcAAA6AFQdAFPZAFMbAAAAAFOlAAEqAAA6AADiAADgAFZlAFUhAAEcAFYTAFXXAAEgAAAmAAAqAAA6AFcRAAEEAGiTAGBhAFyjAFlBAFiVAAAqAFkXAABOAAAmAFrbAFoXAACgAFqVAAAqAAAmAFtVAAAqAFxXAFwZAAA-AACMAAAmAGAlAF1bAACeAF9VAF4BAAHEAF6pAADKAF8nAAEsAAEuAF_XAAFQAAAmAAA6AGZVAGYjAGJBAGGpAADUAGIlAAF2AADIAGXlAGMpAADKAGOXAAA2AGWdAGRbAAAAAGTZAAEqAGVfAABIAADsAAC4AADIAABAAGhjAGglAGdpAADKAGfZAAEqAACMAADIAABAAGohAGnXAGmZAAA-AABuAAAcAG0jAGzdAGyVAGtBAABmAGvbAAAAAGxfAABIAABMAAAUAABsAABAAIrBAG4LAAAKAHoVAG7PAAAkAHRjAHGJAG_hAADCAHBTAAC0AHDbAADWAHFpAADUAABiAHIbAADWAHOTAHLhAAAqAHNlAAF2AADIAHQdAABmAAAaAHZTAHUJAAC0AHYhAHXlAAHEAAA6AABAAHlhAHeJAHdlAAEcAAA6AHiRAHhXAAAyAAAcAHkdAABmAABsAHndAABmAADgAIIjAHrPAAAkAH9JAHuhAADCAH2TAHzRAHyXAACaAAAmAH1XAAEgAAAmAH6bAH5XAACgAAAmAH8pAADUAABiAIHTAIEhAIBbAACKAIDXAABOAAAmAIGlAAF2AADIAAAUAIKPAAAkAIgJAIXRAISTAIPbAAAsAIRlAAHSAAA6AIWhAIVlAAD8AAA6AAAqAIflAIahAAEcAIeTAIdXAAEgAAAmAAAqAAA6AIqhAIpTAIolAIlbAACeAInpAADKAABUAAA6AAAUAABAALHbAJmTAIvJAAAsAJHhAI6LAIzjAAC6AI1VAADYAI3lAACeAI5XAACgAAA2AJGRAI9PAAAkAI_XAACaAJBlAACeAJFjAJEVAAAqAAAmAAA6AABqAJJPAAAkAJbLAJUjAJNVAADYAJRRAJQlAAD-AADIAJTrAAB-AAE6AJWVAADYAJaRAJZXAACaAAAoAADGAJlRAJkjAJfXAACaAJjVAJilAAHSAADIAAAmAABAAABqAKiRAJpPAAAkAKFhAJ-JAJzVAJujAAEYAJwLAADYAJylAAD8AAA6AJ1lAAD8AJ3XAACaAJ9jAJ6rAACUAJ8fAACSAADEAAA2AKCLAKBXAACaAAAcAKEXAACaAAAcAKPLAKIVAADYAKOjAKLlAAD-AKNXAACaAAFQAAAqAKbJAKYjAKTXAACaAKXVAKWlAAHSAAFQAAAmAKaXAACaAADeAKhjAKgVAKfXAACaAAAcAAAUAABAALCJAKzhAKoVAKnLAADYAABqAKqPAAAkAKyLAKtrAACUAKvjAABAAKxXAACgAAAwAABqAK3VAK2LAADYAABqALBjALALAK7rAAB-AK9PAAAkAK_XAACgAAAwAABqAAAqALGVALFLAADYAABqAAFYAOnVAMuLALljALahALNJAABAALPTAAAqALRPAAAkALXRALUlAAD-ALWXAABYAAAcALZdAAHMAAAaALclAAGaALiTALfJAAAUALhPAAAkAADIALkdAAHMAACIAMFTALoJAAAUAL2hALrpAAEOALtXAAEKAL1ZALwPAAAkALylAAGsAL0nAAHKAAFyAACWAL4PAAAkAMERAL7XAABYAMBpAL-dAAAIAMAlAADKAADIAMDZAAHGAACWAADGAMfhAMUJAMJpAABgAMLXAAEKAMNlAAEcAMTZAMQPAAAkAMSnAAG2AAFyAACWAMaRAMXPAAAkAMZXAABYAAAcAMcPAAAkAMedAAHMAAAaAMhPAAAkAMrJAMkdAAHMAMmXAAEKAMqlAMppAADKAABiAACIAMtdAAHMAAAaANwJANJhANCjAMzTAAAqAM1PAAAkANBRAM4lAAD8AM6XAACaAM8pAABgAM-dAAHkANAfAAHiAAEeAABqANEPAAAkANIRANHlAAD8AAA6AABqANfTANeRANNPAAAkANZjANQlAAHSANSXAACaANUpAAEkANWdAAGkANYfAAHUAAEeANbXAACaANdlAAHSAAA6AABqANnjANmpANjlAADKANldAAAIAACIAABiANpPAAAkANvdANuRANtpAAAIAABiAABqAADgAOMTAODhAN0jAAAqAN6pAN3PAAAkAN5lAADKAAA6AOCRAN9XAACaAN_PAAAkAOBlAAHSAAA6AABqAOFPAAAkAOLjAOKlAOJRAAHSAABqAADIAABAAOchAObRAOQPAAAkAOWjAOVdAOUXAACaAAAcAAAaAOapAOZdAAAIAAAaAAA4AABqAOePAAAkAOmjAOldAOkRAOjlAAHSAADIAABqAAAaAABAAQZjAPmLAPLTAO6hAOtJAABAAOvPAAAkAOxlAAGaAOzXAAGOAO1pAAB8AO5ZAO4RAAGeAAAwAAF0AO8PAAAkAPIJAPFRAPAlAAD-APCXAACaAPEZAAF6AAF0APHXAAEgAAAwAPKlAAGaAADIAPbhAPOJAABAAPaRAPRPAAAkAPTlAAD-APZdAPWpAAAIAPYXAACaAAAcAAAaAAFYAPdPAAAkAPhJAPgpAAB8AABiAPlRAPklAAD-AADIAAAYAQCJAQBRAPuTAPrPAAAkAPtXAACaAAAmAP4hAPxPAAAkAPzpAABgAP1lAAD8AP3XAACaAAAmAQApAP7PAAAkAP9lAADKAP_dAAAIAACIAABiAABqAQYTAQRhAQQRAQLpAQIPAAAkAQKXAACaAAAmAQNXAACaAQPPAAAkAAAmAABqAQXRAQUPAAAkAQWlAAHSAADIAABqAAAUAQ_hAQoJAQdPAAAkAQjRAQglAAD8AQiXAACaAAA2AQnLAQmpAABgAABUAABqAQ2TAQ1pAQslAADKAQuPAAAkAQ0LAQzXAQynAAFmAAFyAAA2AAA6AABUAQ-RAQ5PAAAkAQ9LAQ8XAACaAAAcAAAUAAFYARZTAROJARHRAREXAACaARGZAAF6AAF0ARJPAAAkARNLARMXAAEgAAAwAABqARQPAAAkARYLARXRARWpARVlAADKAADIAABUAADGAABAAAAqAc0bAT3BAReVAADWASgLARhPAAASAR_JARkTAADqARwpARrHARojAADUARqhAAD0AAAqARthAAD0ARvjAADUAAAqAR-lAR5HAR0RAABqAR2hAAEaAR4dAAAAAAAOAR7hAAEaAR9dAAAAAAAOAABkASZhASITASDjAACKASFlAACeASHpAABiAABkASQpASNHASMXAACgAAAcASPdAAAAAABsASWRASTHAABqASVdAAAAAAAOASYdAAAAAAAOASfpAScjAADUASeXAACgAAAoAABgAS4jASjpAADUAS1PASqTASnhAACKASpJAAAuAABgASwHAStRAAACASvdAAAAAABWAS0hASzJAAB6AAAUAAEOAS3dAAAAAAAOATkPATVRAS8HAAACATOJAS_TAAAuATNhATMpATDlAADIATFdAAAAATHfAACEATJrAAB2ATLXAACgAAA2AAB8AAAqATUpATThATSTAABiAAAUAABAAAB8ATdJATYTAAAuATcpATblAADKAAD-AAB8ATjhATiTAThlAACeAAD-AAAUAABAATqhATppATolAADKAAA6AAB8AT2JAT1TATwRATvXAACgAAAmAT0pATzlAADKAAA6AAB8AAAqAABAAWXHAVqPAT7RAAACAT9dAAAAAUnpAUAlAADKAUSTAUJVAUELAAFMAUGhAABiAUIJAAAuAAD8AULXAACgAURLAUOJAAAuAUQhAABiAAD8AABYAUUXAACgAUmJAUlhAUeVAUZLAAD2AUbrAAB2AUdjAABUAAD-AUkLAUhrAAB2AUjjAABAAAA2AABYAAFQAAFaAVLJAU4LAU1hAUsVAAFMAUuTAAAuAUwlAADIAUyXAACgAU0jAABAAAA2AU3TAAAuAAEWAU6XAACgAVKVAVHhAVGjAU_ZAACYAVBrAAECAVDTAAAqAVFfAAEoAAEGAAB8AVJTAAAuAAEWAABWAVphAViTAVbLAVQXAACgAVSVAAFMAVUlAACeAVWZAAFIAVajAVZfAAEoAAEGAAA2AVdXAACgAVhVAVgjAAAqAAB8AABWAVmLAVlXAACgAAFeAVoXAACgAAFeAABgAWUpAVtdAAAAAVvlAADKAVxXAACgAWDTAV0hAABiAWCJAV9LAV4fAACsAV6VAAAUAV8jAAA4AAA2AWBVAWAjAABUAAA6AAAmAADIAWTJAWShAWLVAWILAAD2AWKjAABUAAA6AWRLAWOfAACsAWQjAABAAAA2AAAmAAFQAAAcAWWdAAAAAAAOAYrTAXEhAW3PAWcJAAAuAWsjAWfVAAAqAWlLAWidAAAAAWkZAADiAAF0AWndAAAAAWrRAWqpAABiAABWAABqAWupAABiAW2LAWxVAAFMAWzlAACeAW1ZAAFIAAFqAAB8AW5pAABiAW_jAW8VAAAqAW-dAAAAAAAOAXDLAXClAACeAABkAAB8AX0JAXHPAAAuAXnpAXeRAXRjAXMVAABUAXOXAACgAXQfAADwAADEAXTXAACgAXbVAXWdAAAAAXYfAADwAXarAAB2AAEIAXdfAADwAADEAXmLAXhjAAA4AXjVAAAUAXlXAACgAAAwAABqAXrRAXqdAAAAAAAOAXzLAXyjAXvVAAAUAXxXAACgAAAwAABeAABqAYWPAYLLAX4VAAFMAYEjAX_RAX-pAX9fAACEAADEAABgAYDpAYClAAA6AAD8AABgAYIRAYHfAAFEAADEAYKXAACgAAAwAYVpAYQVAYPjAABUAABAAYURAYTfAACEAADEAABqAABgAYqpAYhjAYaVAABUAYeLAYdlAADKAADIAYglAADKAADIAYpLAYmVAYlrAAB2AAE6AYoXAACgAAAoAABAAABgAaxVAZYjAZLPAYwLAAFMAZCJAY9hAY8RAY1pAABUAY3XAAAoAY5ZAACYAY7dAAAAAAFGAABqAY_pAABUAZBdAAAAAAEWAZKRAZFpAABUAZJhAZIZAAFIAAGIAABgAABqAZRJAZOpAABUAZQdAAAAAAAOAZTpAABUAZXhAZWdAAAAAAAOAABgAaCLAZbPAAFMAZxJAZqpAZfhAAD2AZhXAACgAZjrAAB2AZpZAZmdAAAAAZolAADKAAFQAACOAZuhAZtrAAEAAACwAZwdAAAAAAAOAZ7hAZ2RAZ1dAAAAAABsAZ6pAZ5dAAAAAABsAABeAaBpAaARAZ_XAABYAAAcAADGAABgAacPAaVhAaOJAaNpAaIrAAB2AaMRAaLfAACEAAEIAABqAAB8AaURAaTpAaSfAACEAAGKAAB8AABqAabJAaapAaZZAAFIAAGEAAB8AABAAaqhAappAamJAalRAaidAAAAAaklAADKAAA6AABqAaodAAAAAABsAAB8AawJAavpAaudAAAAAADgAAB8AABAAcFhAbsJAbNPAbERAa5pAa4fAACEAADEAa_jAa8LAABAAa-ZAAFIAAF0AbBlAADIAbDZAAFIAAFqAbMLAbHjAABAAbJrAAE6AbLXAACgAAAwAABqAbfpAbYLAbRjAABAAbTrAAB2AbVXAACgAbXlAADKAAA2AbeRAbbdAAAAAbdfAADsAADEAABqAblLAbijAABAAbkrAAFKAACwAbrRAbqjAbpdAAAAAAAOAAB8AABqAcERAb5PAb0jAbzLAbyfAAFEAADEAAAUAb4pAb3fAACEAADEAAEkAcDLAb-pAb9dAAAAAABsAcCjAcBdAAAAAAAOAAEkAAAUAAFYAcfJAcejAcVpAcKXAACgAcOLAcNlAADKAAFQAcURAcTPAcSfAACEAADEAAAmAAAwAcdLAcaPAcZnAAEuAAHAAccdAAAAAAAOAAEOAAAqAczLAcyjAcrPAcqRAcppAcmlAAA6AcodAAAAAAHQAABgAAFYAcxRAcwpAcvdAAAAAABsAABgAAAYAAAqAAAUAiepAhRRAdQHAdLBAdGVAc7LAABqAc9jAADUAc_PAAACAdDTAdClAADKAAA6AdFdAAAIAAAMAdIjAADUAdKLAABqAADYAdNPAAACAdPdAAAIAAAMAeGBAdhLAdUPAAASAdeJAdXhAAD0AdbTAdadAAAIAAAMAdddAAAIAAAMAdgdAAAIAAAMAeFVAdkjAADUAd0TAdrJAdoPAAAWAdqdAAAIAAAMAdzhAdudAAAIAdyPAdxrAAB2AAB-AAAMAABAAeAPAd_hAd-JAd5dAAAIAd7lAADIAd9rAAB2AAB-AAAsAAC6AeEhAeDdAAAIAAAMAAC6AADYAf6JAfHhAeyPAeVjAeSVAeNLAABAAePTAAAqAeRfAACEAACGAeULAABAAADYAehTAeYdAAAIAeeVAebLAAAUAedfAACEAACGAegZAABuAAF0AevVAesLAellAADIAenXAAAmAepZAACMAerrAAB2AACOAeurAAB2AAB-AexrAAB2AAECAfAVAe5jAe2LAABAAe4dAAAIAAAMAe9LAe8dAAAIAAAMAe_dAAAIAAAMAfGLAfDjAABAAfFdAAAIAAAMAADYAflTAfYLAfLVAAAUAfVjAfSPAfPlAAA6AfRZAABuAAF0AfUdAAAIAAAMAfXZAAF6AAF0AfcPAfbfAACEAACGAfkVAfhjAfgdAAAIAAAMAfjdAAAIAAAMAADYAfzjAfsVAfplAADKAfrdAAAIAACIAfyLAfvlAADKAfxdAAAIAACIAADYAf5VAf4LAf3ZAAHGAAGEAAC6AAAqAg2LAgnPAgYjAgLVAgAlAAA6AgKTAgDhAAAqAgFXAAAmAgHZAACMAgJrAAB2AACUAAAsAgXTAgShAgPdAAAIAgRZAADiAAF0AgUlAAA6AgWfAACEAADEAAAsAgiVAghTAgcXAAAmAgerAAB2AggZAACMAACOAAAsAgmhAglrAAB2AAECAAEYAg1TAgshAgrdAAAIAAAMAgwVAgvlAADKAADIAg0jAgzlAADKAADIAAEYAAAsAhEhAhDTAg6dAAAIAhCVAg9jAAAqAhBPAhArAAB2AAB-AAAMAADYAAAsAhQTAhPVAhOjAhLPAhKfAACEAACGAhNlAADKAADIAABAAADYAAAsAhTdAAAIAiLTAhyBAhjVAhiPAhfhAhajAAAqAhcLAAASAhelAADKAADaAhhXAAAyAAByAAAMAhljAADUAhxLAhqJAhpPAAASAAAMAhwhAhvXAhulAADKAADaAAByAAEYAADYAh2HAh1lAADKAADaAiKLAiJXAiIPAh_jAh8hAADeAh-lAAA6AADaAiBVAAAmAiDJAAAcAiHhAiGlAADKAADaAAEYAAAMAAByAABqAidJAiahAiVLAiQBAAD0AiUPAiTlAADIAADaAAAMAiZPAiYlAADIAADaAAAMAiclAADKAACIAAAsAlURAkFLAjePAjDVAikBAAASAi-hAizJAiojAABAAiqTAAAUAisHAAACAiulAADIAiwZAACMAiyXAAAmAACWAi1HAAACAi5jAi4TAAAqAAAsAi7XAAAmAi9ZAACMAACWAjCTAjBJAAAUAABgAABiAjdjAjGBAAASAjWTAjPJAjKhAABAAjMHAAACAjOZAABuAAF0AjRHAAACAjVhAjUZAADiAAF0AABgAjchAjZHAAACAjbJAABAAAAsAABiAABUAj0JAjvTAjmBAjjVAAAUAjllAAFgAABkAjoVAAAUAjulAjrHAAEQAjtjAAD-AABUAABkAjzhAjylAAD8AABkAABiAkEhAkDTAkClAj5BAAFgAj7HAAEQAj9jAAD-AkBVAkAdAAFWAAAMAABUAABkAAAsAABgAlTVAk6TAkTBAkOJAkLPAAAWAkNlAAF4AABkAkShAkRjAAAqAAB8AABgAktJAkiPAkXHAAACAkhjAkahAAAqAkcXAAAcAkeZAABuAkgdAABsAABwAAB8AksjAkrlAkmhAAAqAkoHAAEQAkqdAAFaAAAMAABkAAB8Ak1HAkwPAAACAk0hAkzlAAEQAABkAABgAk5hAk4jAAAqAAB8AABgAlShAlLPAlKJAlJjAlABAAB6AlCHAAACAlEXAAAoAlGZAACYAlIdAABoAABwAAB8AAAsAlRjAlQJAlPlAAD8AABkAAAsAAB8AABiAADYAmoJAl7PAloLAlhhAlaBAAASAlcjAABAAlgVAlfXAAAmAACoAABUAlnTAlkBAAASAlmXAAAcAACoAABiAl6VAl5jAlwBAlthAAB6AlvTAAAWAABiAl0hAlzXAAAoAACoAl4TAl3XAAAcAACoAABiAAB8AADYAmZLAmYdAmFBAmATAAGgAmEhAmDlAAEaAABkAABiAmJHAmIfAABIAABcAmXjAmWfAmNhAABAAmVTAmQVAAAUAmUXAmTlAAFSAABkAAAwAABiAABcAABeAAAMAmnjAmmVAmfBAmedAABmAAAMAmldAmkfAmjHAABIAABqAABcAAAMAADYAAB8AneTAndhAnGjAm1BAmuVAAAqAmyPAmxLAAASAADYAm0dAAD4AAAMAm9PAm6LAm5XAADeAACoAm8VAAAqAADYAnFdAnEfAnDXAnClAAFQAABkAACoAABcAAAMAncVAnPBAnMPAnLLAAASAAB8AnOlAAHEAABkAnbLAnUPAnTXAAAmAACoAnaHAnZdAnYfAABIAABcAAAMAABeAAB8AABUAABgAAAsBBHHAyYBAsRVApoLAnlRAABqAorTAoIhAnpJAAAUAnrjAAAqAntdAABmAnvXAAAyAoBNAnyZAAF0An0bAADYAn2PAAASAn4lAAHEAn6fAADEAn8nAAHAAn-rAAHCAoAtAAG-AAFuAoHbAoEPAAASAoGpAABiAAAOAAByAoKJAAAUAoMPAAASAocNAoPdAABmAoblAoSjAAF2AoUZAAEqAoWXAAAyAoapAoZnAAEsAAE8AAC4AADIAoqlAofjAAF2AohdAABmAoppAokZAAEqAoobAonnAAEsAAE8AAAMAAAOAADIApjJApOhAovPAAASApFNAoyjAABAAo0dAABmAo2bAADYAo4ZAAF0Ao6XAAAyAo8lAAEaAo-fAADEApAnAAG8ApCrAAG6ApEtAAG4AAFuApHlAAEaApLbApKpAAD2AABkApNdAABmAAAMApQdAABmApilApTZAAEqApVjAAF2ApbbApYXAAAyApanAAEsAAFmApdXAAAyAphNApgnAAEsAAFmAAByAAHQAplPAAASApndAABmAABsAq0jAqPhApsTAAAqAqIJApvPAAB6ApxXAAAyApzlAAF2Ap1dAABmAqDNAp4fAADEAp6bAAEYAp8ZAAF0Ap-nAAFyAqArAAESAqCtAAFwAAFuAqHbAqGpAABUAAAOAAAMAqKXAAAyAqORAqNPAAACAAAcAAFeAqRlAAF2AqTdAABmAqzTAquJAqXRAAFYAqnNAqaXAAAyAqcrAAESAqeZAAF0AqgbAAAsAqifAADEAqknAAFyAqmtAAFwAAFuAqpPAAAWAqtbAqspAABUAAAOAAAMAqyPAqxRAAACAAD8AADIAAHQArKRArBTAq4JAAFYArAhAq7XAAAeAq9lAAEQAq_PAAACAAA6AABAArDXAAAeArFPAAACArJhArIlAAEQAAA6AADeArmTArPhArOlAAHEAAD-ArTPArSJAAAWAABAArllArWZAAEqArkJArbNAranAAEsAAEuArddAABmArjbAripArhnAAEsAAEuAAAOAAAMAABAAAA6AsMJAsJhAr4PArrZAAB0ArtdAABmArxNArwlAADIAAD-ArzXAAAyAr3bAr2lAADIAAD-AAByAsIlAr7ZAAEqAr_NAr-nAAEsAAEuAsBdAABmAsHbAsGpAsFnAAEsAAEuAAAOAAAMAAA6AsLZAAF0AAGeAsQhAsPXAAAyAAFeAABAAwdLAuAjAsVRAABqAtJJAsYhAABAAs2TAsbdAAGgAsdXAAGMAsvNAsglAAF2AsibAAAsAskPAAASAsmfAAGKAsoZAAGIAsqnAAFyAssrAAESAsutAAFwAAFuAs1bAsyPAAASAs0pAAA4AAAOAAByAtGdAs9NAs6bAABCAs8pAABQAABiAs_nAAFyAtBfAABIAtFbAtEZAAC8AAHKAACSAtIlAAF2AAHQAtzTAtohAtNdAAD4AtPXAABOAthNAtSPAAASAtUbAAC6AtWZAAGEAtYfAAGGAtalAAF2AtcnAAFyAterAAESAtgtAAFwAAFuAtjPAAASAtnbAtmpAABiAAAOAAAMAtqPAAASAtuNAttlAAF2AADIAtypAtxlAAF2AADIAABgAt1PAAASAt_dAt8NAt7XAt6ZAAA-AABuAAAcAt-fAABIAAHUAABsAuCRAABqAvGJAupTAuGdAAGgAuabAuNhAuKlAAEaAuMXAAGMAAA2AuPXAAGMAuZlAuSZAAEqAuUNAAAsAuWpAAHeAuYPAAASAAAOAAA2AucXAAGMAuoNAunlAughAAEaAuiPAAASAukZAAEqAumnAAEsAAFAAAA2AAByAvFhAuslAAEaAu2NAuzbAuwdAABCAuyXAACmAAA2Au1pAABgAABUAu4PAAASAvAbAu_pAu-XAu9ZAAA-AAFqAAA2AABkAvEdAvDfAABIAABcAAAMAAAqAwKhAv3TAvibAvTdAvMlAACIAvONAABCAvQpAABiAvSPAAASAABkAvdlAvWXAAFQAvYNAAC2AvapAABiAvcPAAASAAAOAvhXAvgZAAA-AAFqAAA2AvodAvllAAHQAvnpAAEWAABUAvuXAvrnAABGAvtPAAASAAFAAv2NAv1lAvyPAAASAv0nAAEsAAFAAAA2AAByAwDbAv-dAv7NAABCAv9ZAAC8AAF6AwCXAwBZAAA-AAF6AAFeAwFPAAASAwJdAwIfAABIAABMAAAaAwcTAwNPAAASAwbdAwUNAwTXAwSZAAA-AACYAAAoAwalAwZbAwYZAAC8AACYAAEYAADIAABoAAAqAxnjAxERAw1hAwuTAwnJAwkPAAACAwmXAAAeAAAmAwpXAAAeAwrdAAD4AwtPAAACAAAmAw0JAwxPAAACAwzXAAAeAAAmAAAUAw3lAAEQAxBJAw-TAw7XAAAeAw9PAAACAAAmAxAXAAAeAAFQAxDPAAACAADIAxUTAxLhAxIdAAD4AxKXAABOAABYAxRJAxQXAxPZAAA-AAHGAABYAxTlAAF2AAD8AxmJAxdhAxYPAAB6AxcXAxbZAAA-AACMAAAmAxjdAxiXAxhZAAA-AAHGAABYAxllAAF2AAFWAAAUAx1RAxqPAAACAxuJAxtlAAEQAAA6Ax0hAxzTAxylAAEQAAA6AAAUAABAAyPJAyKPAyJlAx6hAADIAyITAyBNAx-dAABsAyAXAAAcAABYAyHbAyEdAAAaAyGXAAAcAABYAADYAAAqAAD-AyOlAyNZAAEqAACMAAA6AyXhAyWTAyVlAyUXAAFQAABYAAD-AAAUAABAA0-RAybPAAACAzfJAzMLAy3VAywhAyhlAAD8AyjTAAAUAyljAABAAyvpAyoXAAAeAyqbAAD2AysdAAGCAyuNAABgAAAMAADUAyyTAAAUAy0dAAGCAy2lAAEQAAHQAzFNAzEbAy7TAAAsAy9XAAAeAy_lAAEQAzDhAzCjAABAAAA2AAFQAADWAzLdAzIlAAEQAzKXAAAeAAA0AADMAzeNAzPXAAAeAzdbAzSTAAAsAzahAzVlAAD8AzZjAzYVAAEYAAAmAAA6AzclAAEQAAFQAAE2AAAKA0bLAz6VAzjdAAGCAz5TAzwhAznXAAAeAzpjAAAqAzvpAzsbAABiAzuNAAEOAAAMAADUAz0NAzzlAAEQAADIAz4pAz3lAAEQAADIAAAOAABsA0KNA0JbAz-XAAAeA0GhA0FTA0ClAAEQA0EjAAC6AAA2AAAcA0IlAAEQAADIAADWA0UhA0TTA0SdA0PlAAEQA0RXAAAeAAA0AADMAAC0A0ajA0ZdA0YlAAD-AADIAADMAADCA0vhA0qTA0fXAAAeA0pVA0obA0jpAABiA0llAAEQA0njAAAqAAA6AAE2AAAmA0uNA0tXAAAeAAAcAAAKA01TA00NA0zlAAEQAADIAAAKA09bA08jA07VA06lAAEQAADIAAAUAABAAADqA9EbA5NVA3OLA2JJA1OhA1FTAAAUA1HjAABAA1LPA1KpAAD2AADUA1NpAAD2AADUA1QTAAAUA1ijA1XlA1UZAAEqA1WnAAEsAAHKA1hdA1aNAADYA1ePA1dXAAAmAAFQA1gpAABUAABkAAHQA1ydA1lZAAC8A1nNAADYA1xPA1qXAAAmA1sfAABIA1wnA1vlAAEsAAFQAAFmAAFkA18XA11PAAAmA17pA14ZAAA-A16nAABGAAHKAADUA2IlA2HpA2ANAADYA2GPA2DZAACMA2FnAAEsAAFmAAFiAADUAAFQA2tPA2ajA2RTA2OhAAAqA2QlAAA6AAD8A2TlAAA6A2ZdA2WNAAAMA2YXAAAmAAFeAAFaA2cNAADYA2shA2pTA2kdA2hZAACMA2jpAABiAADUA2mXAAAmA2opAABiAADUA2rZAACMAAF6AADCA3DTA24hA2xpAABiA2zNAADYA23lA22dAACIAAAOAABkA3ApA2_lA28jAABUA2-nAAEsAAE8AADIA3CNAADYAABgA3JhA3IZA3HdAAC8AABsAABuA3NdA3MZAAC8AABuAABsA4AjA3hhA3STAAAqA3aJA3XPA3WNAAEYAAAKA3ZNAAEYAAAKA3gZA3ddAAC8A3flAAEqAAFaAAF6A39JA32dA3pPA3mTAAAaA3oNAAAMAAAKA3rZAAC8A31NA3uTAAAsA30nA3xXAABGA3zlAAEsAAFQAAHKAAAKA34pAABUA38TA37NAAAsAAAKAAEWA3_pAABUAAD0A4shA4PTA4MdA4JPA4GJAAAaA4IlAACIAAD-A4LlAACIAAA6A4OpAABiAADUA4fPA4WJA4VNA4UpAABgAADUAAAKA4elA4dNA4adAAAMA4cpAABkAADUAAAKAAD-A4nJA4mpA4llA4knAAEsAAEuAAA6AADUA4rlA4qZAAEqAABuAAA6A5MJA4_PA40TA4xdAAAaA4zNAAAsAAAKA44dA43NAAAMAAAKA4-lA49pA48ZAAEqAAGeAADUAAD-A5HTA5GpA5FlA5EnAAEsAAEuAAA6AADUA5LZA5KdAAC8AADgAADiAABAA75LA6sJA6LPA5oTA5ZhA5UdAAAaA5WjAABAA5YpAABiAACcA5bdAAAaA5hjA5eNAAAsA5gXAAAcAAHgA5jXAAAcA5nlA5mNAAAsAAHgAAA2A54hA5vNA5spAABgA5ujAABAAADUA5xlAADIA5zjAABAA53XA52ZAAA-AAFqAAA2A6EdA6DjA58NAAAMA6CXA5_ZAAA-A6BnAABGAAHKAAHgAAAqA6KlA6JpA6IjAAA6AAAqAACcAAHQA6lNA6ejA6PhAABAA6RTAAAsA6bdA6UZAAC8A6anA6XXAABGA6ZlAAEsAAFQAAHKA6dpAAB8AACcA6gTAAAsA6khA6jpAABgAADUAAAqA6rdA6qXA6pZAAA-AADOAAA0AADMA7MhA6_TA68dA6xlAACIA65jA60PAADgA62NAAC6A64pAABiAABkA67pAABiAADUA6-pAABiAACcA7DdA7CZAAC8AAF6A7LPA7KXA7JlA7IZAAA-AAF6AAFaAAFeAABsA7qjA7RPA7QlAAA6AAD8A7lTA7eNA7dlA7WpAAB8A7cdA7ZZAAC8A7brAAB-AACkAACcAADIA7kpA7jXA7iZAAA-AADOAAA0AABgA7pdA7oZAAC8AABuAABsA74TA7zPA7ypA7xlA7wNAABkAADCAAD8AADUA73XA72ZAAA-AACYAAAoAAAqA8nPA8MJA8BdA7-TAAAaA8ANAAAMAAAKA8LlA8KNA8FhAADIA8HTAAAsA8JpAABkAACcAAAKAAFWA8YhA8XTA8UdA8RlAACIA8TNAAAMAAAKA8WpAABiAACcAAAUA8mTA8ljA8edA8dNAAAMAAAKA8klA8jpA8iNAABkAAAKAACcAAD8AABAAAAUA8vJA8uNA8tZA8sXAAA-AAAmAACMAAAKA85hA84TA81dA80ZAAC8AACMA83pAABiAAAQAAAUA9DjA9CTA9BpA9AXA8_ZAAA-AACMAAAmAAD0AAAUAABAA_2NA-ZLA9uTA9tVA9WhA9RPA9MJAAAUA9OjAAAqA9QpAAEOAADUA9TjAAAqA9VpAAEOAADUA9YJAAAUA9iPA9dpA9clAABkAAD8A9hlA9gjAAA6AADUAAD8A9slA9npA9mnAAEsAAE8A9rdA9qnAAEsAAE8AAC4AADIAADWA-AJA97hA9yjAABAA96VA93PA92pAABgAADUA95pAABgAADUAADWA9_jA9-pAAB8AABiAACKA-MhA-HPA-GVA-FXAAAmAAFeAADWA-LdA-KfAABIAABMAAAaA-SPA-RpA-QlAABkAAD8AABiA-YdA-XjA-WfAABIAABMAACKAAAaA_ZJA-2PA-rdA-khA-fpAAAOA-jVA-ijAABoAADUAADWA-mTAABsA-qjA-ppAAAOAABiAACKA-1lA-uhAADIA-yTA-xXAAAcAADSA-0pAABkAABiAADmA_IjA_HVA_GXA-7lAAA2A_FdA_CTA-_hAAAqA_BfAABIAAE4A_EfAABIAAE4AADmAAE2AADWA_YVA_XlA_QhA_PXA_OnAABGAAEuAAE2A_WTA_VXA_UnAABGAAEuAAE2AACKAAA6AADWA_1TA_mhA_lVA_ilA_fXAAFQA_hdAAHQAADSA_kjAAAqAAD-AADWA_0VA_tPA_slA_rpAABkAAD0AAD8A_zlA_yjA_xXAAA2AAE2AABAAADIAADWAADqBBGLBAhJBAQPBABhBAAVA_9jAABAA__XAAAmAACoAADWBAFTBAEXAAAcAACoBAPXBAOjBAJlAAA6BANdBAMVAAAmAADWAACIAACKAACoBAgVBAfdBAYhBAVlAAHOBAXfAABIAABcBAaTAAAUBAeXBAdfAABIAABcAACoAAAMAADWBBFTBAyhBAxXBAqPBAnjAADeBApVAAAmAADWBAwdBAtlAAFQBAvpAAEWAABkAAAMAACoBA6PBA5jBA4XBA3lAAA6AAD8AACoAADCBBEVBBDpBBClBBBXBBAnAABGAAE8AACoAADIAABgAADWAAAsAAAKBT5BBH8PBBLLAAASBEVVBCkjBBzhBBQJAAB6BBSTAAAqBBsRBBfbBBcNBBXdAAAMBBZfAABcBBbpAABUAACsBBeZAAB0AAEiBBhZAAB0BBrNBBopBBldAAAOBBnXAAAyAACABBqXAAAyAACQAAAsBByNBBvdAABmBBxlAAF2AAFaAAEEBCZTBB2JAAAWBCONBCDpBB6dAAAOBB8lAABkBB-bAABUBCAXAAAyBCCZAAB0AACABCFlAAF2BCNRBCKbBCJfAABcAACsBCMfAAB4AACsAAD8BCYpBCRbAABUBCXRBCUZAAB0BCWXAAAyAACQAAEEAABgBCfbBCcpAABUBCedAABmAAEWBChlAAF2BCjdAABmAACIBDsNBDHJBCoTAAAWBC8hBCrpAABgBC1bBCwRBCvfAABcAACsBCydAAAMBC0lAADIAAD-BC7fBC4lAADIBC6RAAB4AAD-AACsBDCpBC_dAAAOBDBlAABkAAHQBDGbBDFdAAAMAAEWAABiBDhRBDYbBDLdAAAMBDNfAABcBDXpBDWhBDRTAABiBDTXAAAyBDVlAABkAAFSAABAAACsBDcpBDbfAAB4AAEoBDgTBDffAAB4AACsAAA4BDnTBDmhBDllAAHEAAD-AABABDrhBDqXAAAyAAFeAABABECJBDvTAAAWBD9hBD8RBD7pBD0dAABmBD2fAAB4BD4lAADIBD6nAAE8AAGYAAB8AAEEBEBbBEAZAAB0AAGSAAC6BEUhBEPTBEIbBEHpAABiAAB8BEORBELXAAAyBENZAAB0AACQAAEEBETRBESfAAB4AAGcAAEEAABABGvNBFWJBEvhBEgTBEbbAAAsBEdpAABgBEfjAAB6AABUBEipAABgBEkjAAB6BEubBErRBEolAADIBEqfAABcAACsBEtlAADIAAD-AABUBFFTBFARBEzbAAAsBE7pBE2dAAAOBE4XAAAcBE6ZAABuAACABE9XAAAcBE_ZAABuAACQBFCdAABsBFEXAAAcAABYBFLpBFIlAABkBFKdAAAOAAHQBFVbBFQRBFPdAAAMAAEWBFUjBFTdAAAMAAEWAAAqAABiBGSRBFrbBFadAAAMBFihBFhTBFepAABiBFgfAABcAACsAAAUBFqlBFlpAABkBFpTBFofAABcAACsAAAUAAHOBGHpBF6jBFvdAAAOBFxlAABkBF5hBF4TBF1XAABOBF3ZAAD6AACAAAAUAAHOBGGhBF9lAABkBGFXBGETBGBdAAAOBGDfAAEGAAEoAAAUAAA2AABABGRhBGQjBGPTBGMXAABOBGOZAAD6AACQAAAUAABUAAD2BGuTBGlhBGajBGXdAAD4BGZXAABOAABYBGklBGdpAABkBGjbBGgdAAAMBGiXAAFQAABYAABUAAD-BGtjBGqpBGplAABkAAD8BGslAAF2AAD8AABAAAAUBHXjBHCJBGzhAAB6BG5TBG4RBG3fAAHUAAGuAAEEBHBpBHAbBG9lAAF2BG_dAAHIAAHQAADYAAEOBHWTBHLhBHGdAAD4BHKbBHJpAABiAABWAADYBHVRBHUpBHTbBHQlAAF2BHSdAAHIAAHOAADYAABgAAEEAAAUBHzJBHmTBHlRBHkbBHhhBHedAAAaBHgfAABMAAGuBHjfAABMAAGuAADYAAEEBHyhBHxRBHwpBHrlAADIBHvbBHunAAE8AAGYAADYAAB8AAEEAAAqBH7hBH6TBH5bBH4pAABiAAB8AADYAAAUAABABPgNBLnLBJiJBIlbBICTAAAsBIWhBIFVAADYBIRRBIIlAAD8BIKXAAA8BIMpAABgBIOrAACUBIQjAABAAAA2BITpAABgBIVrAACUAACiBIYVAADYBIkjBIbpAAB8BIhRBIeXAAA8BIglAAD-AAFQBIjrAAB-AACiAAAqBJRRBI6TBIpVAAAUBI1jBIshAABABIuXAAA8BIwpAAB8BIylAAD-BI0fAAHUAACsBI3XAAA8BI5lAAFgAAA2BJKhBI9jAABABJHVBJAlAAD8BJCpAABgBJEXAAAyBJGZAAHGAACQBJJpAABgAABUBJQpBJNdAABQBJPlAAFgAACIAABiBJVpBJUdAABQAAEwBJZhBJYrAAG6AACiBJhTBJcVAAAUBJgrBJfjAAESAABUAACiAABiBKuRBJzbBJmXAAA8BJwhBJvTBJqjAAC6BJslAAC2BJuVAADYAAA2AAAcBJylAAFgAADIBKDVBJ2XAAAyBKCTBJ_hBJ6pAAEOBJ8lAAFgBJ-ZAAHGAACQBKBlAAFgAADIAAAcBKZjBKGpAAB8BKSTBKPhBKKlAAD-BKMXAAA8BKOZAAGeAACQBKRlAAD-AADIBKYhBKVlAAD-BKXXAAA8AAAcAABiBKnhBKmpBKddAABQBKlTBKgXAAA8BKkZBKjfAAEGAAEoAACAAAAaAABUBKtTBKspBKrXAAA8AAAoAABUAAAqBLaTBLJhBK8bBKzjAAC6BK1VAADYBK3pAABiBK5lAAC2BK7XAACmAAA2BLApBK_dAABQAAEwBLEVBLDrAAHCAACiBLIjBLHrAAESAACiAABUBLZpBLMjAAB8BLSVBLPdAABQBLRbAADYAAEwBLWbBLVXAACmAAAoBLYdAABQAABoAABSBLmbBLfhBLedAABCAABsBLlpBLijAAB8BLkVAADYAAAqAABSAABEBNpVBMwjBL_TBLshAAAqBL8JBL1RBLwbAAAsBLyXAAAgBL0ZAAF6AACQBL3bAAAsBL5pAAEkBL7rAAESAACiBL-lAAF2AADIBMfJBMShBMLRBMEXAAAyBMGbAAEYBMIpAABgBMKZAAF8AACQBMNbAAEYBMPpAABgBMRrAAESAACiBMabBMVlAAF2BMXpAABUBMZXAAAyAAFQBMcdAABmBMelAAF2AACIBMrbBMkRBMjXAAAyAAAcBMmpAABUBMqhBMpXAAAyAAAcAABSBMvRBMudAABmAAAaAABEBNETBM1hBM0lAAHEAAA6BNDJBM-RBM5XAAAgBM7fAAHUBM9lAAF4AAA6BNAbAAAsBNCdAABmAAEwAABABNkhBNbJBNQRBNJpAABgBNNbBNMlAAD8AAA6BNPlAAD8AAA6BNSpAABgBNalBNZrBNWbAACUBNYdAABmAAEwAACiAAA6BNfRBNeXAAAyAAAcBNjbBNiXAAAyAAAcAABEBNoJBNndAABmAADgAABABOljBOQJBN_RBNwTBNvXAAFeAAAmBN2hBNzpAABgBN1XAAFcAAAmBN6bBN5XAACoAAAmBN-pBN9rAAESAACCAABiBOPbBOMpBODhAABgBOLXBOKZBOHdAAHIBOJlAAF2AAFWAACMAAAmBOOrAAESAACiAAE0BOkTBOVhBOUXAABOAAAmBOfRBOabBOZlAAF2AADIBOepBOdlAAF2AADIAAD2BOjpBOilAAF2AADIAABSAAAUBPThBO-RBOzbBOuTBOrJAAAsBOtXAACoAAAmBOyJBOxlAAD8AAA6AAAUBO3JBO2pAABgAABUBO9TBO8XBO7nAAFmAAEuAAAmAAAUBPSbBPHTBPGlBPDpAABiBPFXAAFQAAAmAAA6BPRJBPQlBPLpAABgBPPXBPOrAACUAACiAAAmAAA6AAAUAAE0BPfJBPeTBPbRBPYbAAAsBPaXAAFeAAAmBPdbAAAsAAE0AAAqAABABT4RBRzJBQQLBP3TBPmXAAA8BPolAAFgBP2pBPvhBPsVAAAUBPujAABAAAA2BPxdAAGgBP1bBP0fAADwAAFoAAAMAABkBQJhBP6lAAD8BQIpBQDVBP-XAAAyBQAbAAD2BQCZAAHGAACQBQFjAABABQHXAAA8AAA2AABkBQLlAAFgBQPdBQOXAAA8AAFQAAHQBRGVBQ1jBQgTBQVhAAAqBQXlAAF2BQfpBQaXAAAgBQcbAABUBQedAABmAAAMAABkBQshBQppBQkXAAAyBQmfAADsBQodAABmAAFoBQrlAAD8AABkBQypBQvdAABmBQxbAABUAAAMBQ0dAABmAAAOBQ5TBQ4lAAF4AAA6BRDhBRCpBRBnBQ-dAABmBRAfAADsAAFoAACyAAB8BRFdAABmAADgBRijBRRTBROdBRLhAAD4BRNfAAHUAAGuBRQfAAHUAAFoBRbhBRWpBRVfAADsAAGuBRafBRZlAAD8AABkAACsBRhpBRgnBRfrAAESAAFOAACyAAEOBRqTBRppBRobBRnfAADwAAGuAADYAAB8BRyhBRxpBRwbBRvlAAD8AAA6AADYAAB8AAAqBTJhBSuTBSNVBR4jAAAqBSELBR7lAAFgBSDpBR-XAAAyBSAdAABmBSCbAABiAAAMAABkBSMpBSLnBSIdAABmBSKbAABiAAAMAACyAAB8BShLBSYjBSRlAAD-BSXpBSUdAAD4BSWbAABiAAAMAABkBSepBSbbAABiBSddAAEWAAAMBSglAAFgAABkBSpjBSkdAAD4BSopBSnbAABiAAAMAAAOBStpBSsbAABiAADYAAB8BS-LBS9dBSyVAABmBS4jBS1pAAHIBS3lAAD-AABkBS8pBS7XAAA8AAAcAAEkAABsBTIVBTDjBTCdAABmAABsBTHpBTGdAABmAABsAAB8AAAUBTjLBTaTBTZpBTQVBTPlAAFgAADIBTUjBTTlAAD-AADIBTYbBTXlAAFgAADIAAEYAABgBTidBTdVAABmBThjBTgpAAHIAABgAAAqAABsBTvVBTujBTtpBTqTBTprAAESAAE6BTsbAABUAAAsAABgAABABT3jBT2TBT1pBT0rAAESAAE6AABgAAAUAABAAABaBbnNBXubBVdpBUWhBT_JAABgBUBTAABiBURRBUKLBUFjAAB8BUHVAADYBUJfAACSAADEBUOPBUNfAABcAAGKBUQfAACSAAGKBUVVBUULAADYAABqAAFYBUwjBUZVAABUBUbLAAB8BUvRBUmJBUfTAAAsBUjPBUifAABcAADEBUlXAACoAAAmBUqPBUpfAABcAADEBUuTBUtfAACSAADEAAAUAABqBVMTBUzJAAAsBVDPBU8RBU7LBU4VAADYBU6fAABcAADEAABABVCLBU_VAADYBVBlAABkAAD8AABABVLLBVGVAADYBVKRBVJfAACSAADEAADGAABABVcVBVPLAADYBVVPBVURBVTfAABcAAGGAABqBVbJBVaRBVZfAACSAAGGAABqAABAAAAqBW9RBW8jBV9VBViLAADYBVwJBVlhAAEYBVnTAAAsBVvdBVqXAAByBVsPAAAMBVulAADaAAFQAAEWBV8hBVzTAAAqBV3PBV2fAABcAACsBV7dBV6XAAByAAAcAAAQAAD0BWVTBWAJAAAsBWMLBWDhAAC6BWHPBWGfAABcAACsBWLdBWKfAACSAACsAACcBWUhBWTdBWQPAAAMBWSXAAByAAAmAACcAAD0BWtLBWePBWbhBWafAABcAACsBWddAAAMAACcBWmhBWhJAABABWldBWkXAAByAAAcAABsBWsdBWpXAAByBWrlAADaAAFQAACcBW1PBWyhBWxfAABcAACsBW0dAAAMAACcBW7JBW6dBW5XAAByAAAmAAAQAAAUAADUBXTJBXEVBXDjBXCLAADYAABqAADUBXSLBXRjBXITAAAsBXKhAABABXQdBXNPAAAMBXPrAAB-AACiAACcAADUAABqBXfhBXaTBXZjBXYLAAC6AABqAADUBXeVBXdLAADYAABqAAFYBXtLBXsPBXjVAADYBXrjBXqTBXpfBXodAAAMAACcAACsAAFYAADUAABSAABqBbmVBZpLBY8jBYbPBYIhBX1JAABABX3TAAAqBYBRBX6pAAB8BX8lAAA6BX-XAAAmBYAZAACMAACQBYDpAAB8BYHfBYGXAAAmAAFeAACsBYKpAAB8BYaTBYNJAAAUBYVRBYQlAAA6BYSXAAAmBYUZAACMAACQBYZfBYYlAAA6AAD8AACsAABiBYjJBYehAABABYgTAAAUBYipAAB8AABiBYvTBYmhAAAqBYsRBYppAAB8BYrlAAD-AADIBYupAAB8AABSBY7RBY6dBYzpAABWBY1lAAD-BY5hBY4XAABYAAAcAABiAAAaAABEBZopBZVTBZIPBZBJAAAUBZDdAAAOBZFXAAAmBZHZAACMAACABZKhAAEOBZSRBZNJAAAUBZRrBZQfAAEGAAEoAADkBZUJAAAUAADGBZnhBZYJAABgBZiPBZfRBZcXAAAmBZeZAACMAACQBZhXAAAmAAFeBZmRBZldAABWAAAaAABEAACKAADUBazjBaeJBaJPBZ4hBZvpAABgBZ3RBZyTAAAqBZ0XAAAoBZ2ZAACYAACQAABqBaCTBZ7pAAEkBaBRBZ-XAAAcBaAZAABuAACQAABqBaIpBaFlAABkBaHdAAAOAACIAABiBadRBaQhBaNpAABgBaPXAAGAAAE2BaWTBaTpAAEkBaVfAAHUAACsBacpBabXBaafAAEGAAEoAAE2AABiAABqBayTBahhAAAqBarPBaqpBallAABkBapRBaofAAEGAAEoAABqAAD0BaxpBawRBavfAAEGAAEoAABqAAD0AADqBbNPBbAJBa_pBa4hAABgBa-TBa9RBa8fAAEGAAEoAABqAACKAADUBbMTBbLpBbKhBbFdAAAOBbJRBbIrAACwAADkAABqAABAAADUAADqBbdTBbcRBbbpBbUJBbTfAAEGAAEoBbahBbZXBbYnAAFmAAEuAAE2AABAAADUAABqBblJBbkhBbjRBbipAABgAADUAABqAACKAADqAADWBgRLBeCPBc1VBcQjBb3JBbuhAABABbwTAAAUBb2RBbzlAAA6Bb1XAAAmAAFQAAEEBcPRBb-hBb7TAAAqBb9ZAACMAAEiBcAlAAA6BcKTBcJpBcEbAABUBcGXAAAmBcIZAACMAACQAABgBcObBcNXAAAmAAFQAAAsAAEEBckJBcTTAAAUBcfhBceRBcdpBcYXAAAmBcaZAACMBccbAAD2AACQAADUAAEEBcjbBciZAACMAAGEAACKBc0hBcvTBcqbBcppAABiAADUBcsXAAAmBcuZAACMAACQBczRBcyZAACMAAEiAAEEAADCBddjBdKJBdJRBdATBc7hAABABc_bBc-fAABMAADEAADWBdChAABABdElAAA6BdIbBdHnAAEuAAHAAADWAAEEBdcTBdRhBdQRBdPZAADiAAF0AAEEBdbRBdapBdZbBdWlAAA6BdYnAAEuAAGyAADWAABgAAEEAAC0Bd5JBdsTBdrbBdqRBdnhBdkdAAAaBdmfAABMAADEBdpfAABMAADEAAEEAADWBd4hBd3bBd2pBd1RBdylAADIBd0fAADsAADEAAEEAADUAADWAAAqBeBTBeAhBd_bBd-pAABiAADUAADWAADCAAC0BgQRBfDVBemJBeXjBeIhAABABeKTAAAUBeUpBeNbAABUBeTdBeQXAABYBeSlAAD-AAFQAAAMBeWlAAD-AABkBeZTAAAUBehhBegpBedbAAD2BeffAADsAAEoAADUBelpBekZAAHGAAFkAADUBe0hBexTBeqjAAAqBewpBetbAABiBevdAAEWAAAMAADUBezZAAHGAABuBe8TBe7pBe6jBe5lAAD-AADIAADCAABgBfCjBfBpBfAbAABUAAAsAABgAADCBfxJBfkjBfRpBfKTBfJbAAA4AADWBfMhAABABfQdBfPXAADQAAA0AADMBfjdBfWTBfVlAAD-AABkBfYhAABABfinBfhbBfgZBfffBfelAAD-AABkAACsAADOAABiAACyAAAOBfwpBfrTBfqbBfpfAADwAADEAADWBfvhBfufAADsAADEAAAqAADUBf_hBf-TBf3pBf2bAABiAADWBf9dBf8jBf7ZAAGeAADOAADUAAAOAAC0BgPjBgOTBgNpBgMnBgLbBgKZBgJdBgIXAADQAAA0AADMAADOAADWAACyAABgAAC0AADCAABaAAAKCZGDB_fHBsuBBlBNBgYLAAAKBioPBgbRAABaBhpVBg8JBgvhBggjAADCBgiTAAC0BgkpAABgBgmnAACyBgobAADWBgqZAADOBgsdAADMBguXAAA0AADQBgxTAAC0Bg5pBg0dAAAOBg2jAADUBg4ZAADOAAGeBg7bAADWAABiBhKjBg_pAADUBhFTBhChAAAqBhEfAADEAADsBhHbAADWBhJfAADEAADwBhepBhNdAAAOBhbTBhahBhRnAACyBhTbAABiBhVZAADOBhXfAACsBhZlAABkAAD-AABABhdlAABkAAD-BhmTBhlhBhidAADMBhkXAAA0AADQAABABhobAADWAAA4BiHJBh6hBhzTBhujAADCBhwpAABgBhybAAAsAABUBh1pAABgBh3jAADCBh5lAADIAAD-Bh-TBh9ZAABuAAHGBiGjBiBpAADUBiFbBiEdAAAMAAEWAABiAAAqBiXjBiWTBiPhBiMpAADUBiOZAAFkAAHGBiRpAADUBiVbBiUfAAEoAADsAAD2AAAUBinhBimTBidpBiclAABkAAD-BilbBigdAAAMBikXBijlAAFQAAD-AABYAABUAAAUAABABj2VBjPjBi0JBitTAAC0BivhAADCBixbAADWBizpAADUAABiBjCTBi3hAAAqBi5bAADWBi7pAADUBi9RAAEEBjBlBjAfAADEAADsAADIBjEbAADWBjGRAAEEBjKhBjJfAADEAABMBjOdBjNfAADEAABMAAAaBjjJBjSTAAC0BjehBjVRAAEEBjXpAABgBjZbAADWBjdlBjcnAAGyAAEuAAA6BjgRAAEEBjiZAAF0AADiBjlRAAEEBjvTBjuhBjtlBjqbAADWBjsnAAHAAAEuAAA6AABABj1hBjybAADWBj0fAADEAABMAABABkcjBkJJBj6hAADCBkATBj9RAAEEBj_ZAAEiAACMBkGbBkFXBkEZAACQAACMAAAmBkIpAADUAABiBkbTBkQhBkNbAACKBkPZAAGEAACMBkSRAAEEBkUpAADUBkaXBkZZBkYbAACQAAD2AACMAAAmAAAUBk2JBkfRAAEEBkxhBkwlBknTBkkbAAAsBkmXAAFQAAAmBkppAABgBkvbBkuXBktZAACQAACMAAAmAABUAAA6Bk1TBk0ZAAEiAACMAAAqBlAhBk_TBk6RAAEEBk-lBk9XAAFQAAAmAAA6AAAUAABABo7bBlEVAADWBnCLBl5jBlgPBlRTBlKJAADqBlMhAACKBlORAABqBlQpAADUAABgBlTRAABqBlVpAADUBldJBlYhAABABlaXAAE2BlcnAAEuAAFmBlffAAEoAAEGBluJBljTAADqBllpAADUBlnhAABABltdBlqRAABqBlsrAADkAACwAAAOBlwpAADUBl4hBlzTAACKBl1RAABqBl3fAAEoAAEGAABgBmPJBl8TAADqBmOhBmFPBmApAAD0BmCRAABqBmEfAAEoAAEGBmHpAAD0BmNlBmKRAABqBmMfAAEoAAEGAABkAAAqBmlPBmSRAABqBmghBmbTBmWpAABiBmYXAAE2BmafAAEoAAEGBmfpBmefAACsAAHUAAEkBmkpBmjXAAE2AAGAAABgBm3hBmuTBmppAABiBmtlBmsdAACIAAAOAABkBm2pBmxRAABqBm1XBm0ZAACQAABuAAAcAAEkBnBpBm6RAABqBnATBm_XBm-ZAACQAACYAAAoAAAqAABgBnwjBnFpAADUBnZTBnIhAACKBnYJBnPPBnMRAABEBnOdAAAaAABWBnTRBnSXAAFeAAAmBnXXBnWZAACQAACMAAAmAABgBnnPBnmhBnfRBneJAADGAAAUBnlJBnirAADkBnkfAAEoAAEGAAAUAAEOBnvJBnudBntXBnsZAACAAACMAAAmAAAOAAAUBoSPBoLJBoATBn1RAABEBn3dAAAaBn_pBn-lBn7hAABiBn9XAAAcAABYAAD-AABWBoKhBoFRBoEpAABSAAB8BoJpBoIlAADIAAD-AAB8AAAqBoRhBoQTBoPpAABiAAB8AAAUAABABomhBolpBoWTAABiBokJBodRBoafAACsBoclAAD8AAA6BojlBoiXBohZAACQAACMAAAmAAA6AAAUAAB8Bo6JBo5TBowRBovpBosfAACsBouXAAFeAAAmAAB8Bo4pBo3lBo2XBo1ZAACQAACMAAAmAAA6AAB8AAAqAABABrNpBpuRBpZJBpOhBpBLAABqBpDPAABSBpNVBpGjAADUBpITAAFYBpKfAACsBpMdAACcAAAMAADYBpUTBpRVAAFYBpTLAABqAADYBpWjAADUBpYLAABqAAC6BppVBpcLAABqBpejAADUBpoTBpnhBpidAACcBpmPBplrAACiAAB-AAAMAABAAAAsBprjAADUBptLAABqAADYBpwjAADUBqwVBqZTBqCLBp7PBp2JAAAUBp4dAAAQBp6XAAAmAAByBp_hBp-dAACcAAAMBqBfAACsAABcBqSPBqLhBqGdAACcBqKXBqJlAAFQAADaAAByBqRJBqOdAABsBqQXAAAcAAByAABABqWhBqVdAACcAAAMBqYfAACsAABcBqvJBqkLBqdhAAD0BqfdAACcBqjPBqiXAAAmAAByAAAMBquhBqrPBqodAACcBqqfAACsAACSBqtfAACsAABcAAC6AAAsBrMLBq_JBq0hAAD0Bq-TBq7PBq4dAAAQBq6XAAAcAAByBq9fAACsAABcAAAqBrLhBrKTBrDdAAEWBrJXBrIPBrHlAAFQAADaAAAMAAByAAAsAAEYAADYBsVhBr8jBrhTBrSVAAAqBrgLBrbPBrWJAABABrYRAABqBrafAAGGAACSBrdRAABqBrffAAGGAABcAADYBr7JBrsPBrlLAABABrrVBroRAADGBrqfAADEAACSAADYBr0RBrvLAABABrzVBrylAAD8AABkAADYBr2LAABABr6VBr5fAADEAABcAADYAAAsBsUVBsTLBsARAABqBsKJBsHPBsETAAAUBsGfAADEAACSBsJfAADEAABcBsSTBsPPBsOXAAAmAACoBsRfAADEAABcAAAsAAB8AABUBstJBssTBsdRBsaVAAFYBscLAABqAADYBslLBsiPBshfAAGKAACSBskfAAGKAABcBsrjBsqVBspfAADEAACSAADYAAB8AABiAABgB4sPBxJNBsyRAABaBu4JBtjhBtKLBs_VBs4jAABABs6TAAAUBs8pAABgBs-rAAE6AAESBtBjAABABtDpAABgBtHTBtGbAAAsAABUBtJrAAE6AAESBtUTBtNdAABsBtTVBtQjAAAqBtSpAABgAAHIAABmBtWpAABgBtgVBtdjBtabAAEYBtclAADIAAFgBtflAADIAAD-BtilAADIAAFgBt_TBtwLBtnVAAAUBttjBtqpAAB8BtsdAABsAABmBtvdAABsAABmBtydAABsBt-VBt5jBt2pAAEkBt4XAAAcAAA8Bt9pBt8lAABkAAD-AAHIAABmBuhVBuOLBuHjBuEpAAB8BuGbAADYAABiBuNdBuKpAAAOBuMbAAAMAABiAAD4BuYjBuTpBuSlAABkAAFgBuXbBuWdAAAMAAEWAABiBuglBubpAABkBufdBuebAAAMAABiAAD4AAD-Bu3jBusLBulpAAB8BunnAACyBurdBuqbAAAMAABiAABmBu2lBuvpAABkBu1XBu0dBuzbAAAMAABiAABmAAAyAAFgAAAqBwcLBvnVBvMjBvFTBu-hAAAqBvApAAB8BvCbAADYBvElAAA6AAD8BvHpAAB8BvJbAADYBvLfAAGuAADwBveTBvVhBvQpAAEOBvSnAACyBvUrAAFOAAESBvbpBvYfAACsBvalAABkAAD8BvdfAAGuAADsBvidBvhfAAFoAAHUBvmhBvlfAAGuAAHUAAD4Bv5jBv2TBvthBvsdAADgAABmBvvpAAB8BvxnAACyBv1dBv0fAAFoAADsAABmBv4lAAA6AAF4BwPTBwEhBv_pBv-dAAAOAABmBwDdBwCbAAAMAABUAABmBwIpBwHlAABkAAD8BwOXBwNfBwMdAAFoAABmAADsAAAyBwbhBwalBwTpAABkBwZXBwYbBwXdAAAMAABmAABUAAAgAAF2AAAqBw2TBwlhBwklBwhdAAHQBwjXAAFQAAA8AAFgBw1lBwopAABkBwuVBwtjBwsXAAA2AAA8AABABw0XBwzbBwyZAACQAAHGAAD2AAAyAAD8BxIXBxHlBw6pAABkBxChBxBdBw-bAAAMBxAfAAFoAADwAAGgBxGVBxFjAAA2AABAAAAUAAFgAAA8B1DLBzCVByHjBxahBxPJAABABxRTAAAqBxVRBxUbAAE0AAAsBxZbBxYXAAAmAAFeAAAsBxwRBxdbAAE0BxpTBxgJAAAUBxilAAA6BxopBxlXAAAmBxnrAACiAACUAABgBxrlAAA6BxvpBxuXAAAmAAFQAABiBx8bBx5JBx0TAAAUBx2XAAAmBx4nAAEuAAFmBx7pAABUAABgByCTBx_JAAAUByBlAAA6AAD8ByGJByFXAAAmAACoAAAsBydJByKTAAAUByahByRRByOpAABSByQlAADIAAF2ByXbByUpAAD2ByWlAADIAAF2ByZlAADIAAF2BycXAAAmAABOByvRBygbAAE0BykpByjrAACiAAESByuhBynXAAAmBypZAACMBytdByslAAFWAAF2AAHIAABgBy_TBy6hBy3bBy0pAABiBy2rAACCAAESBy5XAAAmAACoBy-pBy9XAAAmAAFcAABgBzBXAAAmAAFeBz8jBzpTBzKhBzHJAABABzJdAADgAABmBzUJBzRRBzObAABEBzQXAAAcAAAyBzTXAAAcAAAyBzgRBzfpBzYlAAA6BzarAACiBzebBzddAAEwAABmAACUAABgBzopBzlbBzklAAA6AAD8BznlAAA6AAD8AABgBz5hBzsJAABABzyRBzxbBzwdAAEwAABmAAAsBz4XBz3fBz2lAAA6AAF4AAHUAAAgBz7lAAA6AAHEB0uTB0PJB0EbB0BRAABEB0DdAAAaAABmB0MRB0LpB0IhAABSB0KXAAAcAAAyAABUB0OXAAAcAAAyB0dhB0WbB0VdB0UlAACIAAF2AABmB0clB0bpB0aXAAFQAAAyAABUAAF2B0lRB0kbB0jpB0irAACiAAESAABgAAEYB0tXB0sbB0rpB0qZAACQAAF8AABgAAEYAAAyB1ChB0zJB0ylAADIAAF2B07RB06bB05pB04rAACiAAESAAEkAAAsB1BbB1AXB0_ZAACQAAF6AAAgAAAsAAAqB3JJB1-RB1TTB1IbAABEB1QhB1LpAABSB1PjB1OVAAAqAADYAAB8B1SdAABsAABCB1lhB1WpAABSB1kjB1fVB1cbB1bdAABoAABQB1eXAAAoAACmB1jdB1ibAAEwAADYAABQAAB8B1zbB1wpB1tVB1qjAABUB1srAACiAAESB1vrAACiAAHCB1ydAAEwAABQB19jB18VB17pB16lB15XAAA2AACmAAC2AABiAADYAAC6B26bB2rVB2WjB2JhB2ETAAAqB2GpAABUB2IXAAAoAAA8B2LpAABUB2VdB2OTAAAaB2UXB2RZAACAB2TfAAEoAAEGAAA8AABQB2qpB2fTB2ahAABiB2elB2dXAAAcAAA8AAD-B2jhB2ilAADIAAD-B2plB2oXB2nZAACQAAGeAAA8AAD-AAB8B25XB2uTAAAcB2yhB2xlAADIAAFgB24pB23lB22ZAACQAAHGAAFgAAEOAAAyB3IXB2_hB2-lAADIAAFgB3BTAAAcB3HjB3GlB3FVAAA2AADYAAC2AAC6AAA8B4HbB3cRB3ZpB3WhB3PTAABiB3VVB3SrAACiB3UjAABUAAESAAAUB3YrAACiAAG6B3bdAAEwAABQB30TB3lhB3gpAABiB3kdB3jlAACIAAFgAABQB3zjB3qVB3ppAABUAABgB3ylB3xpB3wXB3vZAACQAAHGAAAyAABgAAD8AABAB4GVB37jB36XB35lAAA2AAFgAAA8B4FhB4EXB4DpB4ClB4BfAACsAAHUAAD-AAB8AAA8AABAAAAUB4rTB4YhB4XVB4MjAAAqB4WpB4RRB4QrAACiAAB-B4VXB4UlAAFQAAD-AAA8AAB8AADYB4qVB4fRB4epB4drAACiAACUAABgB4plB4oXB4npB4mrB4ljAAA2AABAAACUAABgAAA8AAD8AADYAAAsB_eLB8VVB58NB5VjB46JB4zhAABAB41TAAAUB43bAADYB45pAAB8AABiB5ITB49hAAAqB4_RAAEEB5BpAAB8B5HlB5EbAADYB5GnAAGYAAE8AADIB5KRAAEEB5MbAADYB5QhB5PfAAGuAABMB5UdB5TfAAGuAABMAAAaB5rJB5YTAAAUB5khB5bRAAEEB5dpAABgB5fbAADYB5jlB5idAAHOAAHIAAF2B5qdB5nbAADYB5ppAABWAABiAAD4B57hB52TB5vpAAEOB5xbAADYB51lB50dAAHQAAHIAAF2B54RAAEEB56fAAGuAAHUAAB6B7WJB6bRB6ATAAAUB6KhB6DjAABAB6HpB6GlAAD8AAF2B6JlAAD8AABkB6WjB6NlAAD-B6VpB6QbAABUB6UdB6TXAABYAAFQAAAMAABkB6adB6ZXAABYAABOAAD4B7DbB6opB6fhAAD2B6hjAABUB6jTAAAUB6nXB6mZAACQAAD6AABOB62jB6rhAABAB61lB6uXAAA2B6wTAAAUB60dB6zfAAEoAAEGAAAOAABkB7CdB7BlB66hAAHOB68TAAAUB7AXB6_ZAACAAAD6AABOAABkAAAOB7VdB7OhB7HlAAHOB7NpB7KTAAAUB7MfAACsAABcAABkB7QTAAAUB7UpB7TfAACsAABcAABiAAAMB7-hB7pTB7kpB7bbAABiB7hRB7ejAAAqB7gdAAEWAAAMB7jdAAEWAAAMB7olB7ndAAHQAAAOAABkB7vRB7udB7tXAABYAAAcAABsB79bB72pB71XB70ZAACQAABuAAAcB78dB77XB76ZAACAAABuAAAcAAAOAAAsB8OTB8NpB8MjB8DbAABUB8HRB8GlAAD-AADIB8LlB8KfAACsAABcAADIAAB6AABgB8UbB8TpB8SjAABUAAB6AABgAAAsB-HjB9ANB8rJB8ahAABAB8gTB8dRAAEEB8ffAAGcAAB4B8obB8jRAAEEB8nXB8mZAACQAAB0AAAyB8qpAAB8AABiB8_TB8yhB8vbAAC6B8xZAAGSAAB0B80RAAEEB82pAAB8B8-dB89fB88lB87nAAGYAAE8AADIAAB4AABmAAAWB9mJB9NRB9ITB9FhAABAB9HXAAFeAAAyB9KhAABAB9MlAAD-AAHEB9XbB9UpB9RTAAA4B9TfAACsAAB4B9WfAAEoAAB4B9ldB9kfB9bpAACsB9dhAABAB9jTB9iXB9hlAAFSAABkAAAyAABiAABcAAAMB-GTB9zhB9upB9rbAABiB9tdAAEWAAAMB9ydB9xlAAHQAABkAAAOB-FpB98bB93fAACsB97lB96RAAD-AAB4AADIB-CRB-BdB-AlAAD-AADIAAAMB-EfAACsAABcAABgAAAWB-5hB-UTB-PbB-OlB-NdAACIAABmAAF2B-TpB-SdAAEWAABmAABUB-4JB-hNB-YpAABgB-gbB-bRAAEEB-fZB-eXAACQAAAyAAB0AABUB-tpB-slB-lRAAD8B-pbB-ofAACsAAB4B-rfAACsAABcAAF2B-3dB-2lB-1bB-0XB-zZAACAAAB0AAAyAABUAABkAAAOAAAWB_dJB_cTB_DRB--NAAEEB_CdB_BlAAFaAAF2AABmB_RbB_QZB_HNAAAsB_LpB_KXAACQAAAyB_PdB_OXAACAAAAyAAAOAAB0B_VNB_UZAAEiAAB0B_bdB_afB_ZpAACsAABUAABcAAAMAAAqAAB6AAASCOPBCLqRCDlbCA0NB_lLAAAKCALJB_oTAAAsB_8hB_1PB_sVAADWB_upAABgB_wlAADIB_yXAACoB_0nAAE8AABGB_3jAADCB_5XAACoB_7lAAD8AAA6B_-XAACoCAGPCABdAAAMCAFlCAEpAABkAAEWAAFQCAKjCAJVAADWAAAmAADeCAdPCAOVAADWCAQdAAAMCAYhCAXTCAUXAACoCAWfAABcAABIAAAUCAclCAbfAABcAABIAAHOCAthCAqTCAhXAACoCAjjAACKCAplCAmdAACICAoVAADWAAAmAAA6CAsXAACoAAAcCAvVAADWCAzjCAyXAACoAAAmAABACCSLCBTJCA4TAADqCBIhCA7VAADWCBDPCA-lAADICBAjAABACBCXAAE2AAA2CBFlAAD8CBHpAAD0AABkCBKVAADWCBOlCBNjAAD-AAAqCBSXCBRdAADSAAHQAAFQCB3PCBmjCBXVAADWCBZlAAA6CBhhCBcTAACKCBeXAAE2CBgnAAEuAABGCBjXAAE2CBlnAAEuAABGCBoVAADWCBqXAAE2CB2lCBtdAADmCBxTCBwfAAE4AABICB1hCB0fAAE4AABIAAAqAAA2CCDdCB6lAADmCCChCB_TCB-pAABiAABkCCBXAADSAAAcAADICCLhCCKTCCHjAACKCCJpAABiAAAOAABsCCRpCCOVAADWCCQjAADUAABoAAAOCC-TCCtJCCihCCdPCCYdAAAaCCajAACKCCcfAABMAABICCfpAABiCChlAAD8AABkCCoPCCldAAAaCCnfAABMAABICCqVAADWCCsXAAFeAAAmCCzhCCwjAACKCCypAABiAAB8CC9jCC2VAADWCC6PCC5pAADUAABgCC8pAADUAABgAABACDAVAADWCDYhCDXJCDOPCDFlAADICDLpCDIdAAC4CDKnAAE8AAEsCDNnAAE8AAEsCDUpCDRlAAD8CDTjAADUAAA6CDWlAAD8AABkAAAUCDePCDdjCDcpAADUAAEOAAAqCDkJCDjjCDipAADUAAEOAAAqAAAUCHdVCEyLCEFPCD-JCD1hCDsjAABACDuTAAAUCDwpAAD0CDyXAAAmCD0ZAACMAAA-CD3TAAAUCD7dCD6pAAAQAABiCD9ZAACMAAC8CEANAAAKCECZAACMCEEXAAAmAAA-CEhJCEWhCEJTAAAUCELjAABACETdCEOlAAD8CEQpAACcCESNAAAKAABkCEVNAAAKAAAMCEYTAAAUCEcdCEbpAACcAABiCEglCEfNAAAKAAAMAACICEtdCEklAAFWCEmNAAAKCEshCErTCEqpAACcAABkAAAsAADICExTCEwNAAAKAAAMAAAaCGAJCFhhCFEjCE3TAAAqCE9PCE6XAAAoCE8ZAACYAAA-CE_pAADUCFBlAAD8CFDNAADCAABkCFePCFLTCFIdAABsCFKZAABuAAC8CFTNCFOpAABgCFQXAAA0CFSZAADOAAA-CFVlAADICFdpCFYdAACcCFcZCFbrAACkAAB-AAC8AAB8CFglAAD8AAA6CFvTCFsdCFlPAABsCFnXAAFeCFplAAFaCFrZAAF6AAA-CFuZAAF6AAC8CFzdCFypAACcAABiCF_lCF4jCF3pAADUAABiCF-PCF9NCF8pAABkAABiAAC6AADgAACICGiPCGJNCGEdAADMCGGXAAA0CGIZAADOAAA-CGRjCGQTCGNhAAAqCGPpAADUAABgAAAsCGhhCGgTCGXdCGWpAACcAAB8CGfZCGanAAHKCGeXCGdlAAFQAAEsAABGAAC8AAAsAABACHGTCG3hCGsdCGnlAAHQCGppAACcCGrjAAAqAAA6CGujAAAqCG2NCGxXAAHgCG1ZCG0nAAHKAABGAAA-AAAMCHBNCHAlCG_jCG8XAAA2CG-ZAAFqAAA-AABAAADICHFpCHEjAADUAABAAABgCHWhCHVdCHQjCHPXCHMlAAA2CHONAAHgAAAsAAAcCHUNCHTXAAHgAAAcAAAsAAAaCHcdCHbjCHapAACcAABiAABAAAAaCJdLCIsjCIBhCHiJAABACHwPCHpTCHmZAADiCHodAADgAAC8CHrpAADUCHtlAAA6CHvnAAEuAAEsCH8TCH5dCH0lAAD-CH2pAADUCH4ZAAGeAAEqCH7NAAAKAAAMCIAdCH_NAAAKAAAsAAAaCIfTCIQPCIJJCIGlAAA6CIIZAABuAAEqCILpAADUCINlAAA6CIPnAAEuAAEsCIaJCITlAAD-CIVNAAAKCIZdCIYpAADUAABkAAAMCIcNAAAKCIepAADUAABgCIjdCIipAADUAABiCInPCImlAAA6AACICIrJCIqlAAD-AACIAAAaCJMhCIxJCIwpAAD0AABUCI5dCI4pCI1TAAEWCI3NAAAKAAAsAABUCJHPCJGZCI9NAAAKCJFTCJAnAAHKCJEXCJDlAAFQAAEsAABGAAAsAAC8CJLTCJKNAAAKAAAMAAAaCJcTCJVJCJQZAAF6CJUdCJTlAAFaAAEqAAC8CJZPCJYNAAAKAAEYCJbNAAAKAAEYAAAqCKjJCKAPCJrTCJmhCJjdAABsCJlZAABuAAC8CJoZAABuCJqdAABsAAC8CJ3hCJwpCJvNAABgAADYCJylAADICJ2jCJ1nAAE8AAEsAABUCJ_pCJ-NCJ7lAABkCJ9dAAAOAACIAADYAABiCKUjCKTNCKEhAADCCKITCKHZAAF6AACMCKOdCKNXCKMpAADUAABiAAAmCKSZCKRpAADUAABiAACMAADYCKeTCKdlCKYdAAFaCKcNCKbXAAFeAAAmAAAMAAA6CKihCKhlAAD8AAA6AAAqCLfhCLeTCLNjCK-dCK1XCKqlAAFQCKspAADUCK0NCKvPAAFiCKzZCKynAAFmAAEsAACMAADYCK9PCK4pAADUCK8ZCK7nAAHKAABGAAA-AAAmCLMZCLLNCLCPAAFkCLKXCLJfCLGnAAFmCLIlAAFQAAEsAABIAAAmAADYAAC8CLZlCLQdAAHQCLYNCLVPCLUpAABkAABUCLXXAAFQAAAmAADYCLdZCLcnAAHKAAEsAAEqAAAUCLpTCLojCLlPCLkpAADUAAD2CLnpAADUAAD2AABAAAAUCOOPCNLJCMQLCL9hCL4TCLxbAADqCLzjAABACL1VAAAUCL3lAADIAAEQCL6NAAAKCL8lAADIAAEQCMDTCMANAAAKCMCXAAAcAAAeCMPXCMGVAAAmCMIbAAE2CMOpCMNlCMMjAAA6AAAqAAEQAABiAAAeCMyVCMjNCMahCMVjAADCCMXdAADMCMZlAADIAAD-CMcTAAC0CMedAADMCMilCMhXAAA0AAAeAAEQCMlbAADWCMxXCMqhCMplAADIAAEQCMsTAAAcCMwlCMvjAAA2AAC6AAEQAAAeCNKdCM1TAABsCM_hCM8NCM5pAAAOCM7lAADIAAEQCM-lAADIAAEQCNJXCNIjCNDpAADUCNHbCNGNAAAMAAEOAABiAAAqAAAeAAGCCNfLCNONAAAKCNeXCNRbAAE2CNdTCNWhCNVlAAFQAAEQCNclCNZjAAA6CNbVAAAmAAEYAAD8AAAsAAAeCN1VCNoNCNjdAADMCNnlCNmXAAA0AAAeAAEQCNqbAADWCN0TCNzXCNylCNvhAAFQCNxjAAA2AABAAAEQAAAeAAAsCN9hCN8TCN7dCN6lAAHQAAEQAAGCAAAUCONlCOMTCOLjCOCpAADUCOKXCOJbCOIdCOHNAAAMAABgAAGCAAD2AAAeAABAAAAUAAD8AAACCUXVCQMLCPDjCO2RCOdJCOWhAABACOYTAAAUCOalAAD-COcXAABYAAFQCOjPCOglAAA6COiZAACMAAEqCOllAAD-CO1hCOoTAAAqCOwNCOrbAADYCOvdCOuXAABYAAAcAAAaCO0dCOzXAABYAAAcAABsAADICPCPCO_JCO6hAABACO8TAAAUCO-lAAA6AAEQCPBlAAA6AAEQAAACCPnRCPYTCPHJAAAUCPRhCPMdCPLlAAFWAAF2CPOXAABYCPQZAAHGAAA-CPXPCPUXAAAmCPWZAACMAAA-AAB6CPihCPdJCPclAAD8AAF2CPfXAABYCPhZAAHGAAA-CPmdCPlXAABYAABOAAD4CP3hCP2lCPtJCPsPAADIAAACCPxTCPwXAAFQAAAeCP1XCP0PAAAmAAACAAAeAAEQCP_TCP6JAAAUCP-PCP9XAAAmAAAeAAACCQHJCQGXCQFdCQEPAAAmAAACAAD4AAAeCQLPCQKXAAAmAAAeAAACCSqjCSpRCRmJCQjhCQSTAAAqCQiPCQVdAABoCQdNCQYlAADICQabAAEYCQcZAACYAAC8CQfXAAAoCQhZAACYAAA-AAASCQ3TCQsbCQrPCQodAAAaCQqfAABMAABIAAASCQydCQvXAAFeCQxZAAF6AAA-CQ2NCQ1ZAAF6AAC8AABCCRNbCRIdCRDXCQ8NAAByCQ-lAAA2CRCPCRBnAAFAAAEsAAASCRHnCRGPAAFAAAASAABGCRMlCRLpAABUAAEWAAHQCRddCRUlCRRXAAA2CRTZAAFqAAA-CRcXCRbNCRapCRZPAAAOAAASAABiAAC2AAFQCRllCRkNCRjpCRiPAABkAAASAABiAABCAACICSETCRphAAAqCSDlCR6NCR5PCRybCRvdAAAMCRxfAABcAABICR0pAABkCR2XAAA2CR4ZAAFqAAA-AAASCR-bCR9pAABUAABgCSCdCSBXAAA2AACmAABCAAEaCSodCSVbCSUXCSJNAAByCSLlAAA2CSThCSSPCSRZCSQnAAFAAAEsAAEqAAASAAEaAAGMCSjhCSiXCSZlAAA2CShZCSgNCSfpCSePAAAOAAASAAHeAAAsAAEqAAGMCSnlCSmXAAA2AAGMAAEaAAGgAABqCUWRCTjJCS6TCS5PCSwdAABsCS0NCSzfAAHUAABICS2XAAAcCS4ZAABuAAA-AAASCTGhCTFPCTCNCS_pAABgCTBlAADIAAF2CTElAADIAAF2AAASCTidCThXCTQNCTPPCTMbAAAMCTOpAAAOAABiAAASCTgPCTfbCTeZCTdfCTclCTbnCTarCTZtAAFuAAFwAAESAAFyAAF2AAGGAAGEAAC6AAASAABOAAD4CUVhCT4TCTpdCTolAAHQAAF2CTzNCTynCTxfCTubAACSCTwZAAHKAAC8AABIAAFyCT3bCT2pAABiAABQAABCCUUdCUTXCUCNCT9bAAByCUBPCUApAAAOAAA4AAASCUSlCURbCUQPCUPfCUOZCUNnCUMrCULtAAFuAAFwAAESAAFyAAGIAAGKAAASAAAsAAF2AAGMAAGgAABAAABqCXBLCV2jCVhRCVGTCUhJCUehAABACUgXAAFeAAAyCUlhCUkZAAGeAAF0CU3PCUolAAA6CU2ZCUzNCUydCUtbAAAMCUvpAAAOCUxnAAEuAAEsAABmCU1nAAEuAAEsAAEqCVFZCVEdCVBNCVAXCU9bAAByCU_lAAD-AADIAAAyCVDlAAD-AADIAABmAAB0CVehCVbPCVKlAAA6CVaZCVNJAABACVXNCVWdCVRbAAAMCVTpAAAOCVVnAAEuAAEsAABmCVZnAAEuAAEsAAEqCVdJAABAAAAWCVglAAD-AAHECVrTCVqXCVpPCVmhAADeCVolAAA6AAEQAAACAAAeCV1JCVuhAABACV0XCVzlCVyPAAA6AAACAAEQAAAeAAFYCWchCWblCWadCV7TAAHQCWBJCV-PAADICWARAAD8AAACCWZRCWKNCWJPCWGbAAAMCWIpAAAOAABUAAAWCWYXCWXrCWWZCWVbCWUfCWTnCWStAAFuAAFwAAFyAADEAAAsAAF0AAESAAAyAAFYAABmAAF2CXATCWlJCWkXCWhRAAFeCWjPAAAcAAACAAAyCW_PCW-XCW9lCW8dCWvNCWsbAAAMCWupAAAOAABUCW7fCW6bCW5ZCW4nCW3rCW2tAAFuAAFwAAESAAFyAAF0AAEYAADEAABmAAF2AAAyAAB6AAAqCZFRCYATCXJJCXIPCXHdAABsAABmAAASCXfhCXedCXNlAAHQCXdZCXcjCXXbCXWXCXTNAAByCXVnAAFmAAEsAAAyCXbXCXanAAFmAAEsAAAyAAF2AAEqAABmCX_PCXqNCXplCXmbCXldAAAMAABmCXopAABkAAD2AAEaCX-jCX9dCX8bCX7ZCX6XCX5lCX4fCX3nCX2rCX1tAAFuAAG4AAG6AAG8AADEAAEaAAAyAAF0AADYAABmAABAAAASCYkhCYjJCYiPCYTNCYGlAADICYSjCYRdCYKpAAAOCYQZCYNbAAAMCYPnAAE8AAEsAAEqAABmAAF2CYhdCYWlAADICYgjCYfZCYeXCYbpAAC4CYdnAAE8AAEsAAAyAAEqAAF2AABmAAASAAAUCZEJCZDjCZCdCZBXCYwNCYrbAAByCYvPCYupAAAOAABiAAASCZAZCY_bCY-PCY9lCY8fCY7nCY6rCY5tAAFuAAG-AAHCAAHAAADEAAHEAAASAADYAAF0AAAyAABmAAAqAAAUAABqCvMNCjzbCeKpCbVRCaCJCZNTAAAsCZPhAABgCZnjCZSVAABUCZgBCZVLAAB8CZdPCZYHAABeCZadAAAMCZcfAABcAABICZfXAACoAAAmCZkPCZjlAABkAAHECZmLAAB8AAASCZ5BCZyPCZrdAAAMCZtfAABcCZvXAACoCZxlAABkAAFQCZ2LCZ1VAADYAAAqCZ4XAACoAADeCaBVCZ-PCZ9dAAAMAAD4CaALAADYAAASAAAqCawPCaTLCaGjAAB8CaIVAADYCaQBCaLdAAAMCaNfAABcCaPHAABqAABICaSdAAAMAABmCaVdAAAMCapBCamHCaZjAABeCabfAABcCalhCaeTAABiCakVCahXAAAwCajlAABkAAFSAAAUAABACaofAABcAABICavTCashAABiCaulAABkAAEaAAGgCbELCazVAADYCa1jAAB8Ca_BCa8hCa5TAABiCa7XAACoAAAcCa-XAACoAAAoCbDhCbCTAABiAAAWAAB6CbMhCbHTAABiCbLBCbKXAACoAAAcAAASCbUBCbTjCbQVAABUCbSXAACoAAAmAABAAAASCclLCbYVAADYCbyTCbbhAABiCbjPCbejAAB8CbgJAAAsCbilAABkAAD8CblJAAAsCbnjAAB8CbxBCbwHCbvXCbuZCbtdAABwAABoAACYAAAoAAACAAB6CcaBCcBJCb6HCb3hAABgCb5jAAB8AAAqCcAPCb9hAABgCb_lAABkAAEQAAACCcNPCcEjAAB8CcGlAABkCcMhCcLHCcKdAAAMAAFaAAEQAAAqCcZHCcQjAAB8CcYhCcXXCcWZCcVdAABwAABsAABuAAAcAAAqAAACCcgJCcdhAABgCcfjAAB8AAAqCckPCcjlAABkAAF4AAAWCdNPCc4JCcphAABgCcrTAAAsCctlAABkCc3BCc2HCc1jCcyVAABUCc0dAAAMAAFWAAD-AAEQAAFgCc-TCc7hAABiCc9lAABkAAD8CdIBCdHVCdClAABkCdGHCdFjAABUAAD-AAEQAAAUCdMVCdLlAABkAAFgAAAUCdpVCdQjAABUCdoBCdZTCdUhAABiCdYHCdXJAAAsAABAAAACCdhJCdgHCddhAABgCdfZAAF0AADiAAACCdnhCdmHCdlZAAF0AABuAAACAABAAAASCeJBCdwhCdtTAABiCdvJAABgAAAUCd8JCd7HCd4jCd3XCd2ZAACWAACMAAAmCd6TAAAsAAAqAAACCeIjCeHTCeGHCeFlCeEZCeDXAACWAAAmAACMAADIAAACAAAUAABAAAASCfYRCfXdCegTCePJAAAsCeThCeSlAACIAADKCeZLCeWPAAAMCeYlAADaAADICefBCecPAAAMCeelAADaAADIAAD0Ce6BCe3HCekLAABqCemXAAByCeoPAAAMCeyjCexVCewJCethAAEYCevlAADaAADKAAAcAAAmCe2hCe1lAADaAAA6AADeCe5lAADaAADKCfKVCfJjCe-LAADYCfGJCfBhAAEYCfDXAAByCfFlAADaAADKCfIPAAAMAAASAADUCfMPAAAMCfQhCfPXAAByAAAyCfWjCfVLCfUlAADaAADKAAASAAAqAAAICjaHCilBCgyJCf3LCfqhCffTAAAsCfhVAADYCfjjAABACfnPCfmlAADIAADKCfpfAACGAACECfsTAAAsCf2dCfvVAADYCf1jCfyPAAAMCf0rAAB-AAB2AAAqAAAICgHPCf6TAAAsCgEhCgBVCf-jAAEYCgAlAADIAADKCgDlAADIAADKCgGdAAAMAAAICgXjCgOVCgLhAAEYCgNrAAECAAB2CgQTAAAsCgWXCgVrCgUZAACOAACMAAB2AAAmCglVCgaTAAAsCgghCgflCgefAADEAACEAAA6CgkdCgjZAAF0AADiAAAICgxlCgoTAAAsCgwhCgvXCguZCgtrAACUAAB2AACMAAAmAAAqAAA6ChmhChJTCg8jCg3VAAAqCg5LAAC6Cg7ZAAGEAAHGChEVCg_LAADYChDlChCdAACIAAAIAADKChIlChHdAACIAAAIAADKChXLChUPChNVAADYChRjChQdAAAMAAAIChTdAAAMAAAIChWfAACGAACEChlVChcjChbZAAF0AAF6ChgPChfdAAAMAAAIChklChjZAAF0AABuAAA6AAAUCh8PChvVChqLAADYChujChtdAAAMAAAIAABACh3jCh0LChzdAAAMAAAICh2dAAAMAAAICh7LCh6dAAAMAAAIAABACiajCiPTCiCVCiBrAAECAAB2CiGLCiFrAAB-AAB2CiOlCiNXCiMZCiLrAACOAAB2AACMAAAmAADICiZdCiUVCiTZAAF0AABuCiYLCiXfAACGAACEAAAUAAAICieVCidLAADYAABACikLCijTCiifAACGAACEAAAqAABACjLLCioVAADYCjKjCi7TCiwPCithAAC6CivdAAAMAAAICiyhAAC6Ci0JAAAsCi6dCi5lCi4rAAB-AAB2AADIAAAICjFJCi-hAABACjEdCjBPAAAMCjDrAAB-AAB2AAAICjJPCjIdAAAMAAAIAAAWAADUCjZPCjQJCjPdAAAMAAAICjYhCjVTCjUdAAAMAAAICjXdAAAMAAAIAAD0AAASCjgBCjfPCjedAAAMAAAIAAACCjmVCjljCjkLAADYAABqAADUCjyLCjxjCjwPCjtTCjsdAAAMAAAICjvlAAA6AADKAAACAADUAABqCsxBCqSHCn_TCl6VCknhCkOJCj7LAAAUCj9jAAAqCkFPCkARAAAYCkCpAABgCkEdAABsAAAACkHRAAFYCkJpAABgCkNlCkMdAAHQAAAAAAA6CkQjAAAqCkapCkTLAAEOCkXPCkWdAAAOAAAACkZnAAHAAAEuCkmXCkjLCkeRAAAwCkgPAAAmCkifAADEAACECkllAAFQAADKAACgClBJCkqRAAFYCk2PCktLAAAUCkzpCkwjAAEkCkydAAAOAAAACk1dAABsAAAACk8jCk5pAAEkCk7fAADEAACECk-LAAAUClAfAADEAAFEClhPClQpClLLClGRAABqClIjAAB8ClKdAAAOAAAAClPjClOrAACwAAFKAABAClYLClTRAABqClXdClWfAADEAADsAAAAClgjClfrCleXCldlAAA2AADKAACgAAB2AABAClrRClkLAABqClqjClprCloXAAAwAACgAAE6AABACl3pClyjClxlClwZAAFqAAFIAADICl2LCl1ZAAF0AAFIAABACl5fAADEAACECnUjCmrLCmSPCmFhCmAJAABACmCpAAB8CmEdAADgAAAACmHpAAB8CmLJCmKdAABsAAAACmNRAABqCmRdCmQlAAA6AADKAAAACmahCmVJAABACmXpAAB8CmZZAAGEAAFICmiJCmdRAABqCmfpAAB8CmhfAAGKAACECmkpAAB8CmqrCmnRAABqCmpfAAEIAACEAAB2CnTPCm-JCm1hCmwpAABgCmyRAADGCm0XAAAcAABYCm7RCm4pAABeCm6dAABsAAAACm9dAABsAAAACnGpCnDhCnCdAAAOAAAACnFrAACwAAEACnShCnRXCnQrCnLZAACOCnPdCnOlAAFQAADKAAAAAAB2AACgAAD2AAFMCniPCndJCncpCnZhAABgCnbdAAAOAAAAAABUCnhpCngdAAAOAAAAAABUCn-LCntJCnmRAABqCnspCnphAABgCnrZAAGIAAFIAABUCnzhCnypCnxdAAEWAAAAAABUCn1RAABqCn9pCn8XCn7ZCn6dAAFGAAAAAACYAAAoAABUAAFMCpnhCo4JCoXPCoEpAABgCoOjCoHLAABACoLVCoKXAAAoAACgCoNrAAE6AAB2CoWVCoTLCoSlAADIAADKCoVlAADIAADKAABUCojLCoapAABgCogVCodRAABqCoffAADEAACECoijAABAAABUCo3VCosjCopRCooXAAAwAACgCorfAADEAAFECoyRCovpAABgCoxlAAD8AAA6Co0pAABgCo2fAADEAACEAAFMCpmPCpHpCpERCo9LAABqCo_jAABeCpDVCpCXAAAwAACgAAAUCpGdAAAOAAAACpRRCpKLAABqCpQjCpPVCpOXAAAwAACgAAAUAAA4CpfjCpeXCpXVCpWfAADEAADwCpddCpcfCpbrAAEIAAB2AADwAAAAAACgCplVCpkXCpjfAADEAADwAACgAABUAAAuCp1PCp0pCpvjCpsLAAB8CpulAABkAACeCpzVCpydAAAOAAAAAAAqAABiCqRJCqCjCqBpCp6LAAB8CqAVCp_lCp-ZAAFqAAFIAACeAAFMAABiCqQVCqLLCqKdCqHRAABqCqJpAABWAABiAAAACqPdCqOZAAF0AADiAAAAAAAqAAAuCrAPCqXpCqWdAAAOAAAACq_dCq-lCq9XCqsTCqdJAAAcCqfhAAFQCqnVCqiLAAAmCqmfCqljAAA2AABAAACsCqrLCqqjAAA6AABUAAD2Cq8hCqvJAADICq1LCqyVAAAmCq0jAAA6AABUCq7fCq6VCq5jAAA2AAA4AAAUAACsAABiAACgAADKAAAACswRCsvdCsGpCrjJCrGhAABgCrOTCrLLCrKXAAFeAACgCrNXAAFeAACgCrWLCrVXCrSVAABWCrUjAAB8AAAqAACgCriXCrhVCrglCrfZCrcjAAA2CrefAAEGAAEoAAFIAACeAAFMAACgCr3LCr2XCrnVAABWCrrhCrqTAAEWAAAuCrtjAAB8Cr1ZCr0rCrzTCryfAAEGAAEoAAAqAAECAACYAACgCr7hCr6TAAEWAAAuCsFVCsETCsDlCsCXCsBjAAA2AABAAACgAADIAAAuAAFMCsulCsdTCscXCsLJAAFaCsNhAAFQCsVVCsQLAABYCsUrCsTjAAA2AABAAAB2CsbLCsarCsZjAAD-AABUAAB2AAD2AACgCsnVCsmXCshLAABYCslJCskhAAD8AABiAAAuAACgCstLCsshCsrJAAD8AAAuAABiAAFMAADKAAAAAAACCvLVCuKLCtzjCtIPCtDhCs4JAABACs6TAAAqCtARCs9pAAB8Cs_lAAA6AADKCtCXAAAmAACgCtFpAAB8CtHlAAA6AADKCtYRCtRJCtMhAABACtOTAAAUCtQlAAD-AACeCtXTCtUpAAB8CtWlAAD-AADKAAAuCtyHCthJCtcpAAB8CtehAABACtgTAAAUAABiCtxTCtkhAAAqCtmpAAB8CtwlCtvdCtufCttrCtsXAAA2AACgAAB2AACEAAAAAADIAAAuAAACCuJpCt4PCt3dAAAOAAAACuETCt_HCt8hAAEOCt-JAAAUAAB6CuDRCuCdAABWAAAAAAACCuIhCuHJAABgAAAuAACKAADUCvKPCutJCuUhCuPpAABgCuTjCuSXAAAoAACgAADUCumTCufpCuaRCuZdAAAOAAAACueHCuddAAAOAAAAAABqCujHCuidAABsAAAACulXAAAcAACgCusjCurlCuqpAABkAABiAACeAACKCvJTCu-pCuxlAABkCu3HCu2hCu1dAAAOAAAAAAEaCu9RCu8hCu7dAAAOAAAAAAEaAABqCvEHCvDhCvCjAAAqAADUAAD0CvIjCvHhAAAqAAD0AADUAADqAAASAADWC5yHC39BC1ibCyDVCwSjCvthCvUTAAAqCvgJCvfPCvYLAABACvaRAADGCvcpAABUCvelAADIAADKAAAkCvoRCvnPCvkLAABqCvmXAAAwAAEgAAAkCvsXCvrZAAF0AAF6AACaCwFJCv4TCvxRAAFYCv3PCv0LAAAUCv2XAAAcAACaAAAkCv6pAABUCwElCwDPCv-LAAA6CwAXAAA2CwCnAAFyAAFmAAAkAADKCwRPCwMRCwJLAABqCwLpAABUAABgCwQlCwPXAAA2AACaAAD8AAAkCxGLCwrJCwWTAAAUCwehCwZRAABqCwdPCwclAADIAAHSAAAkCwgRAABqCwmpCwlXCwkPAAAmAAAkAACaCwqPCwpXAAAmAACaAAAkCwtRAABqCxBTCw4hCwxpAABiCw3PCw2lCw1dAACIAAAIAADKAAAkCxAPCw_pCw-lCw9XAAAmAACaAAD8AABgAAAkCxFPCxEXAAAmAACaAAAkCxiTCxThCxSPCxPJCxMRAAAYCxOlAADIAAD-CxRpAABiAAB8AAAkCxhJCxWRAAFYCxgPCxflCxadAAAaCxepCxdXAAAcAACaAAAIAAD-AAAkAABACx0hCxzPCxoJCxnlAADIAAGaCxsRCxrXAAAwAAEgCxylCxxXCxwZAAF0AAF6AACaAAD-AAAkCyCJCyBPCyAlCx_XCx-pCx7ZAAF0Cx9RAAAwAAGeAAB8AAGOAAGaAAAkAABACz9LCy8JCyhTCyShCyRPCyKjAABACyMdAAAaCyORAABqCyQlAADIAAHSAAAkCyURAABqCygPCybjCyYpAAA4CyadAAAaAAAICyddAAAaCyfXAAAcAACaAAAkCyrhCyqPCyljAABACynlAADICypRAABqAAHSAAAkCy7jCy2pCyvRAABqCy1XCy0PCyzlAAA6AAHSAAAkAACaCy6PCy5lAAA6AADKAAAkAAAqCzkhCzPTCzIjCzHPCzCdAADgCzERAABqCzGpAABiAAAIAAAkCzKpAABiCzOlCzNdAACIAAAIAADKCzRRAABqCzjPCzYjCzXXCzWlAAA6AAHSAACaCzilCzhXCzgpCzfdCzefAAEeAAHUAAGkAAEkAACaAAHSAAAkCzsjCzrPCzoRAABqCzqlAAA6AAD8AAAkCz8TCz7PCzwRAABqCz6lCz5XCz4pCz3dCz2fAAEeAAHiAAHkAABgAACaAAD8AAAkAAAqC1HjC0oTC0PhC0OPC0FJC0EdAAAaAAHMC0NdC0MXC0JlAACIC0LpAABiAADKAAEKAAHMAAAkC0bJC0WRC0VPC0UdAAAaAAHMAAAkC0aPC0ZXAAAcAABYAAAkC0npC0mXC0llC0gZAACWC0kPC0jnAAFyAAG2AAAkAAEcAAEKAABgC1GJC05hC04PC0tRAADGC03XC0ypC0xZAACWAAHGC02dC01lAADIAADKAAAIAABYAAAkC1FpC1EXC09ZAACWC1DPC1ClC1BnAAFyAAHKAAGsAAAkAAEKAAEOAAAUC1ThC1SlC1NTC1MdAACIAAHMC1RJC1QPAADIAAAkAAAUAAGaC1hJC1gTC1fPC1aRC1ZdAAAaAAHMC1elC1dXAAAcAABYAAD-AAAkAAAqAABAC3ETC2JRC1qJC1nVAAFYC1pLAABqAADYC16hC13VC1ujAAAqC1wLAABqC12rC11PC10XAAAwAACgAAAkAAB-C15LAABqAADYC2GVC2FPC1-LAABqC2ErC2DjC2CXAAAwAACgAABAAACUAAAkC2ILAABqAADYC3DPC2ohC2fLC2UJC2PjAABAC2RVAAAUC2TXAAAcAACaC2YjC2XXAADeAACaC2eXC2bVAAAmC2dlAAFQAAHSAACaC2nVC2ijAAAqC2mlC2lXAAFQAACaAAD-AADYC2wJC2tLC2sXAAAcAACaC2vXAAAcAACaC28VC27lC26XC21jAAA2C25rC24fAADEAACSAACUAACaAAD8C3CjC3BLC3AlAAA6AAD8AADYAAEYAAAkC38JC3lhC3kPC3TLC3KRAABqC3MjAABAC3SXC3PVAAAmC3RlAADIAAHSAACaC3bjC3aVC3XRAADGC3ZXAAAoAACaAADYC3jVC3gRC3frAAE6AAB-C3ilAADIAAD-AADYAAAkC3zLC3oRAABqC3yPC3xXC3wlC3tjAAA6C3vVAAAmAAAqAACeAACaAAAkC37jC36VC35lC34XAAA2AACgAACeAADYAAC6AAAsC5xLC5CVC4jjC4iPC4NJC4EhAABAC4GTAAAUC4IlAAA6C4MbC4LpAABUAADKAACeC4XRC4QlAAA6C4WhC4TTAAAqC4VXAAAmAAEgAAEcC4dTC4ahAAAqC4clAAA6AAD8C4hbC4glAAA6AAHSAAAsAAAkC5BPC4wJC4nTAAAUC4rhC4qlAADIAAF2C4vbC4uXAAAmAABOAACKC5AhC45TC42bC41pAABiAADUC44XAAAmAACgC49RC48XAAAmAAEgC4_XAAAmAACaAADCAAAkC5wPC5bjC5UTC5JhC5IdAADgAABmC5RJC5ORC5NdAABsAABmC5QXAAAcAAAyC5TlAAA6AAEcC5aJC5XhAABAC5ZlAAA6AAHEAAC0C5nJC5mbC5hTC5gdAAAaAABmC5lhC5klAADIAAF2AAAqAADWC5vhC5uTC5tbC5spAABiAADUAADWAAC0AADCAAAkAAAKDAiPC9XLC7QJC7PRC6KTC6FhC56jAABAC58dAABsC5-VAAAUC6EBC6DbC6CfAABMAABIAAAAAABmC6HXAAAcC6JZAABuAAA-C6shC6VVC6OjAABAC6QlAADIC6UpC6TZAACMAAEqAADKC6XjAABAC6nBC6alAADIC6mpC6lXC6edAAC4C6kbC6jZC6ifAADsAABIAAEqAAAAAAA2AADKC6rpC6qlAADIAAF2AADUC68jC6vlAAA6C67bC60VC6zXAAAmAAFQC66BC65pC64nAAEuAAEsAADKAAHEAACeC7KBC7FbC7EVC7BXAAAmC7DZAACMAAA-AAAqC7JXC7IVAAAmAAAqAACgC7OVC7NXAAAmAABOAAAqAAEEC9WRC73jC7cVC7VlAAA6C7bhC7YTAAAqC7aXAAAmAAEgAAEcC7qTC7nhC7gdAADgC7iZAADiC7mbC7llAAA6AAEqAAAAC7plAAA6AAEcC70hC7zdC7yXC7vlAAA6C7xpAADQAADKAAEgAAGkC72lAAA6AAEcC8LVC7-hC77XAAAmC79ZAACMAAA-C8GTC8FBC8CXAAAmC8EZAACMAAA-AADCC8KBC8JXAAAmAAEgAADCC9NBC82hC8hTC8YbC8VlC8SdAACIC8UpAABiAAAIC8XpAABiAADKC8gXC8fdC8clAAFQC8epAAEWAABUAAAAAACgC81bC80lC8zpC8yXC8xdC8wZC8vfC8unC8trC8stAAFuAAHaAAHWAAHYAAGcAAEiAAGkAAEgAAEkAAHcAAAsC9MTC9LbC9KlC9JpC9IXC9HdC9GZC9FfC9EnC9DrC9CtAAFuAAGwAAG0AAGyAAHmAAHoAAHkAAHqAABgAAEcAAEYAAAqC9VhC9UTC9TbC9SpAABiAADUAADWAAC0AADCAAEEDAhBC-2JC-1RC9iTC9ddAABsC9hbC9gfAABMAABIAAAAC92hC9vVC9qjC9nXAAAoC9pZAACYAAA-C9upC9tlAADIAAGaAAB8C9zpC9ydAAC4AAHMC91lAADIAADKC-eVC-JjC-EbC97pAABUC-DdC-ClC9_XAAA2C-BnAAFAAABGAADKAAAIC-IlC-HXAAA2AACgAACeC-dbC-cpC-bXC-adC-ZZC-YlC-XfC-WnC-VrC-UtAAFuAAGUAAGWAAGYAAGQAAGaAAGSAAGiAAGOAAB8AAC6C-0jC-zdC-ybC-xXC-wpC-vZC-ulC-tfC-snC-rrC-qtAAFuAAGmAAGqAAGoAAGuAAGsAAEMAAEOAAEKAADYAAHMAAAqAAEEC_whC_NTC_AbC-7pAABiC-_lC--dAACIAAAIAADKC_MXC_DlAAFQC_LRC_KjC_JdC_IpAAEWAADKAAAAAAGaAAEEAACgC_vRC_uVC_tbC_ajC_TpAABUC_ZdC_YlC_XXAAA2AAEgAADKAAAIC_spC_rXC_qdC_plC_oZC_nfC_mnC_lrC_ktAAFuAAGUAAGWAAGYAAGcAAEiAAGaAAGkAAEgAAB8AAAsAAAUAAEEDAWTC_9VC_8lC_7jC_4bC_3pAABUAABgC_6XAAA2AACgAABAAAEcDAVjDAURDATbDASpDARlDAQXDAPdDAOZDANfDAMnDALrDAKtAAFuAAGwAAG0AAGyAAGuAAEMAAHMAAEKAAEcAABgAADYAAEEAABADAgVDAfbDAejDAdlDAcXAAA2AAEgAAEcAABAAAAsAAAUAAAKAAAk"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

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

#print axioms checked_030
#print axioms checked_031

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06719
