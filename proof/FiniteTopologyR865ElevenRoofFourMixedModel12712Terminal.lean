module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel12712MaskWindow012

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1952, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 546, 552, 560, 580, 584, 592, 1025, 1058, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088], [68, 516, 1028], [40, 80, 516, 520, 576, 1028, 1032, 1088], [257], [513], [132], [130], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27651, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24582, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨6156, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨266252, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨5129, ⟨[(1,5), (4,5), (1,7), (4,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨27744, ⟨[(1,5), (3,5), (2,6), (3,6), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨287840, ⟨[(1,5), (3,5), (2,6), (3,6), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3077, ⟨[(1,5), (3,5), (1,7), (3,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨30730, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨157792, ⟨[(1,5), (3,5), (2,6), (3,6), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨40970, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨46176, ⟨[(1,5), (4,5), (2,6), (4,6), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1068128, ⟨[(1,5), (3,5), (2,6), (3,6), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5226, ⟨[(1,5), (4,5), (2,7), (4,7), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3232, ⟨[(1,5), (3,5), (1,8), (3,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5408, ⟨[(1,5), (4,5), (1,8), (4,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1584, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨198144, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨1114262, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8854, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196656, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1122816, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨198, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨10246, ⟨[(2,7), (3,7), (2,9), (3,9)], [68, 516, 1028]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1328131, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1328224, ⟨[(1,5), (3,5), (2,6), (3,6), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨330240, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨3408992, ⟨[(1,5), (3,5), (2,6), (3,6), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2171392, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨3411978, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨24908, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨3408899, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3932170, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨616960, ⟨[(3,5), (4,5), (2,6), (3,6), (0,9), (2,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨24768, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨352768, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2162832, ⟨[(0,8), (3,8), (0,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327824, ⟨[(0,8), (3,8), (0,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1606659, ⟨[(1,5), (4,5), (2,6), (4,6), (1,7), (2,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081354, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5768195, ⟨[(1,5), (4,5), (2,6), (4,6), (1,7), (2,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5242890, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨525321, ⟨[(1,5), (4,5), (1,7), (4,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨525418, ⟨[(1,5), (4,5), (2,7), (4,7), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨263328, ⟨[(1,5), (3,5), (1,8), (3,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3145920, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨1065152, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨332048, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327964, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨396, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨1126672, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1126556, ⟨[(3,7), (4,7), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49536, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨20492, ⟨[(3,7), (4,7), (3,9), (4,9)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2165248, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1131008, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨1130640, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133125, ⟨[(1,5), (3,5), (1,7), (3,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49164, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨6928, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨135177, ⟨[(1,5), (4,5), (1,7), (4,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2704, ⟨[(0,8), (3,8), (0,9), (3,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1198083, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41065, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨4202601, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨165, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨4727904, ⟨[(1,5), (4,5), (2,6), (4,6), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41164, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨4202700, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨525484, ⟨[(1,5), (4,5), (3,7), (4,7), (1,8), (3,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9312, ⟨[(1,8), (2,8), (1,9), (2,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨157699, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨551696, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,9), (2,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8986, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨417795, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24970, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨263173, ⟨[(1,5), (3,5), (1,7), (3,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2129932, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081449, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨6291468, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨5242985, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨3145829, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨297, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨6528, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨25232, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨160131, ⟨[(1,5), (4,5), (2,6), (3,6), (1,7), (2,7), (3,8), (4,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1657104, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,10), (2,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨852240, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2171162, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114394, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41280, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨1114192, ⟨[(0,8), (2,8), (0,10), (2,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨352336, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4268544, ⟨[(2,6), (4,6), (0,9), (2,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4268112, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1064966, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨12492, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨3174, ⟨[(1,5), (3,5), (2,7), (3,7), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1124496, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12298, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨525600, ⟨[(1,5), (4,5), (1,8), (4,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨594432, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589914, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105350, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨46246, ⟨[(1,5), (4,5), (2,6), (4,6), (2,7), (3,7), (1,8), (3,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2195728, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41350, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨4202886, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨9382, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589980, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2105738, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨9514, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130304, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨1081664, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨266624, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨590096, ⟨[(0,8), (4,8), (0,10), (4,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327766, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4264448, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20864, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨4260112, ⟨[(0,8), (4,8), (0,10), (4,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3372, ⟨[(1,5), (3,5), (3,7), (4,7), (1,8), (4,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨592016, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨54277, ⟨[(1,5), (4,5), (3,6), (4,6), (1,7), (3,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨135274, ⟨[(1,5), (4,5), (2,7), (4,7), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6346, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨135340, ⟨[(1,5), (4,5), (3,7), (4,7), (1,8), (3,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4764, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨31040, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨2498563, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105507, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨655369, ⟨[(1,5), (4,5), (1,7), (4,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393376, ⟨[(1,5), (3,5), (1,8), (3,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786601, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨8755, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨533824, ⟨[(1,5), (4,5), (2,8), (4,8), (1,9), (2,9)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨49321, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨2130089, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨4665, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨52512, ⟨[(1,5), (3,5), (3,6), (4,6), (1,8), (4,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨266442, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨49354, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨42272, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2130122, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨4698, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2200624, ⟨[(1,5), (4,5), (3,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨526348, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨133420, ⟨[(1,5), (3,5), (3,7), (4,7), (1,8), (4,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2844, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨47296, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨590997, ⟨[(1,5), (4,5), (1,7), (3,7), (0,8), (3,8), (0,10), (4,10)], [130]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨46277, ⟨[(1,5), (4,5), (2,6), (4,6), (1,7), (3,7), (2,8), (3,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9413, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1086661, ⟨[(1,5), (4,5), (2,6), (4,6), (1,7), (3,7), (2,8), (3,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨52233, ⟨[(1,5), (3,5), (3,6), (4,6), (1,7), (4,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4213769, ⟨[(1,5), (3,5), (3,6), (4,6), (1,7), (4,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1817, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨3670, ⟨[(1,5), (3,5), (2,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133222, ⟨[(1,5), (3,5), (2,7), (3,7), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2646, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5509, ⟨[(1,5), (4,5), (1,7), (3,7), (3,8), (4,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1619, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨196757, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨135557, ⟨[(1,5), (4,5), (1,7), (3,7), (3,8), (4,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4880, ⟨[(0,8), (4,8), (0,9), (4,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196691, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨135456, ⟨[(1,5), (4,5), (1,8), (4,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨525701, ⟨[(1,5), (4,5), (1,7), (3,7), (3,8), (4,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1685, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨5443, ⟨[(1,5), (4,5), (1,7), (2,7), (2,8), (4,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1123376, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨5292, ⟨[(1,5), (4,5), (3,7), (4,7), (1,8), (3,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨526720, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨133513, ⟨[(1,5), (3,5), (1,7), (4,7), (3,8), (4,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨263561, ⟨[(1,5), (3,5), (1,7), (4,7), (3,8), (4,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6470, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨3465, ⟨[(1,5), (3,5), (1,7), (4,7), (3,8), (4,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6313, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨196889, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1126457, ⟨[(1,7), (4,7), (0,8), (1,8), (2,9), (4,9), (0,10), (2,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1198176, ⟨[(1,5), (3,5), (2,6), (3,6), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2238560, ⟨[(1,5), (3,5), (2,6), (3,6), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨176224, ⟨[(1,5), (4,5), (2,6), (4,6), (1,8), (2,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9219, ⟨[(1,7), (2,7), (1,9), (2,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8784, ⟨[(0,8), (2,8), (0,9), (2,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2165808, ⟨[(1,5), (3,5), (0,8), (1,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨31011, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨2111779, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨41251, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨2170931, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨312329, ⟨[(1,5), (3,5), (3,6), (4,6), (1,7), (4,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨852025, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2195513, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1130549, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327733, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162741, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114163, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6437, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨49445, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20773, ⟨[(1,7), (3,7), (1,8), (4,8), (3,9), (4,9)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨17413, ⟨[(1,7), (3,7), (1,9), (3,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3267, ⟨[(1,5), (3,5), (1,7), (2,7), (2,8), (3,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1124636, ⟨[(3,7), (4,7), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25900, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4202816, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨9545, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨198940, ⟨[(1,5), (3,5), (3,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2162972, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨526905, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25141, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2613, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16949, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨526096, ⟨[(1,5), (4,5), (0,8), (4,8), (0,9), (1,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨53008, ⟨[(1,5), (3,5), (3,6), (4,6), (0,8), (4,8), (0,9), (1,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨526629, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨266533, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨551203, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨1331491, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨176131, ⟨[(1,5), (4,5), (2,6), (4,6), (1,7), (2,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1068035, ⟨[(1,5), (3,5), (2,6), (3,6), (1,7), (2,7)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨54928, ⟨[(1,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,9), (1,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨50841, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨17040, ⟨[(0,8), (3,8), (0,9), (3,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065123, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨2135696, ⟨[(1,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,9), (1,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2229904, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1181466, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨200860, ⟨[(1,5), (4,5), (3,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨35852, ⟨[(1,5), (3,5), (3,7), (4,7), (1,9), (4,9)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨33801, ⟨[(1,7), (4,7), (1,9), (4,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨526505, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589881, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨590896, ⟨[(1,5), (4,5), (0,8), (1,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨4268182, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,10), (4,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨13702, ⟨[(1,5), (4,5), (2,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [40, 80, 516, 520, 576, 1028, 1032, 1088]⟩⟩,
  .edge ⟨176294, ⟨[(1,5), (4,5), (2,6), (4,6), (2,7), (3,7), (1,8), (3,8)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1867782, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 516, 1028]⟩⟩,
  .edge ⟨250000, ⟨[(1,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨47267, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [68, 516, 1028]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4266128, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4276368, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4268083, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,10), (4,10)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33552, ⟨[(0,8), (4,8), (0,9), (4,9)], [34, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BmWHArjFAPWPAAFRAABmAIvJADqLAAJBAACGACLbAAoDAANNAAAsAAZhAAQTAAAmAASZAADKAAUpAAAkAAWVAADcAAYfAAAUAADmAAbZAADKAAdTAAAmAAffAAAUAAhVAADcAAnpAAkXAAAuAAmrAADSAABwAADmABihABBVAAsTAAAgAAuNAACQAAwZAAFYAAynAACOAA0XAAAcAA2lAABKAA4pAAFWABAfAA7rAABIAA9dAAB4AA_jAAAoAACAAADmABJTABEdAACsABGZAAEAABINAAFyAAFUABXNABMdAABEABOpAAC6ABWXABRZAAAEABTnAADeABVtAACMAABQAAG4ABhZABajAAAoABcpAABqABeXAAAEABgdAABuAACAAAFUABuVABlNAACQABnTAAAgABpZAAFYABrXAAAcABtlAABaAAA0AB-NABxTAAFyABzZAADEAB1dAABEAB9pAB4rAABcAB8XAB7nAAEmAADOAABwAAByACKZACBTAAEAACDXAAAEACFdAABuACJpACIjAAD-AAAiAAByAAFUAC_hACoVACPZAAFYACRXAAAcAChNACUDAAAsACedACXpAABeACZjAAAoACbnAACOACdfAAB4AAG2ACgjAAAoAACSACndACkpAAB0ACmfAAB4AAC4AAECAC-DACrNAAAsAC3ZACupAAAkACwjAAAoACyTAAEAAC2fAC1nAADeAAEQAAC4AC5pAAAkAC9fAC8nAADeAAEQAAC4AAFwADPTADCVAAAgADODADFNAAAsADHZAAEAADNfADKdAAB4ADMXAAB-AAECAAC4AAFwADhVADSZAAFYADUXAAAcADedADdrADaNADZpAABcAAAqADctAACiAAC-AAA4ADglAABaAAA0ADpDADkNAAAsADopADntAABSAAC-AAAqAAFwAF8bAERDADuNAAAsADwdAAACAEChADzZAADKAEBVAD2BAAFwAD4TAAAmAD6pAAAkAD8XAAAuAD-rAABIAEAfAAAUAADmAAAeAEEZAADKAEQVAEHBAAFwAEJTAAAmAELXAAAuAEPpAEOrAADSAABwAAByAAAeAFRhAEkZAEVTAAEAAEXNAADEAEjBAEaVAAAIAEcjAAB8AEeXAAAEAEgdAABuAEipAABqAAAYAABWAEuTAEndAACsAEtVAEqBAAFSAEsNAAFyAABWAAAeAFGNAFFVAEyBAAEyAE0dAABEAE2pAAC6AE4tAACMAFAXAE7nAADeAE9fAACKAE_lAABKAAG0AFEjAFDlAABKAAG0AACAAAAeAFQVAFPBAFKnAABUAFMfAAHMAFOjAAFGAAFOAABWAAAeAFjZAFUNAADEAFiBAFXVAAAIAFZTAAEAAFbXAAAEAFddAABuAFhpAFgjAAB8AAAiAAAYAABWAF7VAFwBAFnTAAFSAFpXAAAOAFrNAAEyAFtfAAHMAFvnAABUAADOAF0TAFzNAAFyAABWAF6NAF3dAABEAF5tAACMAADuAABWAAAeAIEVAGfBAGQhAGBZAAAIAGDXAAAOAGNNAGGDAAAsAGIdAAGSAGKnAABUAGMjAAFGAAFOAGPdAAGSAAECAGSTAAFSAGUXAAAOAGWdAAGSAGYZAAAIAGeNAGdrAGcpAABcAAAqAAA4AAECAHNhAG4DAGjNAAAsAGvZAGmTAAEAAGopAAAkAGqXAAAEAGsdAABuAGujAAHIAAASAG3fAGypAAAkAG0XAAHKAG2dAAB4AAECAAC4AHAZAG7dAABuAG9XAAAEAG_jAAHIAACSAHEXAHDfAAHKAAF6AHMdAHLNAHIpAABeAHKrAABIAAF4AABWAAF2AHfTAHQZAAEAAHaDAHTNAAAsAHZfAHWXAAB-AHYdAAB4AAECAAC4AHcXAAB-AHedAAG-AAF2AHxZAHiXAAAEAHkdAABuAHuDAHnNAAAsAHtpAHsrAHrlAAAGAAA0AAA4AAAqAHwlAAAGAAA0AH5DAH0NAAAsAH4fAH3pAABOAAAqAAC4AH9XAH8fAAHKAAF6AIDdAICrAIBfAAB4AAF6AAA4AAF2AIuNAIZhAIIDAAAsAIYZAILdAABuAINXAAAEAIXBAIQjAAB8AIWfAITrAABIAIVnAADeAADMAAEYAAAAAAAeAIfTAIcDAAAsAIeZAAEAAAAeAItZAIiDAAAsAIkdAABuAImXAAAEAIsBAIrrAIqfAACeAAEYAAA4AAAAAAAeAACQAL1LAJmNAIzBAACGAI1DAAAsAJNVAI4bAACQAI6ZAAFYAJIhAI9XAAAcAJHTAJAjAAAiAJGdAJDpAABeAJFfAAB4AAG2AACSAAB6AJMTAJLlAABaAABiAAFKAJlbAJQZAADEAJkTAJdhAJUdAABEAJWpAAAqAJcXAJZrAAA4AJblAAA0AAAwAAG4AJfdAABEAJjlAJitAACMAADyAABiAAFKAAFwAJoBAACGAK0bAKDDAJsZAADKAJ2hAJ1TAJwpAAAqAJyXAAAuAJ0fAAAUAADmAAFKAJ4fAAAUAKCTAKBpAKAlAJ9VAABaAJ_rAADSAADWAABiAAC6AAFKAKjhAKeTAKPZAKIVAAFYAKKdAABuAKMpAAAqAKOXAAAEAAG4AKdVAKSXAAAcAKUpAAAqAKcfAKXrAAA4AKZdAAB4AKbjAAAiAACAAADmAAFUAKiVAKhZAAFYAAFKAAFEAKtZAKmVAAFYAKsTAKrpAKqjAAD-AAFMAAC6AAFEAKzTAKyVAKxnAACOAADqAAFUAAFKALehALBVAK4ZAAFYALATAK7XAAAcAK_fAK-dAAB4AAECAAC4AAFKALdTALOZALNDALMfALHpAABOALJXAAAEALLtAADuAAGaAAC4AAFwALcDALbfALSpAABOALYXALVrAABwALXnAAEmAAEQALadAAB4AAECAAC4AAFUAAFyAL0TALpZALiVAAFYALotALnDALmpAABSAAC6AAFwAADAALzfALuVALtlAABaAABiALyDALxpAABOAABoAAFUAAC4AAFyAOZVAMgBAL5ZAAAIAL7fAAHMAMRhAMIbAMHTAMADAAFwAMCXAAAOAMENAAEyAMGjAAAiAAFOAAFKAMQNAMLXAAAOAMPTAMOjAAAiAAFOAAB6AAC4AMZbAMUDAAFwAMYTAMXnAABUAADqAAFKAMfTAMeNAMdnAABUAADqAAC4AAFKANODAM3bAMkZAADKAMmfAAAUAMuhAMtTAMqpAAAqAMsNAAAsAADmAAFKAM2TAMxNAAAsAM1pAM0rAADSAADWAAC6AAFKAM5NAAAsANHhANGfAM9XAAHKAM_dAAB4ANFZANETANDjAAAiAAASAAFyAAECAAC4ANNTANMfANLpAABOAAC6AAC4AAFyAN0hANhbANcTANbNANUZAADEANWdAABEANYrAAA4ANajAAAiAAFOAABWANgZANfNAADEAABWAAFKANzTANqZANlXAAAEANndAABuANpjAAAiAACSANuXANtfAAHKAAF6ANydANxfAAB4AAF6AAF2AAEOAOCbAOBNAN4ZAADEAOATAN7fAACKAN_pAN-rAABcAADWAAGKAAFKAABWAOYTAOXNAOSZAORrAOIdAABuAOKXAAAEAOQjAOPnAOOtAACiAADyAADqAAAoAAF8AOWrAOVpAABcAABoAAF8AABWAAEOAO1bAO0ZAOdDAADKAOphAOoTAOhNAADEAOjdAABuAOlXAAAEAOnpAAAqAAAYAAAgAOrNAADEAOznAOyBAOvXAAAEAOxjAAB8AAAoAABWAADMAAAeAPVNAPIhAPHZAO6DAAAsAPGTAPFBAO-XAAAEAPAdAABuAPEfAPDnAADOAADMAAEYAAFwAAAgAAAeAPUTAPLDAAAsAPTBAPSZAPRnAPQjAAB8AAAoAADMAAAeAAFwAAAgAACQAfWRAW5JASghAQ5LAPcBAACoAQMbAPnDAPgNAABgAPiTAACWAPkrAAC0APmpAAC2AABcAP3VAPqTAAAgAPsNAACQAPuXAAD0APwZAAAeAPynAADMAP0rAAGgAP2pAAFWAABcAP9TAP6XAAEqAP8NAAFyAAGUAQFNAQApAAC6AQCdAAA8AQElAABkAAAwAQLXAQIpAAGWAQKrAAGgAABcAAGUAQaXAQPVAAD0AQZDAQSNAABgAQUZAAAEAQWpAAC2AQYrAAGgAABcAAFwAQoDAQdNAABgAQjZAQgpAAC2AQirAAGgAABcAQlpAAC2AQnrAAGgAABcAQ4VAQrZAAAeAQtnAADMAQ1fAQwrAACeAQydAAB4AQ0jAAAoAACSAQ3jAAAoAAG2AAFwARrbAREDAQ9NAABgAQ_TAACWARBpAAC2ARDrAAC0AABcAROTARHXAAEqARJNAAFyARNVARMBAAE6AABWAAAcAReNARRlAABkARdVARUBAAGcARWfAAC4ARYtAADAARapAAC6ARcdAAA8AAHAAABaARqBARnVARiXAAAOARklAABkARmjAAFmAAEKARplAABkAABaAABWASXVAR-BARvXAAAOARxZAAAIARzfAAHMAR9NAR2DAABgAR4nAABUAR6lAABkAR8jAAFmAAEKAAEsASODASBNAABgASDpAAC2ASJXASGTAAEqASIrAAGgAABcASNdASMrAAGgAABcAABEASUXASRTAAEqASTrAAGgAAEGASWrAAGgAAEGASfNASaDAABgASeXASdlAABkAABaAAAcAACQATSTAS9VASkBAAE6ASwDASnbAACWASpXAAEqASrNAABgAStZAAFKASvfAAHmAAEsASyLAAAgAS0XAAEqAS8NAS3bAAFyAS5fAAHmAS7ZAAFKAAHeAABWAS_XAAEqATRLATCBAACoATMDATFbAACWATHZAAFKATJfAAHmATLNAABgAAEsATQbATPNAAFyAAGUAAFwAAAcAVabAUdVATmBATXLAACoATZDAAFwATbXAAAOATdNAAGcATfZAAAIAThdAAGSATlpATklAACcAAA0AABeAT2LATpNAACQATrXAAD0ATtDAADiATvZAAAeATxdAAGYAT1pAT0nAADMAADOAABeAUGDAT5ZAADKAT7fAAAUAT9NAABgAUDpAUAXAAAuAUCrAADSAABwAUFdAAACAABeAUcNAUJdAAA8AURXAUMfAAC4AUOZAAAEAUQnAAEQAADOAUbpAUUfAAC4AUalAUXZAAAGAUZtAAGaAADuAAA0AAByAABWAUpDAUgXAAAuAUiNAABgAUkdAAACAUopAUnrAADSAABwAABeAVFLAUsBAACoAU2XAUvZAAAEAUzNAUyjAAEoAAAiAU1nAAEmAADOAVENAU5dAAA8AVDpAU8fAAC4AVAZAU_jAAFOAAAiAVCtAAGaAADuAAByAAGUAVZXAVIZAAAEAVONAVLfAAC4AVNnAAEmAADOAVUpAVTjAVSBAAB2AABWAAAiAVYdAVXnAAEmAADOAABeAAAcAWaVAVnBAVeXAAAOAVgdAAGSAViZAAAIAVmpAVlnAABUAABCAAAqAV7XAVqLAAD0AVsZAAAEAV6pAVzDAVwfAABOAVytAABSAAC-AV1fAAHKAV5rAV4tAACiAAC-AAA4AAAqAWFdAV-ZAABuAWErAWBfAAB4AWDtAACiAAC-AAA4AWZpAWYrAWXlAWODAWLZAAAGAWNnAABAAABCAWQZAAAGAWWNAWTfAACeAWVtAACiAAC-AABEAAA0AAA4AAAqAWsLAWdBAACoAWrDAWqpAWnZAWiXAAAEAWkdAABuAWmlAAAGAAA0AWptAABSAAC-AAAqAAFwAW4NAW3XAWwZAAAEAWyDAABgAW2BAW1jAAB2AAAiAAFwAAAcAACQAanLAW8BAACoAY8bAXnNAXAVAACQAXCDAABgAXEdAAA8AXUhAXTTAXQXAXJrAAA4AXLZAAAEAXNpAAAqAXPlAAA0AAAwAXSpAAAqAAG4AAG-AXeXAXXZAAAEAXdTAXafAAC4AXctAAGaAAHiAAG-AXmTAXlpAXifAAC4AXktAAGaAAHiAAB0AAB-AX_DAXqdAAACAXyhAXxTAXuXAAAuAXwpAAAqAABeAAG-AX-pAX1XAAAuAX3ZAADKAX9TAX6fAAAUAX8tAABSAAHgAAB-AABeAYdVAYOhAYLTAYEXAAD0AYGdAAGYAYIZAAAeAYKpAAAqAABeAYNXAAD0AAB-AYQXAAD0AYSdAAGYAYcpAYbTAYWZAAAeAYatAYZrAACiAABIAAHgAAB-AABeAYnhAYmTAYlXAYirAAA4AYkpAAAqAABcAAGUAAFEAY7XAY0dAYrZAAAEAYzrAYyTAYvfAAB4AYxjAAEoAAFMAAFEAABIAY6pAY5TAY4jAAEoAAFMAAFEAABeAAGUAZkXAY_VAAD0AZXdAZWDAZDZAAAEAZNhAZGpAADCAZINAABgAZMrAZLTAABwAAFyAABcAZTTAZQpAADCAZSNAABgAAC6AZVpAADCAAAqAAFwAZjTAZehAZdDAZcNAABgAABEAAFwAZiNAZhDAABgAAFwAABEAACsAaEhAZ5dAZoZAABuAZwDAZrpAADCAZtNAABgAZvfAAB4AAEsAZ4VAZzfAAB4AZ3TAZ2jAAAiAAG2AAB-AAFwAZ9DAZ8NAABgAABEAaDVAaCTAaBjAAAiAACSAAB-AAAAAamTAaVdAaIZAABuAaUpAaLDAADCAaNfAAB4AaTNAaSVAaRlAAAyAABKAAFwAAEsAADIAalNAaYDAABgAakVAajjAacZAAAeAaipAahrAagtAACiAAHgAABIAAB0AACSAAAAAABEAAB-Ad_VAbiBAardAAGSAbFbAauDAAFwAa6hAa5TAayXAAAOAa0NAAGcAa2ZAAAIAa4pAAAqAABeAAG-Aa8XAAAOAa-NAAGcAbEpAbDTAbClAACcAABKAAB-AABeAbVhAbIXAAAOAbUNAbTTAbMZAAAIAbOfAAHMAbQjAAAiAbSlAACcAAEKAAB-AABEAbhTAbgNAbZXAAAOAbfpAbcDAABgAbelAACcAABKAAB0AABEAACsAckbAb5DAbmdAAACAbwhAbvTAbqrAAA4AbsNAABgAbupAAAqAABcAAG-AbyXAAAuAb4pAb1fAAAUAb3tAABSAAHiAAB0AcThAcOTAcNNAb-dAAA8AcAtAAC-AcKXAcDfAAC4AcFnAAEQAcHlAAA0AcJjAAAiAAEKAcMpAAAqAAHAAABWAcSNAcRdAAA8AAG-AABWAcjNAcWdAAA8AcipAcdXAcafAAC4AcctAAGaAAHiAchTAcgtAAGaAAHiAAB-AAB0AABWAdUhAdNTAdADAc1XAcqZAAAEAcsfAAHKAcuNAABgAcypAcxdAAByAABEAc0jAAAiAAFuAc3NAABgAc_dAc6pAAByAc8ZAABuAc-fAAB4AAEsAABEAdEXAdDrAABwAAEGAdKdAdHZAABuAdJfAAB4AAHeAdMjAAAiAACSAdTdAdSDAdRNAABgAAFyAAEOAACsAdiDAdddAdYpAADCAdcXAdbNAABgAAC6AADIAdhTAdgNAABgAABEAACsAd-TAd9rAdydAdnfAAB4AdpZAABuAdxNAdwXAdvjAdutAACiAAHkAAAoAAHeAABWAd8NAd7pAd2fAACeAd6jAd5tAACiAAHiAAAoAAB0AABEAABIAAEOAe5bAeMDAeDdAAACAeJhAeITAeHXAAAuAAAcAAAgAeLXAAAuAAAcAeahAeZTAeYXAeVdAeSZAAAEAeUlAAA0AABaAeXlAAA0AABaAAAcAAAgAe4XAejdAeeNAAA8AeiBAehjAAB2AAAoAABWAe3pAe2TAe1jAeoBAAB2Ae0NAerfAAC4AezlAeuZAAAEAeyrAextAACiAAHiAABIAABKAABWAAAoAAAgAAB0AAAcAfJhAfINAfHTAe-DAABgAfGBAfFXAfCZAAAEAfElAAA0AABaAAAcAAFwAAAgAACQAfVTAfUNAfNDAABgAfTBAfSXAfRjAAB2AAAoAAAcAAFwAACQAAAgAlMZAfZdAABuAizJAgsBAghLAgENAffDAABWAf1hAfiVAAAIAfkTAAEWAf0fAfnrAACeAfpjAAAoAfrpAACgAftlAAAGAfvXAAAEAfxbAACCAfznAAHQAAFaAABsAf3TAAEWAf5VAAAIAf7XAAAEAf_bAf-fAACCAABsAgDrAgCpAACmAAAqAAA4AgShAgRbAgIDAADKAgKTAAEWAgMVAAAIAgOrAAGIAgQpAAFoAABcAABEAggbAgVXAAAEAgXDAADKAgZTAAEWAgbVAAAIAgfpAgejAAB8AAAiAABeAABEAgjVAAAIAgnNAgmXAAAEAAAcAgrbAgqXAAAEAAAcAABEAhSDAhPNAgwXAAAEAhALAg3hAg0bAADKAg2nAADQAAFaAg5TAAEiAg7bAADKAg_rAg-lAAAGAAA0AAA4AhOfAhDbAAAUAhJhAhGlAAAGAhInAADQAAFaAhLTAAEiAhNlAAAGAAA0AABsAhRbAADKAABEAiIbAhVXAAAEAiBpAhwLAhfhAhaTAAAqAhcNAAC6AheVAAFWAAGUAhvfAhoNAhjVAAAWAhlTAAFyAhnrAACeAABwAhqrAACeAhuTAhtVAAAgAAGUAABwAABsAiAVAh3hAh0TAAAqAh2NAAC6AABWAh_fAh6lAAAGAh-TAh9NAAFyAABWAAA0AABsAAAcAiHVAiGNAiFLAACQAAHAAABeAAG4AiyVAiLXAAAEAiXLAiQhAiPjAAAoAACSAiSTAAAgAiWrAiVlAAAGAAA0AAA4AixNAikhAijjAiifAihnAieTAAAiAigrAACeAAEGAAFaAABsAACSAisTAirfAiqjAiprAACeAAEGAACSAABsAiwrAivlAAAGAAA0AAA4AABEAAFwAj1hAj0TAjRbAi4XAAAEAjEVAi7BAAAIAi9DAADKAi_pAAAqAjDNAjCLAACQAAHAAABeAjGpAAAqAjQLAjJDAADKAjPBAjONAjNfAACCAABsAABeAAG4AAAcAjfVAjUBAAAIAjWXAAAEAjeNAjbDAjanAADOAAFaAjdjAAAiAACSAABEAjzNAjiXAAAEAjyLAjrBAjqfAjnpAACgAjpnAADOAAFaAABsAjxDAjwfAjvnAADOAAFaAABsAAAAAAAcAABEAAG-AkbbAj4XAAAEAkGVAkFfAj8BAAAIAj-DAAAUAkEpAkDnAkCrAACeAABIAADqAAB0AABsAkaLAkZTAkYpAkLDAADKAkXnAkWfAkTBAkQNAACCAkSrAACeAABIAkVrAACeAABIAABsAADqAAB0AAB-AAAcAlLTAlKNAkfXAAAEAlJnAkqBAkjVAAAIAkpLAkopAknrAACmAABIAAB0AAAcAk4DAkzLAkypAkxrAkwlAAAGAABKAABIAAB0Ak3fAk2pAABOAAB0AABsAlALAk_pAk-rAk9lAAAGAABKAABIAAB0AlIVAlHrAlGpAlFtAACiAADyAAB0AABIAAAAAADqAABEAACsApEJAn9LAmaBAl1NAlUVAlTXAAAOAACqAlkhAlXDAABWAljXAlaTAAGmAlcrAAGIAlidAlfjAAAoAlhfAAB4AADkAADwAACqAloTAlnXAAGmAACqAl0XAlvbAlsDAAAuAlujAAB2AAAiAlzpAlytAACkAAC-AAAqAACqAmZdAl4VAAGSAmKhAmHbAl8TAAGkAl-DAAACAmArAAGIAmCnAAHQAmGXAmFfAAB4AADkAACqAmJfAAB4AAC4AmMTAAGoAmWbAmPDAAACAmVXAmSfAAB4AmUjAAB2AAAiAACqAmYfAAB4AAC4AADwAnaNAnZXAmuDAmfbAAAuAmnhAmiVAADGAmkpAAC6AmmlAADsAADoAmpTAAFAAmtdAmspAADCAAAqAADwAnEVAmxbAACQAm7hAm6dAm1pAAAYAm3fAAB4Am5rAAF0AADkAADwAnDdAm-TAAAgAnAfAAB4AnCpAAAYAAAqAADwAnYbAnRhAnITAAFyAnQdAnLjAAASAnNfAAB4AnPlAAC8AADoAADwAnXdAnUTAAFyAnWjAAASAAAiAADwAAFwAACqAn4bAnhDAnefAAAUAngdAAACAABsAn3VAnshAnlTAAAgAnrXAnofAAHKAnqpAAFWAADmAACqAn2XAnvfAAHKAn1dAnyTAAAgAn0nAAEmAADOAABsAACqAAFUAn8dAn7fAAB4AAC4AABEApDVAoCBAoBXAAAOAACqAoiDAoHfAoGXAAHKAACqAodNAocXAoLTAAE8AoThAoSdAoPbAAACAoRlAADsAADoAABsAoVbAAAuAobdAoatAoZpAABSAAAqAAC-AABsAACqAohbAogdAAACAABsAAC4Ao-bAo9dAoyhAopTAooNAAFyAABWAoxNAowXAotfAAB4AovlAAC8AADoAACqAABWAo8XAo1fAAB4Ao7NAo4TAAFyAo6nAAEmAADOAABWAACqAADwApCdApBfAAB4AAF6AADwAAAeAqIhAqHTAqGXApbbApadApTVApMBAAAOApODAAACApQrAAA4ApSlAAA0AADoApVDAAACApXrAAA4ApZlAAA0AADoAADwApvVApeBAAAOApgfAAHKApuNAptdApqLAplpAAAYApnDAADGApprAABwAADkApsrAABwAADkAABsAAC4AqFLAqANAp_dAp0pAAByAp2rAABwAp6BAp5fAAB4AADkAp-DAp9fAAB4AADkAAFwAADwAqEdAqDfAAB4AAC4AABEAAAeAACqAAFKAriTArhXArgdAq3VAqOBAAAOAqQfAAB4AqqNAqZLAqUbAAAKAqYlAqXpAAAYAABoAABKAqprAqolAqhDAqebAAACAqgpAADCAABoAqnbAqmjAqlnAAEmAADqAAAoAAF6AABKAABIAq2bAqtDAAACAq1rAq0lAqzLAqynAAEmAADqAABWAABKAABIAAC4ArfLAq-DAq7bAAACAq9pAADCAABoArSNArRlArQrArJBArEfAAB4ArGjAAB2ArItAACiAADyArPbArMjAAASArOnAAEmAADqAAFwAABIAABKArUfAAB4ArerArdbArclArbBAranAAEmAADqAAFUAABKAAC4AABIAAAeAADwAACqAAFKBIrBA3KDAvlVAsQLArpbAAFwArrNAABWArtRAACoAr_PAr8JAr1hArynAABUAr0fAAHMAAC4Ar3TAAAgAr7pAr6fAABOAAC4AAAqAr-fAAHMAAC4AsDJAsCfAAHMAAC4AsJhAsITAsHfAAHMAAC4AAFyAsPdAsOpAsNfAABOAAC4AAC6AABEAsSbAAFwAuGRAtDJAsWTAAE6As0hAsnPAsaNAABgAscXAAFiAselAABKAsgfAAHMAsijAAFmAsmdAslZAAAIAAFuAAASAsppAAC2AsrNAABgAstjAAFmAszdAswfAAHMAsyZAAAIAAFuAABEAtCpAs7PAs4XAAFiAs6lAAFeAAA0As9fAABOAs_ZAAAIAtBtAABSAAC-AAAqAtlPAtGNAABgAtIXAAFiAtUhAtLZAAAIAtNfAAHMAtTjAtQnAABUAtSTAAAiAAFyAAFuAtkTAtjjAtipAtZfAABOAtblAAFeAtdZAAAIAtfnAABUAthtAABSAADAAAC6AAAoAAFyAt3hAtoNAABgAt2dAttpAtsTAAByAAFyAt1TAtwZAAAIAtyfAAHMAt0jAAAiAAFuAAFyAABEAuDpAt-dAt7XAAG4At9lAAAwAABKAuCTAuBNAABgAABEAACsAuFNAABgAAC6AuIZAAAIAu2JAujPAugNAuXhAuOpAAC6AuQTAAFEAuSnAABUAuUfAAHMAuWjAAFMAAFOAuZTAAFEAufpAucdAABeAuenAABUAADOAAAqAuifAAHMAAC4AuzNAuqhAunpAAC6AupjAAFMAAFOAusTAAFEAuydAuxXAuwpAAG4AAAqAACqAADwAu1fAAHMAAC4AvQhAvPTAu6fAAHMAvONAvFPAvCpAu_dAABeAvBjAAAiAAFOAvEjAAAiAAFOAvNdAvMXAvJpAAByAvLjAAAiAAFOAACqAABsAAC4AAFKAvkTAvbPAvapAvVfAABOAvZNAvYnAABUAADqAAC4AABoAvjpAvefAABOAvidAvhlAAAwAABKAABsAABoAAFKAzfLAxsbAvpRAACoAwtJAwEhAv7PAvuNAABWAvwTAAEOAvypAAGKAv0rAABIAv2nAAHQAv4ZAADKAv6fAAAUAADmAv9NAABWAv_ZAADKAwBpAAGKAwDrAAF8AABcAwWPAwHNAABWAwJTAAEOAwLZAADKAwNfAAAUAwVjAwQlAAEKAwUXAwTnAAEIAADOAAA0AAAiAwYZAADKAwaNAABWAwcTAAEOAwmpAwlXAwgfAAAUAwkdAwjjAACAAAAiAABsAACqAwsdAwrXAwqjAACSAAAiAACqAABeAxDPAwwNAABWAwyfAAAUAw4hAw3TAw2pAAAqAADmAAHmAxCTAxBpAxAnAw9lAAEMAw_ZAADKAABiAADqAAC6AAHmAxVhAxSTAxHZAADKAxJpAAAqAxLNAABWAxRdAxQXAxPlAAA0AADoAACqAABeAxUZAADKAAFKAxXZAADKAxrTAxafAAAUAxqdAxplAxorAxnXAxgjAACSAxiNAABWAxmpAxlnAABAAADqAAC6AACqAABIAABKAABsAAFKAxuNAABWAxwRAACoAymJAyJPAx2hAx1nAAHQAAEQAyCTAyBnAx6XAAB-AyAfAx9dAAESAx_ZAAEWAAECAAC4AAEQAyIpAyHnAyGtAABSAAC-AAEQAAAqAyNhAyMnAAHQAAEQAybTAyQZAAEWAyadAyZfAyYnAyVpAABOAyXXAAGiAACqAAEQAAC4AABEAylpAygZAyffAABOAAC4AykXAyjtAABSAAC-AACqAAAqAzAPAy3hAy2TAy1nAy0fAytpAABOAyvXAAHOAyxZAADOAyzdAAESAAECAAC4AAEQAAFyAy_TAy-nAy9pAy8tAABSAADAAAC6AADqAAFyAzYhAzXTAzMZAzHpAzGnAADOAAEQAzLfAzKnAADOAAEQAAC4AzWdAzPpAAByAzVXAzUfAzTlAAA0AADoAAC4AACqAABEAAFyAzeTAzdpAzctAABSAADAAAC6AAFyA15RA0yJA0DhA0AbAzzPAzmNAABgAzoTAACWAzqZAADKAzsrAABIAzupAAC2AzwdAACaAzylAABKAAAyAz1NAABgAz3pAAC2Az5TAACWAz_lAz8jAAFmAz-rAAC0AABcAABaA0CNAABgAACQA0rbA0WPA0HTAACWA0JZAADKA0LNAABgA0NdAACaA0VpA0QfAAAUA0UjA0TnAAEIAADOAAAiAAByA0YTAACWA0qjA0bZAAB8A0dNAABgA0lpA0kXA0hdAACAA0jnAAEIAADOAAAcA0pdA0olAACYAABaAABeAAAiA0vTA0uNAABgAACQA0xNAABgAACQA1QPA1NbA02NAABgA04ZAADKA1GhA1FTA08dAACaA0-pAAAqA1ArAAA4A1EXA1DlAAA0AAAyAAAYAAAgA1MjA1JrAADgA1LXAAFcAAF0AAAoA1PNAABgAACQA1ghA1fTA1cbA1VpAAAqA1XNAABgA1blA1aXAAA0AAAcAABaA1eNAABgAACQAAAgA10bA1zjA1yXA1ldAACSA1xpA1ofAAAUA1qZAAB8A1wTA1vlA1urAAEEAABIAABKAAAgAAB0AAAcAAAoA14TA13NAABgAACQAAAgA19bA18ZAADKAAAeA3JNA2iJA2VPA2KhA2JZA2EpAAC6A2GTAAEiA2InAADQAADMAAAeA2OTA2NZAAEiAAAeA2UZA2TpA2SrAABcAAA4AAAqAAAeA2hZA2ahA2ZnAADQAADMA2cTAAEiA2gXA2fjAAB8AAAiAAAcAAAeA22hA2vPA2uZA2tTA2qpA2pfAABOAAEeA2snAADOAADMAAAgAAAeA21TA20ZA2znAADOAADMAAAeAAAgA3ITA3BPA3AZA2_nA2-pA29fAABOAAEeAAFWAADMAAAeA3HZA3GnA3FjAAB8AAAoAADMAAAeAAAgAACQBCMPA6XRA3OLAACoA5GJA4HhA3cTA3TXAAB-A3bbA3WdAACsA3YVAAE6A3aNAAFyAADGAAAuA36XA3fnAADqA3hZAACqA31dA3kfAABsA3sNA3npAABeA3pbAABEA3rlAABKAAHaA3uVAAFiA30bA3xpAAB0A3zlAABKAAHaAAAWA35bA34pAADIAADCAAACA4CNA4BbA3-dAABEA4ApAAC6AADCAAAuA4GVA4FjAAFmAAE-AADGA4RTA4KVAAE6A4MXAAB-A4QNA4PbAAFyAAAuAADGA45bA4cVA4VXAAFiA4XNAAGcA4ZZAAAIA4bnAABUAADOA4yNA4fdAABEA4xpA4oXA4jZAACqA4lfAAC4A4njAAFcAAAiA4qfAAC4A4uZA4tjAAB8AAAiA4wrAABcAABwAAByA44XA41ZAACqA43nAAFaAADOAADGA5FXA48VAAFiA5EdA4_ZAACqA5DNA5CpAABeAAAqAACQAAACAAAuA5YVA5JXAAFiA5XbA5MNAAGcA5UhA5TTA5QZAAAIA5SjAAAiAAE-AAFAA5WlAAFeAADsAAAuA6ANA5rbA5cdAABEA5ihA5hTA5gpAAAqAADCAAAgA5qTA5lfAAC4A5pjA5onAAEIAAHSAAAoAAAgA55hA54dA53XA5wZAACqA5ypAABeA52TA51rAABwAADSAAAgAAAuAAACA5_TA5-pA59rAABcAADSAAFWAAAgA6WXA6VbA6ShA6RTA6GZAACqA6OdA6JrAAA4A6LlAAA0A6NpAAAqAAA2A6QpAAAqAADCAAAgA6UjAAFcAAAoAACQAADGA-vJA8YLA7VhA7EbA6nTA6eVAAAgA6gdAACsA6iXAAB-A6kNAAFyA6mZAAEWAAFgA6vNA6qVAACQA6spAAC6A6udAABEAADCA6xnAAHQA63VA60fAAHMA62pAAFWAADmA69pA66ZAAFoA68XAADIAAFgA7DfA7ArAABIA7CdAAESAADCAADmA7UXA7HnAAD2A7JVAAAcA7TdA7SNA7NpAABeA7PTAAB-A7RrAABIAADSAAEQAAACAAAuA7lTA7YVAAAgA7ibA7bNAAFyA7dXAAB-A7fdAACsA7hZAAEWAAFgA7kXAAB-AAAuA8LbA76NA7pVAACQA7rdAABEA75pA7ufAACCA74jA71XA7yZAAB8A70nAAEIAADOA73lAAEKAAA0AAAiAAByA8AVA79XAAAcA7_ZAAAIAAFgA8GXA8DnAAHOA8FZAAFkAADOA8KZA8JjAAB8AAAiAAFgA8XXA8OVAAAcA8WpA8TNA8SdAABeAAACA8VnAAHOAAEQAAAqAAAuA9wVA9PdA8cTAAG-A86hA8tNA8gpAABeA8ibAABEA8sXA8lfAAE2A8nnAABUA8pZAAAIA8rlAABKAAHaAAAuA83XA8wfAAE2A8ytAAE4A82bA81pAAB0AADmAAC4A85ZAAAIAAFgA9GbA89ZAAAIA8_NAABEA9FXA9CfAAE2A9EnAABUAADOAAFgA9OXA9JfAAE2A9LZAAAIA9NtAAE4AAC-AAAuA9vbA9ihA9ZTA9UXAAB-A9WNAAFyA9YjAAAiAAE-A9hpA9cNAAC6A9eXAADIA9gZAAAIAAFgAADCA9kZAAAIA9qTA9nNAAFyA9pXAAB-AAFgA9upA9tnAABUAADOAAByAAACA-SbA-HhA96TA91dAACsA93XAAB-A95NAAFyAADGA-ANA99dAABEA9_pAAC6AADCA-GXA-DpAADIA-FnAAD2AADMAADGA-NTA-KNAAFyA-MXAAB-AADGA-RZA-QjAAB8AAAiAAAeA-uNA-hhA-gdA-XpAABeA-fZA-aTAAG-A-enA-dXAAD2AAAuAADMAAAeAAACA-lTA-kdAAG-AAACA-tdA-sZA-rrA-qpAABcAAAqAAA4AAAeAAACAACQBAbLA_gNA_FbA-0VAACQA-2fAACCA_ETA-9hA-6pAAAqA-8dAABEAADCA_DnA_AjAAEIA_CtAACEAADyAADqAAHmA_fXA_IVAAAcA_YhA_VTA_OpA_NdAABeAAACA_QnAAHOA_UdA_TrAABwAADSAAACA_XnAAHOAAGqA_cTA_bnAAHOAADqA_enAAHOAADqAAAuBAKhBADTA_8bA_xXA_mVAAAcA_onAAHOA_qpAAAqA_wfA_trAAA4A_vdAAESAADCAADmA_7ZA_0VAAAIA_2pAAAqA_6fA_5dAAESAADCAADmAAFgBACXA__VAAAcBABnAAHOAAEQAAAuBAJXBAGVAAAcBAInAAHOAAGqAAFABAUbBATnBAOXAAHOBASTBARlAAEMAADsAAFAAADqBAaTBAZlBAYnAAEMAADqAADsAAFyBBVVBBEhBBBTBAybBAhZAAAIBAvdBAsXBAlpAAAqBAnfAAE2BApnAABCBArlAAA0AAHaBAuNAABEAAFgBAxjAAAiAAFOBA0ZAAAIBBAXBA_dBA4fAAE2BA-NBA7pAABeBA9jAAAiAAFOAAC4AAACAAAuBBDZAAAIAAFKBBGZAAAIBBUTBBLNBBKnAABUAADqBBPbBBOnAABUAADqBBTXBBSfAAHMAAC4AAAuAAFKBB3NBBohBBnTBBgbBBbdAABEBBfZBBenAADOAADMAAAeBBmZBBldBBknAADOAADMAAACAAAeAAAgBB2TBB1nBBwbBBvZBBujAAB8AAAoAAAeBB0ZBBzjAAB8AAAoAAAeAADMAAAgBCLbBCEhBCDTBCCXBB9pAAAqBCBZBCAnAADOAADMAAAeAADGAAAgBCKTBCJnBCIjAAEIAAAoAADMAAAgAACQBGEbBGDNBDARBCRLAACoBCvJBCihBCVTAAFyBCXVAAGcBChlBCatAADABCcnAACyBCepAAC6BCgdAAC8AADCAABaBCkVAAGcBCmTAAFyBCujBCtXBCqZAAB8BCsnAAEIAADOAAAcAAAiBCxVAAGcBC5hBC4TBC3lBC2XAAA0AAAcAABaAAAgBC_TBC-jBC9nAAEIAAHSAAAoAAAgBEoLBDlJBDEVAACQBDYhBDHTAAFyBDJfAACCBDXdBDMjAAAoBDOtAACEBDQlAAC8BDWZBDTpAAC6BDVnAAHQAAHaAADoAABsBDaTAAFyBDeZBDdjAAB8AAAiBDkXBDjdBDijAAASAAAiAADwAACqBEHhBECTBDpVAACQBD5ZBDstAACEBDufAACCBD4dBD1XBDyjAAASBD0rAAA4AADkBD3nAADOAAFaAABsBEBdBEAXBD9pAAAqBD_lAAA0AADoAACqAADwBEEVAACQBEGfAACCAAHmBEVZBEKVAAAIBEMfAACCBEUTBETnBESrBERtAACEAADyAABIAADqAAHmBEndBEmXBEZVAAAKBElTBEklBEdfAACCBEjrBEgjAAASBEitAACEAADyAABIAABKAAFKAACqAADwBFQJBE9VBEsZAAAIBE8dBEzhBEwTAAFyBEylAAC8AADoBE7XBE2fAAE2BE4nAABUBE6TAAFyAADOAACqAADwBFPZBFKhBFBTAAFyBFJlBFEdAAC8BFIXBFHpAAC6AADCAAAcAABaBFMjAAB8BFOTAAFyAAAiAAAeBFmhBFhTBFcVBFVZAAAIBFbdBFaXBFZlAAA0AADoAACqAADwBFgZBFfnAADOAADMAAAeBFlVBFkZAAAIAAFKAAAgBF6VBFpZAAAIBF5dBF4XBF3lBFufAAE2BF2TBF1rBF0jBFznAABUAADqAAAoAABIAAFKAABKAACqAADwBGCTBGBnBGAZBF_jAAB8AAAoAAAeAADMAAAgAAAsBHQRBGjJBGILAACoBGiVBGLTAAE6BGXhBGWNBGPnAABUBGRfAAHMBGTZAAAIBGVjAAFmAAHYAAAsBGhdBGgXBGbfAAE2BGdZAAAIBGftAAE4AAC-AAAuAAACAADcBG3hBG2TBGzVBGydBGpLAACoBGxXBGsfAAE2BGuZAAAIBGwjAAAiAAHYAAAuAAACBG1LAACoAADcAAAmBHPTBG6LAACoBHOVBHNNBHMdBHLXBHAfAAE2BHKjBHDnAABUBHFZAAAIBHJrBHItAAE4AAHUAABIAAAoAAAuAAACAAAsAADcAAAmBH6JBHVVBHUfAAHMAADYBH5LBH4NBHrhBHqZBHbnAAHQBHpfBHepAACgBHoXBHhTAAEWBHndBHkjAAAoBHmrAAGCAADSAAACAAAuAADYAAHWBHvTBHuZAAEWAAHWBH3ZBH2dBH1rBH0jAAB8AAAiAAA4AAACAAHWAAAsAADcBIWhBIVTBIGVBH_ZAAAIBIFdBIEXBIDfAAE2AADYAAAuAAACBIULBITNBISZBIRXBIQdBINpAAByBIPrAABwAADSAAACAAAuAAHWAAAsAADcAAAmBIqTBIpNBIgVBIfdBIeXBIdfAAE2AADYAAAuAAACBIoLBInZBImtBIlpAACkAAAkAADaAAHWAADcAAAsAAAmBcxDBQCRBM5JBKohBKBPBJCbBIzTAACWBI1NAABgBI3ZAADKBI5rAABIBI7pAAC2BJBLBI-VAADiBJAdAACaAAGSAACmBJYZBJFTAAFKBJHNAABgBJJlAABKBJXVBJMLAAAeBJOXAACqBJQdAADwBJWjBJTpAAC2BJVrAABIAACmAAASAACcBJwVBJbnAADqBJdpAAC2BJjTBJgXAAB-BJijAAAiAAB2BJlrAABIBJtLBJolAABKBJqXAAAcBJsjAAAoAAB2BJvNAABgAACmBJyNAABgBKAdBJ1pAAB0BJ_LBJ-XBJ5TAAB-BJ7nAADqBJ9lAABKAACcAAAOAACQAAGSBKRbBKETAACWBKGNAABgBKQLBKJVAADiBKLpAAC2BKNZAADKBKPfAAAUAAE0AACGBKTNAABgBKnVBKmLBKXTAAAgBKZnAADMBKbpAAC2BKdZAAAeBKldBKiXBKhrAAF0AABcBKkjAAAoAAB2AABEAACGAAEyBLKTBLBPBKsZAAFKBKubAACWBK8VBKxfAAHmBKzLAAAgBK1NAABgBK7jBK4pAAHGBK6rAAHEAACmAAFuBK-fAAHmBLAdAAG-AAD4BLFVBLELAAAgAACGBLHNAABgBLJbAACWAAEyBL-bBLNNAABgBLhPBLQZAADKBLeVBLTLAADiBLVrAADgBLdXBLcpBLZfAAAUBLbnAAFaAADOAACmAABwBLgdAACaAAGSBLlVBLkLAADiAACGBLzpBLyXBLpZAADKBLrfAAAUBLxdBLwlBLvtAABSAADuAACcAAD4AAAOBL9dBL8XBL3ZAAAQBL7LBL6fAAAUAAE0AACGAAAOAABeBMmVBMbPBMOZBMDLAAAeBMFXAACqBMNpBMMrBMJNAABcBMLlAAA6AAA0AAA4AAAqBMapBMRNAABgBMVXBMUtAABSAAC-BMZrBMYtAABSAAC-AAA4AAAqBMlpBMkLBMfNAABgBMhZAAAeBMjtAABSAAC-AACGAAAqBMoNAABgBM4PBM3XBMsZAACqBM2dBMvfAABsBM1LBM0tBMznAAFaAADOAAC-AAAWAAGSAAAOAAEyBOxPBM8NAABgBN2LBNXVBNAbAADiBNCZAAAeBNKhBNFXAAAcBNJjBNITAAAiAAFyAAB2BNWTBNNXAAAcBNPlAABaBNVpBNSfAABOBNUtAABSAADAAAC6AAFyBNdbBNaZAADKBNcdAACaAAGSBNnhBNmXBNhZAACqBNlTBNklAAA0AACcAAFyAAAOBN1TBN0dBNrZAADwBNzpBNufAABOBNyXBNxtAABSAADAAAAOAAC6AAGSAAFyBOMbBODhBOATBN7dAACaBN9rAAA4BN_pAAAqAACmBOCdAACaAAGoBOFdAACaBOLpBOKVBOJrAADgAAGIAAGSAAC6BOghBOfVBOeTBObXBOSZAACqBOYpBOVfAABOBOXjAAAiAAFuBOarAABwAACmBOdjAAAiAAB2AAFyAACQBOwTBOvVBOupBOtlBOmZAADoBOofAABOBOsjBOrtAABSAADAAAAoAAGGAAC6AACQAAFyBQBLBPWVBO1NAABgBO3bAADiBPPhBPOTBO7ZAAAeBPDpBPAXBO_dAAByAABEBPCdAAByAABEBPJXBPIdBPHrAABwAABcAABEBPNdBPMjAAAiAAB2AABEAAFyBPVTBPUpBPTtAABSAADAAAC6AAFyBPqhBPpTBPmbBPbZAADKBPdpAAAqBPfNAABgBPldBPkXBPjlAAA0AACcAAAOAABeBPoNAABgAAEyAAFSBQATBPtNAABgBP_pBP-bBPxZAADKBPzfAAAUBP9dBP8XBP7lBP6nBP5rAABAAABIAAEuAABKAAAOAAD4AAEyAAC6AAFSAACGBY2PBU1JBSENBRBLBQkVBQZhBQKbAACQBQMpAAC6BQOTAAAgBQQnAABYBQSZAAAaBQUlAABKBQWXAAAcBQYjAAAoAAB2BQbTAAAgBQdbAACQBQjpBQglAABaBQiXAAAcAAA0AAAqBQyhBQxdBQobAABEBQqpAABeBQwXBQtTAAB-BQvlAABKAACcAAAOAAGSBQ2TBQ1dAAG-AAGSBQ8bBQ5ZAADKBQ7dAABEAAGSBRApBQ_dAABeAAGSAAAqBRrZBRghBRFTAAEiBRHXAAD8BRVdBRKpAABeBRMbAABEBRUVBRPfAAEcBRRlAABKBRTnAADQAAGuAAAOBRfVBRYpAAC6BRabAADKBRclAABKBRenAADQAAGuAAAOBRiTAAEiBRkbAADKBRmXAAD8BRqpBRprAABcAAA4AAAqBSDdBR6hBRvpAABeBRxbAABEBR5XBR0TAAB-BR4VBR3lAABKAAGwAAAeAAGMBR8TAAG-BSCXBR_bAABEBSBpAABeAAAqAAGMAAGQBTULBSrhBSYVBSJTAAAgBSLXAAAcBSRbBSOpAAFWBSQjAAAoAAB2BSTlAABKBSXfBSWjAAAoAAB2AAC4BSkbBSdTBScdAACsAAGSBSjXBSgpAADIBSilAABKAACcAAAOBSqXBSnTAAB-BSplAABKAACcAAAOBS1TBSuVAAAgBSybBSxdAACsAAGSBS0XAAB-AAAOBTJbBS8VBS5XAAAcBS7lAABaAAA0BTIXBS_ZAADKBTBfAAAUBTHdBTGlBTFjAAEKAAAiAACcAAD4AAAOBTPVBTOpBTNtAABSAAC-AAAqBTTpBTStAABSAAC-AAAqBUoVBUFZBTYbAADKBTyhBThTBTcXAAB-BTedAAG-BTgjAAAiAAASBTlpBTktAABSAAGaBTrXBTqfBTptAAHgAAGaAAC4BTxfBTwjBTvrAABIAACmAAB2AAC4BUATBT_fBT2XAAB-BT4rAAHCBT6dAAG6BT-jBT9pAABOAACmAAASAAC4BUEpBUDtAABSAAC-AAAqBUnXBUShBUJTAAB-BUNpBUMdAAB0AAGQBURfBUQlAABKAAGwAADmBUUTAAB-BUibBUdpBUYfAAAUBUcdBUbtAABSAADuAAGOBUhdBUgfAAAUAADmAAByBUmpBUltAABSAAC-AAAqAAGMBU0bBUzdBUwhBUtTAACsBUvZAADKAAAeBUyZAADKAAAeAAGSAACQBWrLBVuNBVTVBU6ZAAAaBVOhBVNTBU-bAACQBVIpBVBdAABeBVDlAABaBVFXAAAcBVHjAAAiAAB2BVKXAAAcBVMjAAAiAAB2AAFKBVSTBVRlAABaAABiAAFKBVXZBVWXAAD8AAAOBVtTBVkhBVjdBVcpAABeBVebAABEBViXBVhlAAA0AACcAAAOAAGSBVsdBVnpAABeBVrlBVqbAABEAABoAABiAAGSAAFKBWWbBWFhBV-TBVzpAAAqBV5VBV2XAAAcBV4jAAAiAAB2BV9XBV8lAAA0AACcAAAOBWCVBWBfAAAUAAHmBWEfAAAUAAHmBWHZAADKBWVTBWUlBWTpBWMVAABaBWOfAAAUBWSdBWRtAABSAADyAAD4AAC6AABiAAFKBWkhBWjTBWeVBWbXAAAcBWdjAAAiAAB2BWiXBWhlAAA0AACcAAAOAAFyBWqTBWptBWopAABSAAC6AADAAAFyBX1hBXqTBXNZBWwbAADKBW-NBWzXAAD8BW9VBW6pBW3dAABeBW5fAABOAAGOBW8jAAAiAAB2AAAOBXMVBXDpBXCtAABSAAGaBXJXBXIfBXHrAABwAACmAAC4BXLjAAAiAAB2AACQBXpVBXYbBXXdBXSpAAAqBXWXBXVlAAA0AAGwAAGMAAGQBXoXBXhNBXgdBXdpAABeBXfjAAAiAAFOAAGQBXnfBXkpAABOBXmjAAAiAAFOAAC4AAGMAAAeBX0ZBXxNBXwdBXvXAAD8AAGmAAGoBXzbAADKAAFyAAFKBYbZBX4bAADKBYSNBYJTBYCVBX_pBX-rAABcAAGIBYBlAAEaAAGGBYInBYHpBYGrAABcAAGIAAFWAADMBYRdBYQVBYPrBYOpAABcAAAqAAA4AAAgAAGkBYaVBYZTBYYpBYXtAABSAADAAAC6AAFyAACQBY1TBY0VBYrpBYqlBYhfAABOBYprBYkNAABcBYojBYntAABSAADyAAAoAADWAABiBYzNBYydBYxlBYwbAABEAABoAABiAAGEAAC6AAAeAAFKBaqZBZjJBZiLBZNNBY8VAAAaBY-bAADKBZChBZBnAADQAAFQBZETAAEiBZMXBZLpBZKdBZJjAAD6AAAiAAGSAAAqAAAOBZPbAADKBZhVBZahBZZfBZUTAAAgBZWpAABOBZYrAAEkAABcAAC4BZcTAAAgBZgpBZffAABOAAC4AAAqAAEyAACGBaPhBaGTBZnbAADKBZ9VBZsNBZrLAAAaAACGBZwpBZvfAABOAAC4BZ8fBZ1XBZ0rAABwAABcBZ7LBZ6dBZ5jAAAiAAB2AABEAACGAAC4BaFLBaENBaDXBaClAAA0AACcAAAOAAEyAACGBaOVBaNLBaKNAAAaBaMbAADKAAFyAACGAAFSBapLBaSbAADKBaiTBadNBaWVAAAaBacnBabdBaajAAD6AAFGAAGSAADqBahpBagtAABSAADAAAC6BaodBanVBamNAAAaAAFyAAFSAACsAACGBcwLBbrJBbqVBbHNBa8hBaxbAACQBaznAABYBa7XBa2pAAC6Ba4TAAAgBa6jAAAoAAFIAACqBa-TAAAgBbAbAACQBbGXBbFpBbEdAAAYAADwAAAqAACqBbZfBbKpAABOBbYdBbThBbSXBbPTAAAgBbRjAAAoAAFIAACqBbVTAAAgBbXbAAAUAAAqAABeBbpbBbehBbdpAAFWAADmBbopBbhTAAAgBbnXBbmdBbltAABSAADuAABsAACqAADmAAC4AAFCBcRhBcQTBcPVBb6bBb5XBb4dBbzNAAAKBb1pAAAqBb3rAAA4AABcAADwAACqBcENBcDXBcCdBb_pAAAYBcBjAAAiAAFIAADwAACqBcOXBcNdBcIpAAByBcMfBcLjAAAiAAFIAAC4AABEAACqAAFCAAFKBcvTBcuVBcfNBcelBcddBccXBcZbAAAKBcbpAAAYAABoAACqAADwAABKBctpBcifAABOBcsdBcrlBcqXBcprBcotAABSAADyAABIAACqAABKAABsAAC6AAFCAAFKAACGBjJbBgeVBd5LBc2NAACQBd4PBdbJBdMhBc7TAAAgBdHRBc-XAAAcBdAlAABKBdCnAADMBdEfAAEeBdGpAAFWAAHaBdJXAAAcBdLjAAAoAAB2BdOTAAAgBdWRBdRZAAAeBdTXAAAcBdVlAABaAAA0BdYXAAAcBdalAABaAAA0BdpRBdeXAAAcBdmhBdlTBdiZAAAeBdkjAAAiAAB2AAFABdolAABaAADsBd1hBdyTBdtXAAAcBdvpAAAqBdxjAAAiAAB2Bd0XAAAcAAFABd3lAABaAADsAAAsBfNJBfMPBehRBeMhBeFTBeAdAACsBeCXAAB-BeENAAFyAABWBeLNBeIdAABEBeKpAAC6AADCAABWBeQTBePNAAFyAABWBegNBeTdAABEBefpBeaXBeXZAACqBeZnAAEQAADOBecfAAC4BeerAABcAABwAAByAABWBendBekTAACsBemNAABEAABWBe5XBeuhBerTAAB-BetpAADIAADCBe4ZBe3NBeyTAAB-Be2pBe1fAAEsAAGOAAByAABWAAGQBfLZBfChBfBNBe-TAAFyBfApAAC6AADCAABWBfKpBfJNBfGTAAFyBfIrAABcAABwAABWAADCAAGMAACGBf1hBfkTBfjNBfYRBfXPBfUdAABEBfWpAAAqAADCAACGBfcdBfbPAABEAACGBfiZBfhPBfgpAAAqAADCAACGAAGQAABWBfsRBfrPBfqNBfpdAABEAAGoAABWAACGBf0PBfzXBfydBfxNAABEAABWAAGoAAGmAACGBgdPBgSRBgRNBf6dAABEBgQpBgHXBf-fAAC4BgAnAAEQBgCZAACqBgGTBgFrAABcAAGIAADOBgPTBgKfAAC4BgOjBgNrAABcAAGIAAAoAAGmAADCAABWBgcNBgVdAABEBgbpBgaZBgZrAABcAAGIAAGQAADCAABWAACGBhyPBhxdBhSJBg9hBgkTAACsBgyRBgnNAABEBgxXBgqnAADqBgsZAACqBgupAAB0BgwfAABsAABMAAAOBg0NAABEBg8LBg7XBg4pAAB0Bg6lAABKAACcAAAOAABWBg_TAACsBhBNAABEBhRXBhIRBhFZAACqBhHnAAFaAADOBhQLBhPZBhOlBhNjAAEKAAAiAACcAAFUAABWAAAOBhUNAABEBhchBhbTBhaXBhZlAAA0AACcAAAOAAFEBhwLBhpRBhoXBhhZAACqBhnlBhmTBhljAAEKAAFMAAFEAACcAAAOBhvTBhulBhtjAAEKAAFMAACcAAFEAABWAAGSBikJBiLRBiKNBh_hBh4TAAFyBh6pAAC6Bh-dBh9lAAC8AACcAADCBiBTAAFyBiJXBiIdBiHLBiGjAAASAAAiAACGAAGSAAAOAAAsBijLBiiNBihdBiYhBiRTAAFyBiXXBiUjAAASBiWlAAC8AACcAAAOBigXBibjAAASBifZBieTAAFyAAAiAAFCAAAOAAGSAAAsAACGBiuhBitTBisXBirdBiqlAAA0AACcAAGSAAAOAAFSBjILBi5RBi4NBi3dBi2XBi1jAAASAAFGAAAOAAGSAAAsBjHTBjGnBjFZBjENBjDdBjCjBjBXAAASAAAOAAFGAAGSAAAsAAFCAADqAAFSAACGBmVVBkqLBjPPBjOXAAAcAAAuBj7JBjqRBjdhBjUTAAAgBjWnAADMBjcdBjbXBjarAAF0AADSAAAuAAACBjfTAAAgBjpdBjoXBjjZAAAeBjnpBjmNAAAYAAAsAAAqAAAuAAACBj6dBj5NBj4XBjzhBjwpAAAYBjyrAAF0AADSBj1TAAAgBj3pAAAYAAAqAAAuAAAsAAACBkXhBkKRBkJTBkIdBkHXBkCZAAAeBkEpAAByBkGrAABwAADSAAAuAAACAAAmBkWTBkVdBkUXBkTNBkQpAAAYBkSrAABwAADSAAAsAAAuAAACAAAmBkhRBkgdBkfNBkeXBkdpAAAYAAAkAAAuAAAsAAACBkpdBkoNBknXBkmpAAAYAAAkAAAuAAAsAAACBloJBlPRBlOPBk7hBk6dBkxTAAG-Bk5XBk0ZAACqBk2nAADqBk4rAABIAADSAAAuAAACBk_TBk-XAAB-AAAuBlNdBlMXBlDZAACqBlLrBlGfAABsBlKNBlJpAABcAAAqAABWAAA4AAAuAAACAACGBlnPBlmdBllXBlchBlVTAAB-BlbNBlYpAABeBlarAABIAADSAABWBleTAAB-BlkNBljrBlipAABcAAAqAAA4AABWAAAuAAACAACGBl-hBl9TBl8XBl7PBl0RBlzdBlwZAACqBlyrAABwAADSAAACBl6dBl5NBl4rAABwAADSAABWAAACAACGAAAuAAEOBmUPBmJRBmITBmHNBmGrBmFpAABcAAGKAADSAABWAAEOBmTTBmSNBmRdBmQrBmPpAABcAAGKAADSAAACAABWAAEOAACGAAFwChKFCEDBBv-DBpnbBmcVAAFwBoILBnLJBm2hBmhPAACGBmtRBmkTAAEOBmmNAABWBmodAAACBmqrAADSBmspAAGKAABcBmvTAAEOBmxNAABWBmzrAADSBm1pAAGKAABcBm4TAAEOBm6XAAAuBm8PAACGBnERBm_dAAACBnBNAABWBnDrAADSAABwBnGdAAACBnKZBnJrAADSAABwAACqBnlRBnOPAACGBnQdAAACBnSXAAAuBnchBnbTBnWNAABWBnYrAAA4BnapAAAqAABcAAB-BnkTBnfNAABWBnjpBnirAADSAABIAABeAAB-BnnPAACGBn7hBn4TBnrdAAACBntXAAAuBn3ZBnwrAAA4Bn2fBnzNAABWBn1pAAAqAABcAABsAACqBn6XAAAuAAB-Bn9dAAACBoHTBoAXAAAuBoGZBoFnBoErAADSAABIAADqAACqAAG-BpkPBo5JBoehBoVRBoOdAAACBoQNAAAsBoSXAAAuBoUpAAAkAAAYBoXdAAACBoZNAAAsBobXAAAuBodpAAAkAAAYBosRBohTAAAmBojdAAACBolXAAAuBonNAAAsBorpBoqrAADSAABwAAAYBouTAAAmBowdAAACBoyXAAAuBo4ZBo3pBo2rAADSAABwAAByAAAeBpLRBo8dAAACBo-NAAAsBpAXAAAuBpGhBpFTBpEpAAAqAAAYAAAgBpKpBpJrAADSAAF0AAAYBpZhBpYTBpPdAAACBpRXAAAuBpXZBpUpAAAqBpWNAAAsAAAYAAAeAAAgBpjTBpinBpddAAACBpfXAAAuBphrAADSAAF0AADMAAAgBpmXAAAuAAAcBsTVBrAPBqPJBqGhBptLAACGBp9RBpwTAAFSBpynAADqBp0ZAAFCBp2NAAAsBp4dAAGSBp6jAAFGBp8XAAAOAAASBp_NAAAsBqBdAAGSBqDXAAAOBqFjAAFGAAASBqITAAFSBqKXAAAOBqMdAAGSBqOlAACcAAA0BqpRBqSLAACGBqUNAAAsBqWdAAGSBqghBqZXAAAOBqfjBqcZAAFCBqeTAAAiAAFyAAASBqoTBqjXAAAOBqnjBqmlAACcAAC8AAASAAFyBqrNAAAsBq3hBq2TBqvXAAAOBqxdAAGSBqzLAACGBq1jAAAiAAASAAFyBq_TBq-pBq7dAADCBq9lAACcAAC8AAC6AAFyBrCdAAGSBriJBrhNBrahBrHLAABWBrPRBrKTAAFEBrMlAACcBrOjAAFMAAEKBrRXAAAOBrZZBrUlAACcBrWTAAFEBrYjAAFMAAEKAACqBrcTAAFEBreXAAAOBrglAACcAAA0AABEBr4hBr3TBr2NBrnXAAAOBrxRBrqLAABWBrsZAAFUBrulAACcBrwjAAAiAAEKBr1ZBr0nAADOAAFaAACqAABEAACsBsSTBsFRBsENBr9LAABWBr_XAAAOBsDpBsClAACcAABKAAB0AABEBsRNBsIXAAAOBsQnBsPZBsOpBsNfAABMAABsAAB0AACqAADqAABEAACsBu5LBtmJBs_hBsYPAACGBskRBsbNAABWBsjdBsepAADCBsgZAAGQBsirAAGIAABcAABEBsmNAABWBs-dBsppAADCBszXBssTAAGmBsyfBsvjAAAoBsxrAAGIAABcAAC4Bs9fBs8nBs7ZBs4TAADOBs6rAAGIAABcAACqAAEQAAC4AABEBtRTBtKRBtDPAACGBtFXAAGmBtHdAAGoBtJNAABWAABEBtMPAACGBtONAABWBtQdAAGoAABEBtTNAABWBtfRBtcdBtXZAAGQBtZPAACGBtbpAADCAAAqBtePAACGAABEBthPAACGBtldBtkpAADCAAAqAABEBtoPAACGBuURBuPdBt-XBttZAAGMBt3hBtwpAADCBtyNAABWBt2TBt1rAABwAABcAAFyBt5NAABWBt9TBt8pAADCAAC6AAFyBuKhBuBZAAGQBuDNAABWBuJTBuGpAAByBuIfAAGOAAEsAAB-BuOTBuNpAADCAADIAAB-BuTTBuSNAABWAABEAACsBuqhBunTBuYNAABWBumdBubpAAByBuhXBugfBufrAABwAABcAAC4BulZBuknAADOAAEQAACqAABEBupNAABWAAFyBuyTButNAABWBuxdBuwpAADCAAC6AABEBu4dBu3XBu2NAABWAAFyAAB-AACsBv9NBu8PAAAsBvaJBvNRBvChBvBlAADsAABaBvGTBvFXAAFAAAAcBvMXBvLpBvKjAAB2AAAiAAAqAAAcBvZXBvShBvRlAADsAABaBvUTAAFABvYZBvXjAAB2AAAiAAAeAAAcBvqhBvpTBviRBvhXBvglAAA0AABaAAAcBvoZBvnXBvmlAAA0AABaAAAcAAAeAAAgBv8TBvxRBvwXBvvjAAB2AAAoAAAcBv7XBv6lBv5nBv4fBv3pAAHaAAFWAAEeAADMAABKAAAcAAAgAACQB8uRBz7PByIZBwDLAACGBxJJBwkhBwHTAAFKBwJVAAFCBwZNBwMpAAC6BwYfBwPdAABsBwRlAABKBwTXAACqBwVrAABIBwXtAADyAABSAABOBwblAABKBwddAADwBwfXAACqBwjbBwipAABoAAAYAAAKBwmTAAFKBwoVAAFCBw-bBw1NBwsXAACqBwudAABEBw0pBwxfAAC4BwzjAAFIAAAiAAByBw3XAACqBw5dAADwBw9pBw8jAAFIAAAiAAAYBxAXAACqBxCdAADwBxINBxHpBxGrAABcAAA4AAAqAAAKBxLVAAFCBxvNBxefBxPbAAC4BxbhBxSpAADmBxaTBxVXAACqBxXdAABsBxZtAADuAABSAAAgBxdpAADmAAFWBxupBxhdAABeBxnhBxmTBxlbAAAqAAAUAAAgBxpXAACqBxtTBxsjAAFIAAAoAAAgAABOBx7hBx6TBx5bBx0XAACqBx2pAAAqBx4dAADwAAAYAACQAAAgByHbByGnBx_XAACqByFpByETByDjAAFIAAAoAAAgAAC6AABYAACQBzQJBylhByMLAACGBykbByVTByQdAACsBySVAAFSByUNAAFyAAAaBybNByYpAAC6ByatAADAAABSByjVByenAADqBygdAAGSByijAAFGAAD6AAAaAADKByvTByoVAAFSByqLAACGByuNBytbAAFyAADKAAAaBzPbBy6VByzLAACGBy1NAAEyBy3XAAAOBy5lAACcAAA0BzMNBzJpBy-fAAC4BzGXBzBLAACGBzDdAABEBzFjAAB2AAAiBzIrAABcAABwBzLfAAC4AABOBzOLAACGAAAaAADKBzSLAACGBzoNBznbBzWVAAEyBzehBzdTBzapAAAqBzcfAAC4AABOAAAgBzgfAAC4BzmTBzlpBzkrAABcAAEkAABOAAAgAADKBz6VBz5bBz2hBz1TBzuXAAAOBzwpAAAqBzydAAGSBz0jAAAiAAD6AAEiBz4nAAFQAADQAADKAAAaB39JB2ILB0_hB0aZB0BTAAFKB0DVAAAeB0NpB0GNAAC6B0IdAAGEB0KlAABiB0MbAABoAABEB0PlAABiB0ZfB0SrAADWB0YNB0VjAAAoB0XtAADyAABSAABcAABOB0-bB0lNB0eVAACQB0gTAAFyB0ipAAC6B0ktAADAAABSB0vTB0odAAGkB0qVAAAgB0srAAA4B0upAAAqAABcB03VB0ynAADMB00pAAFWB02rAAGIAABcB07pB06lAAGGAAEaB09rAAGIAABcAADKB1LTB1CZAAFKB1GNB1FbAAFyAADKB1IdAAGoB1KXAAGmAAD8B1pZB1OVAAAeB1gbB1RXAAGMB1ZNB1UfAAC4B1YpB1XjAAFOAAAiAABOB1bdAAGQB1fpB1ejAAFOAAAiAABeB1idAAGQB1opB1lXAAGMB1nlAAGwAAA0AAAqB2HbB16NB1tVAACQB13pB1yXB1xjAAB2AAAiB10fAAC4B12rAACmAABwB15tAAGaAABSB2GXB19VAAAOB2BpB2AjAAB2AAAiB2FdB2EfAAGOAABOAABeAAD8AADKB3GNB2fbB2ShB2NTAAFyB2PtAADAB2RpAAC6AABSB2UTAAFyB2aVB2XXAAAOB2ZlAACcAAA0B2eXB2djAAB2AAAiAAAcB2xhB2wZB2jTAAFKB2llAABiB2npAAC6B2vVB2ufB2rdAAD4B2ttAADyAABSAAAUAABaAADKB25TB22VB21fAAHmAAAUB24fAAHmAAAUB3FpB3AVB29XAAAOB2_lAACcAAA0B3EXB3DjAAB2AAAiAAAcAAAqB3iVB3fZB3KTAAFKB3UhB3NdAAGSB3TpB3QlAABiB3SbAABoAABEAABeB3WdAAGSB3epB3dbB3aXAAAOB3clAACcAAA0AABEAABeB3hXAAAOAAD8B38ZB3phB3mTAAFKB3olAABiAABaB3rTAAFKB37bB3ypB3xXB3wjAAB2AAAiAAAcB36dB35lB34XB33jAAB2AAAiAAAcAABaAABeAACQAAAaB6vNB5gLB4NVB4CbAACQB4EdAAGSB4IhB4HZAAAeAADKB4MTB4LZAAAeAADKAACsB4xZB4QXAAGMB4mhB4lTB4YbB4VpAAAqB4XtAAC-AABSB4epB4bdAAByB4dfAADmAAAUB4kfB4hdAAGOB4jtAADuAABSAAAUAAB-B4wTB4tpB4qfAADmB4slAAGwAABKB4vdAAGQAAB0AAB-B5fbB5GhB45TB42pAAAqB44tAAC-AABSB47fAAC4B5FXB5ErB5DdB5AjAAASB5CpAACmAABOAAG6AAHCAAB-B5YTB5VpB5QXB5LfAAC4B5NjAAB2B5PrAACmAABIB5SfAAC4B5UtAAGaAAHgB5XtAAGaAABSB5eXB5ddB5cjAAASAAAiAAG-AAB-AADKB6KhB6BTB5ubB5pVB5mpAAAqB5otAAC-AABSB5rpAAAqB5ttAAC-AABSB58VB5xXAAAOB57ZB56fB51dAAD4B53lAACcB55jAAAiAAEKAAAUAADKB6AXB5_lAAA0AABaAAAcB6JVB6GbB6FXAAAOAAB-B6IdAAGSAACsAAAgB6eVB6TbB6OXAAAOB6STB6RlAACcAABKAAB-B6bTB6WXAAAOB6apB6ZlAACcAABKAADIB6ddAAGSAACsB6uTB6tXB6obB6nlB6kfAAC4B6mjAAB2AAAoAABKB6spB6rjAAB2AAAoAAFWAAAcAAAgB7zLB7KZB6zdAAGQB69hB68TB63XAAGMB67bB66pAAAqAABeAABEAAG-B7JpB7IbB7BXAAGMB7HTB7EVAAAeB7GlAAGwAABKAAB-AABEAABeB7WhB7VTB7UbB7TXB7QpAAAqB7SrAAA4AABcAAD8AADKAAEiB7yTB7xXB7kdB7bVAAAOB7jpB7ibB7hlB7gnAAGuAADQAABKAADKAAC6B7wpB7vbB7oVAAAOB7ufB7tlB7snAAGuAADQAABKAAEcAABEAABeAAD8AAEiB8RVB8EhB8BTB78bB75pAAAqB77dAAGSAABeB8AZB7_dAAGSAABEAADKB8DdAAGSAAG-B8GdAAGSB8QbB8PpB8KXAAAOB8OTB8NlAACcAABKAAB-AABeAABEB8dhB8cTB8bbB8WpAAAqB8alB8ZXAAA0AAAcAABaAACQAAAgB8tbB8spB8rTB8qnB8pZB8olB8nXB8mjAAB2AAAoAAAcAABKAAAaAABYAAAgAAC6AACQB_4JB-BPB8yLAACGB9eVB9LhB82TAAFSB9KNB85pAAC6B87bAAEyB9JZB9IfB8_dAAD4B9BXAAAOB9DlAABKB9FnAAEuB9HrAABIAABAAAAUAADKAABgB9NTAAFSB9RbB9QNAAEyAABgB9dZB9cpB9bNB9WdAABeB9YXAAAOB9alAACcAAA0AABgAAAqAADKB-ANB9_bB9ohB9jTAAFyB9lpAAC6B9ntAADAAABSB9qTAAFyB9-ZB93pB9yXB9vdAABEB9xjAAB2AAAiB90dAABEB92rAABcAABwB97XB96dAABEAAByB99dAABEAAByAAAeAADiAABgB_3NB--LB-pbB-WhB-HTAAFyB-JVAACQB-LpAAC6B-NlAAGGB-VZB-UfB-RjAAAoB-TtAADAAABSAABOAADoB-YVAACQB-aTAAFyB-eXB-djAAB2AAAiB-oZB-jpB-irAACmAABwB-nfB-mjAAFuAAAiAABOAACqB-zhB-ydB-tpAAC6B-vVAAGSB-xrAAGIAADgAACaB-3TB-2dAAGoAACaB-9dB-8rB-7pAACmAAAqAAA4AACaB_eVB_ZbB_QhB_DTAAFyB_FdAAGSB_PZB_IpAAC6B_OfB_LXAAAOB_NtAADAAABSAABOAADwB_SXAAAOB_YZB_VTAAFyB_XlAACcAAA0AACqB_dZB_cdAAGSAACaAADKB_2bB_1ZB_uhB_jTAAFyB_tXB_slB_npAAC6B_rfB_qtAADAAABSAABOAABaAAAcB_0XB_xjAAB2B_zTAAFyAAAiAAAcAAAeAADiAABgCCKhCBpTCA2bCAPVCAONB__PAAEyCABXAAAOCANZCAEdAAGSCAMfCAHLAAAWCAJtAAC-CALnAADOAAFaAABsAACqAABgCAbPCASpAAAqCAULAACGCAaNCAZZCAYtAAC-AABSAAAeAABgCApZCAepAAAqCAoNCAlXCAirAAA4CAktAAC-AABSCAntAAC-AABSAABgCA1LCA0XCAtpAAAqCAvrAAA4CAzNCAylAAA0AAA6AABcAACqAAAeCBoNCBVPCBSVCBFpCA8dAABeCA-XAAAOCBEZCBBLAACGCBDfAAE0AAAUAAAQCBHXAAAOCBRZCBQfCBLdAAD4CBNlAACcCBPtAADuAABSAAAUAADKCBULAACGAADiCBnZCBaVCBZdAAGSAACaCBmLCBlrCBeXAABwCBgpAACmCBkfCBjnAADOAAFaAAAUAADgAADiAADKAABgCBzPCBwVCBvNCBubAAEyAACWAABgCByLAACGAAAgCCJZCCIbCB7VCB6fCB5dAAD4AAG-AAHmCCHfCCGLCCFNCCAjAAFuCCEpCCDrAACmAAHEAAHGAABgAAAgAAHmAACWAAFKCCyPCCjbCCiNCCPVAAEyCCRLAACGCChTCCgnCCfpCCeZCCXdAABECCbXCCajAAB2AAAoCCdrAABcAAF0AAAeAAC2AADMAAAgAABgCCxTCCwNCCnLAACGCCvVCCupCCtZCCsfAAE0AAAUAADKAAC2AADiAABgAACWCDybCDdZCDGVCDFNCC4dAAGSCDEpCC7LAACQCC9XAAAOCDDTCDCnCDBlAACcAABKAADqAAB-AAB0AABgCDcnCDbpCDWTCDVrCDOLCDNNAACmAABgCDUlCDTXCDSjAAB2AAAoAAAcAABKAABICDaXCDZjAAB2AAAiAAB-AAC2AADqCDxTCDwNCDvlCDiVAACcCDuLCDtXCDsdCDnjAAASCDrpCDqrAACmAABIAAC2AADwAACqAAAeAABKAABgAAFKCECTCEBNCEAZCD_rCD-pCD5LAACmCD9VCD8dAAGSAACaAADiAAC2AABIAADKAABgAACWCVlDCKkPCGtbCFiRCE5JCEehCELTAAAmCENNAAAsCEXVCEQLAADcCESZAAHWCEUtAADaCEWpAAAkAACkCEZdAAACCEbXAAAuCEdfAADYAAE2CEgTAAAmCEwVCEjLAADcCElNAAAsCEnZAAHWCEpXAAAuCErdAAACCEvpCEurAADSAABwAAByCE4ZCEzdAAACCE1XAAAuCE3fAADYAAE2AAAICFfVCE8LAADcCE-NAAAsCFMhCFJTCFCZAAHWCFEdAAACCFGrAAA4CFIjAAAiAAB8CFLZAAHWAAEWCFOZAAHWCFenCFRfAADYCFdpCFUXAAAuCFcTCFXdAAACCFbjCFarAADSAAGCAAAoAAEWAACgAAHQCFhfAADYAAHMCGQJCF9hCFmTAAAmCF8LCFpVAADcCFrNAAAsCFtdAAACCFvXAAAuCF7fCFyjAAAoCF6nCF5ZCF2rAABICF4tAAHUAAE4AAAIAABUAAE2AACoCF_TAAAmCGDVCGCLAADcAACoCGFdAAACCGPLCGIXAAAuCGOfCGNZCGMjAAHYAAAiAAAIAAE2AACoCGsLCGTVAADcCGrTCGghCGXdAAACCGZXAAAuCGffCGeZCGdtAAC-AAE4AAAIAAE2CGiNAAAsCGqnCGpfCGoZCGnjAAHYAAFmAAAIAAHMAABUAAE6AACoCGvNAAAsCJzRCIMLCHlJCHQhCG9VCG2TAAAgCG4nAADMCG6ZAAAeCG8jAAAoAAB8CHPZCHAdAADwCHCXAACqCHElAABKCHOfCHHTAAFKCHJrAABICHLjAAAoCHNnAADqAABUAAE2AAAICHWTCHTVAAAgCHVZAAFKAAAICHcVCHZZAAAeCHbnAADMAADOCHkZCHfdAADwCHhXAACqCHjlAADoAAA0AAAICH5VCHoZAAAeCHuhCHtjCHsTAAAiAAFyAAB8CH4TCHxlAABaCH3dCH0XAAAcCH2pAADCAAC6AAC8AAFyCILZCH8dAADwCIGhCH_XAACqCIFfCIEnCIDTAADOAAFyAABUAAE2CIKTCIJlAADoAAC8AAFyAAAICJQJCIvhCIiZCIRdAADwCITXAACqCIhVCIWTAAFKCIYlAABKCIgfCIbrAABICIfjCIetAADyAACEAAASAACCAAAKCIuVCItfCImTAAHmCIonAADqCIqrAABICIstAADyAACEAACCAAAICI1TCI0VCIzfAAHmAACCAACQCJPVCJAZCI5dAADwCI7XAACqCI_pCI-lAADoAAA0AAAqCJOtCJNfCJEdAABsCJIXCJHnAAFaAADOCJMjCJLrAADkAAA4AAASAACCAACEAACQCJyVCJfhCJeTCJbZCJWXAACqCJYdAADwCJajAAAiAAASCJdjAAAiAAB8AAFyCJxTCJwfCJjdAABsCJvjCJutCJtlCJoZAADoCJspCJrnAAHaAAHQAAC6AAC8AACEAAAoAACCAAFyAACQCKjLCKGJCKFVCJ-hCJ5TAAAgCJ7jAAAoCJ9nAAHSAAEICKATAAAgCKClAABaCKEXAAAcAAA0AAGcCKUhCKTVCKSTCKLjAAAiCKNXAAAcCKRZCKQnAADOAAEIAAB8AAFyAAGcCKiTCKhVCKYlAABaCKgtCKfnCKepCKddAADCAAC8AAC6AACyAADAAAGcAAFyAACoCSaRCODJCMYLCLfVCK-NCKrbAACQCKzhCKuTAAAgCKwnAADMCKyjAAAoAAEICK1TAAAgCK3XAADGCK9pCK6ZAAAeCK8nAADMAADOAAAqCLOhCLBTAAAgCLDnAADMCLJbCLGZAAAeCLIjAAAoAAB8CLLZAAAeCLNjAAAoAAB8CLQTAAAgCLYbCLTZAAAeCLVdAAACCLXnAADMAADOCLedCLbZAAAeCLdnAADMAADOAABECLxhCLwZCLjTAAFKCLtNCLqbCLnXAAAuCLpfAAC4AAHMCLsnAADqAABUCLvnAADqAABUAAAICL1TCL0ZAAFKAAAICMFbCMEZCL5XAAAuCL7dAAACCMDfCL-NAAC4CMCpCMBjAAFOAAAiAABeAAE2AAAICMXZCMKdCMJjAAFOAAAiCMOXCMNNAAFgAABECMWpCMVfCMUnCMTlAAHaAAA0AABCAAE2AAAqAAAICNUNCMrhCMibCMdTAAFyCMflAADsCMhnAADqAAEMCMknAADqCMqXCMnTAAFACMplAADsAAEMAAHOCMzTCMuXAAFACMyVCMxnAAGqAAHOAAAcCM7bCM2XAAAuCM6VCM5nAAEQAAHOAAAcCNHXCM-ZAAFgCNGVCNFpCNCfAADmCNEdAADCAAESAAAqAAAICNTVCNSnCNRpCNMfAADmCNQrCNPdAADCAAESAAA4AAAqAAHOAAAcCNwbCNXXAAAuCNvVCNghCNdTCNcnAADqAAHOCNfnAADqAAHOCNkTCNjnAAGqAAHOCNspCNrnCNodAAACCNqrAADSAABwAAHOCNudAAACAABeAAAcCOCVCOBfCN0TAAHmCN8hCN3nAADqCN7jCN6tAADyAACEAAEICOApCN_dAADCAABEAAAqAACCAACQCQbLCPEVCOjbCOINAACQCOWhCOTTCOMdAAACCOOZAAAeCOQrAAA4COSpAAAqAABcCOVdAAACAAG-COYdAAACCOipCObZAAAeCOhTCOenAADMCOgXAAAuAAD2AAG-AABeCOvhCOqTCOnZAAAeCOpjAAAiAAB8COuNCOtXAADGAAB-AAFyCO9TCO4NCOzXAADGCO3pCO2nAADMAAD2AADICO8dCO7pAADCAAC6AABECPDdCPCXCPBNAADGAAFyAAB-AACsCPmdCPHbAAACCPVhCPUZCPPTCPMpAAByCPOnAADOAABUCPTNCPSXAAFgAAB-AAFyAAAICPfTCPYpAADCCPeNCPdXCPcZAAFgAAAIAADIAAC6CPlXCPkNCPjjAAE-AAAiAAFyAAB-CQaTCP9hCPybCPrXAAAuCPxfCPwZCPvtAAC-AAE4AAAIAAE2CP8ZCP7NCP2XAAFgCP6fCP5nAADOAABUAAE2AABEAAAICQLNCQCXCQBZAAFgAAAICQKfCQJtCQGbAAC4CQIpAADmAAB0AAE4AAE2CQZpCQYbCQPXAAAuCQXfCQWnCQVZCQUlAAHaAABKAAAIAABUAAE2AABEAABeAAG-CRfhCRQTCQrbCQgXAAAuCQqVCQjpAAAqCQnNCQmnAAEQAAHOCQpdAAACAABeAAAcCQ9NCQ4VCQzXCQwZAAFgCQyjAAAiAAB8CQ3nCQ2ZAADOAAFkAAHOCQ8XCQ7ZAAFgAAAIAAAcCRPVCROdCRBpAAByCRNfCREjAAAiCRIXCRHlAAA0AAEKCRMZCRLnAADOAAEIAAB8AACCAABEAACQCReVCRVbCRUXAAAuAAB-CRdNCRcXCRbdCRaZAAFgAAEWAACsAAB-AAFyAAAgCRxbCRiXAAAuCRwnCRvVCRmdAAACCRoNAAEQCRupCRtTCRsrAADSAABIAAB-AABeAAAcAAD2CSPTCSINCSHnCSCVCR9pCR4fAADmCR8rCR7dAADCAAESAABICSBZCSAXAAFgAADIAAFoCSGfCSFpAADmAAFWAAHMAAHQCSOVCSNpCSMdAADCAABEAAC6AACQCSZVCSYdCSXXCSWNCSVZAAFgAAEWAAFyAAB-AACsAAAgCVkLCTtJCTcVCS1NCSgXAADGCSibAACQCSmhCSljAAAoAAFcCSoTAAAgCS0ZCStdCSspAADCAAAqCSzrCSylCSxpAAA2AAAqAAA0AAA4AACqCTLbCS-hCS5TAAAgCS7pAAFWCS9rAADSAABcCTAdAAACCTCXAAAuCTKZCTJpCTGTAAAgCTIrAADSAABwAABeAACqCTbdCTWhCTPTAAAgCTVfCTSjAAAoCTUnAAHSAAEIAAC4CTYTAAAgCTapAADCAAAqAABECTsXCTfbAAAuCTrNCTkhCTjlAADsAAFeCTmTAAFACTqZCTpjAAE-AAAiAAAIAAGcAAFiCUthCUkTCT9bCTyXAAAuCT8VCT1dAAACCT7ZCT4NAACQCT6pAAAqAABeAACqAAFiCUbVCUGNCUBXAADGCUFZCUEnAADOAAFaAACqCUadCUJpAAByCUTXCUSfCUPZCUOrAABwAABcCURjAAAiAAB8AAC4CUZZCUYfCUXjAAAiAAFcAAC4AACqAABECUjXCUiNCUhZCUgnAADOAABUAAAIAAGcAAFiCUsVCUrXCUoNAADGCUqbAAAuAAFyAAB-AAE6CVZTCU8XCU1NCUyVAADGCU0jAAE-AAFmCU3bAAAuCU7dCU6pAADCAAC6AABECVYnCVXZCVEdCVBbAAACCVDpAADCAADICVWfCVPNCVOVCVJbAAAWCVNpCVMlAAHaAABKAAB0AAFiCVVpCVUbCVTlAAHaAABKAABEAABeAABsAACqAADqCVjXCVcbAAAuCVidCVhVCVgNAADGAAFyAAE6AACsAAB-AACoCdLVCZSLCW5RCW2bCVrNAACQCWTJCWAhCVvTAAAgCV3PCVyZAAAeCV0nAADMCV2jAAAoAAB8CV5ZAAAeCV7nAADMCV9pAAFWCV_fAAEeAABOCWIPCWDTAAAgCWFZAAAeCWHnAADMAADOCWKZAAAeCWMTAAAgCWQpCWPnAADMAADOCWSfAAEeAABOCWhPCWWZAAAeCWehCWdTCWaXAAAcCWcjAAAiAAB8AAEiCWgnAADMAADQCWthCWqTCWlZAAAeCWnpAAAqCWprAAA4AABcCWsZAAAeAAEiCWvZAAAeCW1pCW0TCWznAADMAADQAAEiAAC6CW4ZAAAeAADKCYBJCXkPCXVhCXCbCW_TAAAgCXBNAACQAABgCXEjAAAoCXGXAAAcCXUdCXJpAAB0CXTfCXSZCXNTAAAgCXPlAABKCXRrAABIAAEEAAB8AAAUAACSCXXTAAAgCXbbCXaNAACQAABgCXjpCXiNCXflAABaCXhXAAAcAAA0AABgAAAqCXobCXnNAACQAABgCYANCX_ZCXyhCXtjAAAoCXxrCXwXAAF0AAFcAADgCX0TAAAgCX-dCX9pCX8rCX5XAAAYCX7lAAAyAAA0AAA4AAAqAACaAADKAABgCYxhCYKbCYHTCYGNAACQAABgCYJNAACQAABgCYgPCYfTCYOjAAAiCYeZCYdNCYWpCYTdAABeCYVlAABaAACYCYYXAAAcCYcdCYbnAADOAAEIAACAAABgAAB8AACWCYwTCYvZCYuNCYtdCYmpAAByCYsfCYpjAAAiCYrnAADOAAEIAAAUAACaAABgAADKAACWCY1bCY0NAACQAABgCZDPCZCNCZBpCZATCY7lAABaCY_jCY-rAABcAAC0AAFmAACWAAC2AABgCZRNCZQTCZPZCZOrCZNpCZMdCZLlAAAyAABKAACaAAC2AABIAADKAACWAABgCbGbCbFNCbERCaPJCZ2PCZfhCZaTAAFyCZcpAAC6CZetAADAAABSCZhTAAFyCZtZCZkdAABECZspCZnXAACqCZpfAAC4CZrlAADoAAA0AAByCZzpCZwfAAC4CZynAAEQAADOCZ1nAAEQAADOCaAhCZ5TAAFyCZ7nAADqCZ9pAAC6CZ_tAADAAABSCaCTAAFyCaEnAAEQCaGfAAC4CaOpCaNXCaMZCaLdAAECAAESAADOAAHOAABOCatPCaqhCadTCaUpAAAqCaaZCaXXAACqCaZtAAC-AABSCacfAAC4AABOCapZCagdAABECaifAAC4CaknAAEQCaopCanXAACqAAGiAABOAAEWCasnAAEQAAHQCbBhCa2TCaxpAAAqCaznAAEQCa1tAAC-AABSCa4nAAEQCbAXCa7fAAC4Ca_dCa-ZAAECAAEWAAESAAB-CbDnAAEQAAHQAACoAABWCdKRCcHJCbyPCbhhCbgZCbNTAAFKCbffCbQdAABsCbSlAABKCbUrAABICbWXAACqCbejCbdNCbapAAC6CbcnAADqAABAAABWAACSAAAUAADKCblTCbkZAAFKAADKCbxZCbwpCbvNCbqdAABeCbsXAACqCbulAADoAAA0AABWAAAqAADKCcGNCcFfCcAhCb3TAAHmCb5pAAC6Cb7nAADqCb_lCb-ZAABiAADKAAEMCcCTAAHmCcEpAADmAAAqAAAUAABWCcxhCcgPCcfZCceNCcdTCcUpCcPdAABeCcRXAACqCcTjAAAiAACSCcWXAACqCccfCcZdAABsCcbjAAAiAACAAAAUAAEOAABWAADKCcwNCcvTCcuZCctfCcmjAAAiCcslCcpXAAA0CcrnAADOAAEIAAEKAAAUAADKAAEOAABWCc7PCc6NCc5ZCc4pCc3rAABcAAF8AAGKAADKAABWCdJNCdITCdHpCdGrCdFnCdEZCdDfAADmAAAUAADKAAHQAABIAAGKAAEOAABWAACoCghLCggbCetRCesZCd_JCdmhCdTTAAFKCddPCdWpAABoCdcfCdZdAABsCdblAABKAAAwAABOCdfpAABoCdlfCdiNAAC4CdknAADqAABUAABOCdoTAAFKCd-fCdrNAAC4Cd1PCdudAABsCdwXAACqCd0pCdzjAAFOAAAiAAByCd5pCd4jAAFOAAAiCd9dCd8jAAFOAAAiAABeAAHMCeTPCeENCeDfAAC4AAHMCeOhCeNTCeIdAADwCeKXAACqCeMpAAAqAAG4AAFECeSpCeRjAAFOAAFMAAC6CeXNCeWfAAC4AAHMCehhCegTCebpAAAqCefdCeenAADOAABUAABeAAFECerpCeqTCepnCeofCenjAAFOAAFMAAHMAABUAAFEAAC6AAAICfxJCfQPCe_hCe0pCezNAAC6AABgCe6dCe3TAACsCe5NAABEAABgCe-XCe9lAABKAAAwAAG4CfPNCfCdAABECfMpCfFTAAFyCfLZCfKfCfJjAAFuAAAiAAHMAAAICfOTAAFyAAByAABgCfwNCfvXCfkhCfVTAAFyCfXjAAAoCfZpAAC6CfjfCfilCfhZCfgnCfftAADAAABSAABUAAAIAAFeAABOCfuZCftfCfojAAFuCfsnCfrTAAFyAAAiAABUAAHMAAAIAAFiAABgCgfTCgChCf1pAAAqCf9PCf8fCf7ZCf6tAAC-AABSAAAIAABOCgBXCgAlAAA0AAFeAAFiCgQPCgPpCgONCgNjCgIdAABECgMfCgLZAAFuAAAIAAHMAAFmAABgAAC2CgeNCgdXCgclCgbfCgajCgXdAAASCgZZAAFuAAAIAAFmAAHMAABKAAFiAABgAAE6AAFwChJbChINChHRCg2PCgzJCguhCgpdAABECgrpAAC6CgtfAAC4AABOCgwTAAFyCgyfAAC4AAHMCg1fAAC4AAHMCg6JCg5fAAC4AAHMChChChBTCg-pAAAqChAfAAC4AABOAAAgChGnChFfAAC4AAHMAABUAACoAABWAAFwC9YPCtZRCnkZCjtJCiqhChRTAAFKChTXAACqChVdAADwCh_VChYLAAAeCh6DChnNChmfChdrAABIChfbAAC4ChhlAABKChjBAAFUChlnAADqAAEmAAB4ChplAABKChrrAABIChzBChubAAFwChyjChxnAADqAAEmAAASCh5fCh4jCh3tAADyAACiAAB2AAB4Ch-bCh9pAABoAADCAAACCipBCiofCiPNCiEbAAC4CiODCiHrAABICiJlAABKCiLLAABWCiNnAADqAAEmAAACCihLCiSrAABICiUlAABKCicDCiXbAAF6CiZjAAAoCibnAADqAAEmCigbCifpAABoAADCAAACCinbCiklAABKCimpAABoAAAYAAAKAAB4AAAOCisTAAFKCiuXAACqCjabCjHVCiyLAAAeCi4NCi1dAABECi3fAAC4AAB4Ci6dAADwCjGpCjFrCjCBCi_DAAFwCjBfAADkAAB4CjEfAADkAAB4AABwAAByCjZBCjYfCjLNAAC4CjNdAABsCjRLCjQrAADkAABwCjXpCjWDCjVrAADkAABwAADGAAAYAAHKAAAOCjcdAADwCjkVCjjDCjirCjhlAADoAAA0AAA4AAACCjsBCjrDCjqrCjplAADoAAA0AAA4AAACAAAOCk1LCjwVAAAeCkyBCkTDCj4bCj1dAADwCj3fAAF6AAB4Cj6dAADwCkGhCj9XAACqCkFfCkANAABWCkETCkDnAADOAAEmAAFyAAB4CkQTCkJNAABWCkLXAACqCkPfCkOlAADoAAC8AAB4CkSNAABWAAFyCkvfCkaNCkXbAAC4CkZdAABsAAACCkcXAACqCkuTCknhCkmbCkhdAABsCkjtAAC-CklpAAAqAABSAAAuCkpdAABsCktbCkslAADoAADsAAACAAE8CkxXAACqAAHKCk0XAACqAAAOCmZBClaNCk9bCk6dAABECk8fAAC4AAB4ClVDClAVAAFUClMhClDXAACqClLfClGdAABsClKTClJnAADOAAEmAAAgAAHKClUTClPXAACqClTfClSpAADmAAFWAAHKAAAgClZfClYdAABsAAACAAAUClcXAACqCmIDClzVClgbAAFwClohCljdAADwClnTClmjAAAiAAASAAFyClyTClrdAADwClxjClwfClvlAADoAAC8AAB4AAASAAFyCmHbCl-hCl3dAADwCl9TCl8fCl7pAAAqAAAYAAB4AAAgCmAdAADwCmGpCmFfCmErAADkAAF0AAB4AAAYAACQCmYbCmRhCmQTCmNdAADwCmPpAAAqAADCAAFACmXVCmWpCmVlAADoAADsAAC6AADGAAAuCm_NCmcdAADwCm-VCmthCmsTCmjbCmifAAC4AAB4CmrDCmmXAACqCmqfCmpjAAAiAAB2AAB4AAACAAGoCmxbCmwfAAC4AAB4Cm9TCm8DCm7rCm6nCm3XAACqCm5fAADkAAB4AAHQAAGIAAACAAGkAAGSCnhVCnShCnPTCnEXAACqCnKbCnHpAAAqCnJtAAC-AACkCnODCnNjAAAiAAB2AAAuCnRXAACqAAGmCngDCnVXAACqCnfTCnerCnZdAADwCndjCncfAADkAAB4AAAoAAGIAAGmAABWCnjXAACqAAAOCtYdCp_JCo-hCoZbCnqTAACsCnsNAABECoYXCnvnAADqCoPBCoCDCn7LCn0VAAAACn2rAABICn4pAAB0Cn6tAADyAACiCn9pAAB0Cn_rAABICoBlAABKAAAGCoILCoFfAABsCoHpAAB0AABOCoKpAAB0CoMrAABICoOlAABKAAAGCoXVCoSLAAAcCoUpAAB0CoWrAABIAACmAAAIAAAECo9XCowVCodLAAAcCofTAAB-CohpAAB0CovDCoknAADqComfAABsCoqBCoprAABIAACeCouNCotrAABIAACeAACCAADKCoyfAABsCo8BCo7DCo2pAAB0Co4nAADqCo6rAABIAACeAAAUAAAIAAAECpATAAG-CpkbCpXVCpENAABECpWXCpHLAAAcCpPBCpKDAAAACpMfAABsCpOnAAFaAADOCpRfAABsCpVpCpUnAAFaAADOAACgAAAECpjBCpiXCpbNAABECpfDCpejAACSAAAiCphnAAFaAADOAAAEAAAICp-XCpzVCpypCppLAAAcCpxDCpsBAAG4CpuNAABeCpwfAABsAACCAADKAAAqCp9BCp8DCp7pCp4NAABeCp6LAAHAAACQAAAqAADKAAAIAAAECsHBCriDCqtbCqEVAAFwCqsXCqhLCqINAABECqWhCqPTCqMrAAA4CqOlAAA0AAAGCqRfAABsCqTjAACSCqVrAAEGAACeCqYjAACSCqafAABsCqcnAAFaCqgTCqfrAAEGAACeAAAiCqphCqoTCqlrAAA4CqnlAAA0AAAGAAAgCqrjAACSAAAoAAAECrhXCq2pCqxVAAG4CqzNAABeCq1LAAHAAACQCrILCq5VAAAcCrDhCq8fAABsCrClCq_TAAA0CrBNAABWAAFyAAAGCrHTCrGNAABWAAC6AAAqCrahCrLfAABsCrTNCrSrCrPTAABwCrRVAAGUAAAgAACeCrZVCrYTCrXrAABwAACeAAFyAAAWCrgTCrfNCreVAAGUAAFWAAC6AAAqAAAECrmNCrlbAABEAADKCsGXCr3LCrqfAABsCr2bCrxhCrwTCrvlAAA0AAAGAAEiCr1lCr0nAAFaAADQAAAGAAAUCsBhCsATCr_bCr8rAAA4Cr-lAAA0AAAGAADKAAEiCsFbCsEnAAFaAADQAADKAAAECsTLCsSVCsPNCsMbAABECsOXAAAcAAAECsRXAAAcAAAEAAAICsxNCskhCsXbAABECsjXCsiDCshTCsgVCsdpAABeCsfjAAAiAAB8AAAIAAEWAADKAAAECsmbAABECswDCsvTCsuVCstrCsspAABcAAFoAAGIAAAIAAEWAADKCtXDCtChCtBTCtAVCs_XCs8bCs5rAAA4Cs7pAAAqAACmCs-fAABsAACCAAAEAAAIAAEWCtWVCtVTCtGfAABsCtUrCtTjCtSpCtRlCtQXCtPbCtOnAAFaAAHQAACCAAAEAAAGAACgAAAoAACeAAEWAAAIAABWAABuC13JCyKLCuzVCt6bCtrhCtgTAAAgCtiNAACQCtqDCtlBAAFwCtnXAAAcCtpjAAAoAAB2AABgCttNAACQCtvTAAAgCt5DCtyBAAFwCt0XAAAcCt4ZCt3lAABaAAA0AAAEAABgCuoDCubhCt-XAAAcCuUdCuBpAAB0CuDTAAAgCuFjAAAoCuTBCuINAABWCuSfCuLlAABKCuRZCuOrAABICuQtAAHiAACiAAAEAAC4AAB2CuaNCuXBAABWCuZjAAAoAAB2AAA8CudTAAAgCufXAAAcCujdCuilAABaAAA0CunZCumlAABaAAA0AAAECuydCuthCusXAAAcAAAuCuvTAAAgCuxXAAAcAAAuAAACCxRBCwQbCvhhCvUDCu5TAAEOCu7rAABICvHdCu-NAABECvApAAB0CvGfCvDjAAAoCvFtAAHiAACiAACeCvTfCvSZCvLNAABWCvNXAAHeCvPjAAAoCvRtAAHkAACiAABuAAB4CvadCvXTAACsCvZNAABEAABgCvgpCvdXAADICvfNAAC6AABgAADCCvpTCvkdAACsCvmDAAEOCvoNAAFyAABgCv3DCv0XCvvdCvujAACSAAAiCvzZCvyfAAHeAAB4AABuCv2rAAEGAABwCwDXCwCNCv7dAABECwBpCwAZCv_fAAEsAAB4AABuAAByAABgCwPZCwOfCwNNCwKpCwJjAAFuAAAiCwMdAABEAAByAABgAAHKAAAECw8DCwjhCwUNAABWCwidCwXpAAB0CwdXCwaTAAB-CwctAAHiAAGaCwhfCwgtAAHiAAGaAAC4AAA8CwpTCwmNAABWCwodAAG-AAA8CwrNAABWCw7dCw6tCwxXCwwpAAHAAAAqCw5fCw4nCw3lCw2jAAEKAAAiAAA0AAEQAAC4AAC-AAA8CxQdCxHhCxGXCxBpAAB0CxFfCxEtAAHiAABSAAAUAAAuCxJTAAG-CxPrCxONCxNpAABcAAAqAABgAAA4AAACCyJdCxwbCxhhCxWTAACsCxYNAABECxgXCxbpAAB0CxfDCxelAABKAACcAABgAAAOCxvXCxkNAABECxmTAAB-CxuZCxtfCxsjCxrlAAEKAACcAAAiAAHMAAAIAAAOCyIDCx9hCx8XCx7NCx2pAABeCx4TAAB-Cx6lAABKAACcAAGcAAAOCx_TAAG-CyHXCyGNCyFZCyEpAABeAAAqAAAIAAGcAAAOAAFwAAGSC12BCz3bCzQXCyxhCyQTAAB-CyidCyTNAABECyhDCyWVAAAACyYjAACSCygZCybpAAB0CydrAABICyftAAHgAACiAAAeAABgCywZCylpAADICyvDCyufCypNAAEsCyrVAAFwCytlAABKAAAyAAB4AADCAABuCy9dCy6DCy1VAAAACy3TAAB-Cy5jAACSAAAiCy8NAABEAABgCzPZCzIDCzBVAAFwCzHfCzETAAB-CzGjAAG2AAAiAAB4CzOpCzNNCzMfAAEsAAB4AABgAADCAABuCz2VCzfdCzUTAACsCzahCzXNAABECzZDAAFwAABgCzcDAAFwCzeNAABEAABgCzhDAAFwCz1ZCzshCznTCzmpAAAqAADCCzrpCzqNAAC6AABgAADCCz0pCzzNCzwrAABcCzyTAAFyAABwAABgAADCAAAEAAD0C1NNC02DC0ZVC0QhCz9XAAGUC0FdC0ApAABeC0CTAAFEC0EjAAFMAAEoC0PZC0IrAABIC0KTAAFEC0OfC0NjAAFMAAEoAAB4AAAEC0STAAFEC0UXAAGUC0YrC0XpAABcAAAqAAA4C0phC0oXC0ndC0epAABeC0gTAAB-C0mZC0jtAAHgC0lrAABIAACiAAAeAAGYAAD0C0tTC0sXAAB-AAD0C01XC00dC0zZC0ypAABeAAAqAAAeAAGYAAD0C1MdC1FhC06pAABeC1EXC1DZC0-TAAB-C1CfC1BtAAHgAABSAAAUAADKAAAuC1HTAAG-C1LXC1KpAABeAAAqAAAuAAACC11VC10DC1zdC1khC1bXC1UTAAB-C1WpAAB0C1afC1ZtAAHiAAGaAAC4C1jZC1eTAAG-C1ifC1htAAHiAAGaAAC4AAAEC1mTAAG-C1qXC1ppAAG4AAAqC1yrC1xZC1wpC1vlAAAwAAA0AAAqAAAEAAA4AAA8AABgAACQAACoC6RhC5gTC3ZbC2aVC2JLC1-NAACQC2AXAAAcC2IZC2HDC2EBAAFwC2GjAAAiAAB2AABgAAAEC2ZBC2MDAAFwC2OpAAAqC2SZC2RtAAC-AABSC2YXC2XdC2WlAAA0AAAGAABuAAAEAACoC3OBC27XC2ydC2fpAAAqC2hrAAA4C2jlAAA0C2tDC2sZC2nNAABEC2rfC2qtAAC-AACiAACeAAAGC2xZC2wnAABCAABAAAAGC26ZC21rAAA4C25fC24tAAC-AACiAAB4AABuC3NLC3MZC2_pAAAqC3HDC3GfC3DrAAA4C3FtAAC-AACiAAHKC3LfC3KtAAC-AABSAABOAAAEAAD0C3YXC3XdC3WZC3TpAAAqC3VnAABCAABUAAAIAAGSAAAOC4XVC4MDC3xLC3eXAAAcC3wZC3rNC3mpC3jdAABeC3lnAADOAAEmC3ojAAAiC3qBAABWAAB2C3vfC3unAADOAAEmAAC4AAAEC4LBC4CXC31NAAGUC4BdC34pAAByC4AfC39ZC38tAADuAAGaC3_jAAAiAAFOAAC4AAA8C4KZC4HNC4GnAADOAAEmC4JjAAAiAAEoAAAEAACoC4WXC4VNC4UdC4RpAABeC4TrAABwAADSAAACAABgAAAuC5PBC5ALC4xDC4cNAABWC4wdC4pXC4gpAAByC4ofC4jlAAA0C4nZC4mtAADuAAGaAAAGAAC4C4vfC4uZC4tnAADOAAEQAAAEAAC4AAA8C4_ZC4-fC49NC44pC43dAABeAAACC48XC47rAABwAADSAAAuAABgAAAUAADKC5ONC5NXC5MDC5LZC5KdC5HpAABeC5JnAADOAADMAAGYAAAeAADiAAD0AACQC5fLC5eDC5dXC5cNC5bZC5adC5XpAABeC5ZlAAA0AACcAAGSAAAIAAGcAAAOAAFwAACoC52VC51XC5kLAAAcC50BC5rDC5obAAFwC5qNAAGUAAFyC5zbC5yZC5xfC5wNAAEsAABgAAHmAAFKAACWAACoAAEqC6QBC6FDC6ELC6DXC58NAABWC6CbC6BfC6AZAAHeAAFKAAHmAAFyAAEqAAAgC6PbC6OXC6NNC6MZC6LfAAEsAAHmAAFKAABgAAEqAACWAAE6C75LC7IbC6dVC6WNAACQC6cDC6ZXAAAcC6blAABaAABkAABgC63BC6oDC6jXC6irAAEGAAGgC6nTC6mrAAEGAAGgAAEqC62NC61pC6wXC6tdAABEC6vrAABcAAGgC60TC6zrAABcAAGgAAEqAAC2AABgC7HXC7GZC7FfC68NAAEsC7EDC7DnC7ClC7BjAAEKAAFmAABkAABUAABgAAHMAAAIAAAOC7wDC7nTC7YNC7NBAABWC7RVC7QlAABaAABkC7XXC7WlC7VjAAEKAAFmAABkAAAOC7mlC7bVAABaC7lBC7kfC7jtC7ipC7hdAAHAAAA8AAC6AADAAAC4AAGcAABkC7vXC7uNC7rVAAAcC7tBAABWAAE6AAFyAAEqC74NC73TC72pC71rAABcAAC0AAC2AACWAABgC9XBC8obC8bXC8ODC7_VAAFwC8NZC8MnC8FfC8EjAAG2AAAoC8LrC8KdC8JjAACSAAAoAAB4AACeAADMAAAeC8aNC8VZC8UpC8TrAABcAAGgAAC2C8ZpC8YrAABcAAGgAAC2AABgC8nVC8eDAAFwC8mNC8lZC8kpC8jrAABcAAGgAAC2AAAEAABgAAD0C9ODC8_VC86TC8zNC8uXAAGUC8ypC8xrAABcAAGgAAGWC85pC84dC83lAAAwAABkAAA8AAC6C8-XC89NAAGUAAFyAAEqC9NTC9MNC9LXC9KZC9JnC9IrC9HpAABcAAFWAAGgAADMAAAeAAD0AACQAAAgC9WNC9VTC9UrC9TpAABcAAC2AAC0AACWAABgAACoDMqRDEBJDA8LC-ZVC9-bC9fNAACQC9thC9iTAAAgC9sDC9lBAAFwC9nZAAAeC9pnAADMC9rjAAAoAAB8AAAsC9vZAAAeC99DC9yTAAAgC90BAAFwC98XC97dC94fAAEYC96nAADMAADOAABuAAAEAAAsC-AZAAAeC-YDC-NhC-MNC-FnAADMC-HBAABWC-LXC-KjAAAoAAB8AAAEAADEC-PTAAAgC-XNC-WdC-VXC-UpAAAYAAAqAAAEAABuAADEAADKDATBC_mDC_BhC-0bC-fTAAEOC-hNAABWC-nZC-krAAF8C-mpAABoAABcC-prAAF8C-zdC-yXC-tjAAAoC-vnAADqC-xtAADyAACiAAAEAABuC-2NAABWC_AZC-5TAAFKC-_fC-8pAAGKC--rAADWAABcAACKAADEC_VbC_ETAAEOC_OZC_LXC_IdAAF2C_KfAAF6AAB4C_NfAAF6AAHKC_UXC_TdC_SjAACSAAAiAABuAAAEC_bTC_YZAAFKC_aNAABWAADEC_dNAABWC_lZC_kdC_jrC_ijAAFOAAAiAAA4AABEAADEC_-bC_9NC_whC_rTAAFyC_tfAAC4C_vpAAC6AABOC_yfAAC4C_8XC_7dC_2ZAAECC_4TAAFyC_6jAAASAAAiAAB4AAHKAAAsDASZDARfDAKhDADTAAFKDAJNDAGpAAC6DAIrAADWAADSAAAsDAMTAAFKDAQpDAPNAADmAAAsAAAqAAAUAADKDA7ZDA6fDAlhDAebDAZTAAFKDAbNAAC4DAdnAADqAABUDAkDDAhTAAFKDAjnAADqAABUAAFwDAvbDAoNAAC4DAuXDArTAAB6DAtjAAFOAAAiAAAODAxTAAFKDA5DDA4XDA3NDA2jAAFOAAAiAAEyAAAOAAFwAAHMAAAIDDMNDDLBDCAbDBXhDBCTAAFyDBOZDBFfAAC4DBLVDBIDAAFUDBKpAABoAABODBNlAABiAABaDBWVDBRtAADADBTDAAFwDBVpAAC6AABSAAFYDB1VDBaTAAFyDBqZDBdDAAFUDBffAAC4DBppDBkXDBjdAAECAAB4DBorDBnnAAEQAAEmAABwAABODBsDAAFwDBufAAC4DB0pDBzXDBytAAGaAADuAAAEAABODB_ZDB4TAAFKDB-XDB7fAAC4DB9dAAECAAB4AAAcAAFYDCyDDCThDCKZDCFTAAFKDCHVAAFUDCJnAADqAACODCSVDCNTAAFEDCPpAAC6DCRjAAFMAAD-AAFYDCZTDCWVAAFEDCYZAAFKAAFYDCpZDCcVAAFUDCoXDCnpDCgfAADmDCmrDCldDCkjAACAAAAiAAB4AAA4AAAqAAAcDCxVDCwdDCvpDCuXAAG4AAAEAAAqAABuAAFYDDKZDDBhDDAfDC3TAAFKDC5pAAC6DC7lAABiDC_VDC-rAADWAADSAABaAAAUDDDTAAFKDDJpDDIXDDHfAADmAAAUAAAuAAAqAADKAACGDEABDD_DDDoVDDRbAAFwDDnZDDUTAAFKDDchDDbdDDYlAABiDDatAADyAACMAABEDDmdDDlpDDgXAAG4DDkrDDjlAAAwAAA0AAA4AAAqAABEAADEDD-bDD9ZDDwhDDtTAAFKDDvlAABiAABaDD8XDDzTAAB6DD7jDD2dAACSDD6pDD5fAAG2AAB4AABeAAAiAAAcAAFYAACQAAAsAACGDJHLDG2bDEvVDEGNAACQDEchDEXTDEKZAAAeDEWDDEVdDEUXDEPBAAAADERrAAA4DETfAAEYAACeAAAEAABuAAAsDEbDDEaZAAAeAAEAAAAsDEuDDEfZAAAeDEtdDEsXDEjBAAAADErjDEmfAAEYDEqrDEpnAADMAADeAABIAAB8AAAEAABuAAAsDGVBDFohDFXTDFGZDE_DDE8XDE3dAAF2DE5rAAA4DE7fAAF6AAB4DE-fAAF6AAHKDFFNDFCfAAC4DFEpAAAqAABOAAAsDFWXDFVdDFMDDFLlAAA0AAAGDFUNDFPpAAAqDFRrAAA4DFTlAAA0AAAGAAAsAABuAAAEDFnZDFeDDFdXDFcdAAF2AAG-AAB-DFmNDFhfAAC4DFlXDFkdAAECAAB4AAB-AAAsAAEADF-DDF3ZDF0XDFtdAAF2DFvNAABWDFzpDFyrAAF4AABIAABeDF2fAAF6AAHKDF9dDF8XDF7jAACSAAHIAAAEAABuDGUNDGJZDGCfAAC4DGIpDGHXDGGdAAECAAB4AAHKAAAkDGTTDGSpDGRXDGQdDGPjAAASAAHIAABuAAAEAAAkAAEAAAAsDGlhDGkTDGjXDGidDGhZDGcNAAECDGerAAA4DGgpAAAqAABcAAAIAAGSAAAOAAFSDG1ZDG0XDGrNDGqdAAECAAGSDGzDDGydDGxnDGwjAAFOAAFGAABUAAGSAAAsAAAOAAAIDIiDDHjhDHSZDG7VAAAeDHHBDHETDG_NAABWDHDdDHCtAADuAACMAABEDHGNAABWAAFyDHRTDHQXDHPNDHOfDHNnAADOAABUAAHMAAEyAAAOAAFSDHiNDHVBAABWDHhVDHgTDHfXDHedDHbpAAAYDHdjAAAiAAB8AABuAAAEAAEAAAAIAADEDIRZDIITDHxNDHoVAAAeDHqBAABWDHwnDHvfDHujAAFOAAFGAAHMAABUDHzVAAAeDIHBDIGdDIFpDIEtDH9XDH6jAACADH8lAAG0AABKDIDnDICfDIBlAAG0AABKAACKAADeAACMAAC6AABEAAEyDIQdDILVAAAeDIPBDIONAABWAAFyAAFSAACsDIhTDIgNDIVBAABWDIfVDIejDIdXDIcdDIbpAAAYAABqAABuAAAEAAB8AAAIAADEAAEADJGNDJFdDI0hDIzZDIoVAAAeDIyBDIxTDIwXDItpAAByDIvrAABwAADSAAAuAAAmAAFwAADKDJEZDI3VAAAeDJDBDJCTDJBpDJAXDI_rDI-fAADmAAAUAABIAAAuAAAkAAAmAAFwAADKAAACAAAsDMpBDKobDJ1hDJmTDJVVDJODAAFwDJUNDJRpAAAqDJTtAAC-AABSAAAsDJlZDJkXDJbdDJalAAA0AABaDJdrAAA4DJhNDJgtAAC-AACiDJjpAAAqAABcAAAcAAFYDJ0VDJpDAAFwDJzNDJyZDJtfAAC4DJxdDJwXAAECAAB-AAB4AAEAAAAsAAAgDKNVDJ4DAAFwDKMNDKBZDKApDJ9fAAC4DJ_nAAEQAADeAAAkDKLpDKKjDKJTDKGfAAC4DKInAAEQAADeAAEAAAAoAAAkAAAsDKnZDKmXDKXNDKSdAAECDKWpDKVfAAC4AAB4AAB0DKlDDKcdDKbjAACSAAAoDKkpDKjjDKinDKhfAAG2AAB4AACOAAAoAABeAAAsAAAcAAFYDMMDDLThDLIVDK5NDKuZAAFUDK4TDK3XDK2dDKzpAAByDK1jAAAiAAD-AABuAAAEAAEADLHTDLGZDLFdDK-pAAByDLErDLBXAABwDLDnAADOAAEmAABcAABEAADEAAFyDLSNDLRTDLQZDLPXDLOlAAA0AABaAAAcAAFYAAAgAACQDL1VDLuTDLhNDLYZAAFUDLgjDLfpDLeXDLddAACAAABuAAAEAABqAAAoDLtdDLspDLlXAAG4DLrZDLqnDLptAABQAACMAADeAAAEAAC6AABEDL0dDLzZDLyNAAFUAAFyAAEAAACsDMLTDMKNDMJZDMInDMHXDMGlDMFpDL-fAADmDMErDMDdDMCjAACAAAAoAAB4AABIAAFWAABKAAAcAACOAAFYAACQAAAgDMoNDMdhDMcZDMbTDMafDMZVDMUpAADmDMYXDMXrAABwAADSAAAuAADcAAAUAAAmAADKDMnTDMmZDMlpDMkVDMjfAADmAAAUAADcAAAkAADKAAAmAAAsAACGAABm"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(1, 5, 9), (1, 5, 10), (2, 6, 9), (2, 6, 10), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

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

#print axioms checked_030

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model12712
