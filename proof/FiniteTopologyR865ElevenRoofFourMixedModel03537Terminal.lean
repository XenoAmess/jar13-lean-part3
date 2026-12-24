module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel03537MaskWindow010

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 896, 1408, 1888, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 584, 592, 1025, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[129], [130], [40, 80, 528, 544, 1040, 1056], [257], [132], [258], [260], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨102, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨6348, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6297, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6528, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨264345, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨264576, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨135338, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393386, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393600, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1584, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨394906, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨135372, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393420, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨135321, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393369, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8848, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨6665, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98384, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨7178, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨144394, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6928, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99846, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨144144, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨98358, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨3232, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨135824, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨8901, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨135877, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨281, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98309, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨201221, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨541056, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573248, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1539, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨4880, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589973, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨17168, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327957, ⟨[(0,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7276, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328000, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨298, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨2704, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1057552, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199248, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨24746, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114124, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨136352, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨9376, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨5408, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196800, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1114432, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590016, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1996800, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨595980, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1818, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨163984, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨295184, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081616, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557200, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨24960, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1057152, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16905, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164233, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨560176, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1833, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨592902, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨17696, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165536, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨9610, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨135552, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165770, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨330758, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨332806, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨300080, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨332853, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨558752, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨296736, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1083168, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2953, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨9097, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨4617, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557449, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨294921, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081353, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3466, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5130, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558986, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨17418, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296458, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082890, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199686, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨199733, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨166960, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98403, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨166915, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨199776, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨297987, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨330848, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨332883, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨332896, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨199763, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330320, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨330245, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨166400, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨265226, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332368, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨332293, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨265504, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196757, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329920, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨329877, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨197004, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨590220, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨327692, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12672, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102924, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115212, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107404, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨103232, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115520, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107200, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨101260, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨173059, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨168963, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨101056, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨200010, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨199980, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨100170, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨99936, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨100140, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨201024, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300035, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨136339, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,9), (4,9)], [129]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3219, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨297104, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨167945, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨264713, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103747, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18816, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116035, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101571, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107715, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨264762, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4666, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6748, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426042, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329509, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨168028, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨167994, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1115941, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591525, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨264796, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨143964, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4700, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3270, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨7494, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨264976, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5446, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17734, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081669, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9414, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨164037, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨557253, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨295237, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9363, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5395, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17683, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨200810, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨458858, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2757, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨596074, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327786, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4933, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17221, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1637, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨558790, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨1083206, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨458841, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165574, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨596057, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327769, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1622, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨6314, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98633, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨329894, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨98588, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨264396, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨265324, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199267, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295004, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300118, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨299520, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨199497, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨2723, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨8867, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨17187, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4899, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨606528, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294970, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199173, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨200981, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198309, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1114389, ⟨[(0,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589990, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1114406, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196774, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨164003, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨557219, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨297123, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨167013, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨560229, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨298085, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨199222, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426275, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨459046, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨265542, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨167209, ⟨[(0,7), (4,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨205411, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨201315, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨332387, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨265273, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103018, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨167194, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨101526, ⟨[(1,7), (2,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨107670, ⟨[(1,7), (2,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨332342, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨17516, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨144441, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107174, ⟨[(1,7), (2,7), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨115494, ⟨[(1,7), (2,7), (1,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5177, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101030, ⟨[(1,7), (2,7), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨103206, ⟨[(1,7), (2,7), (1,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨200998, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786816, ⟨[(3,8), (4,8), (3,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082988, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨265491, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5228, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114218, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115306, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081635, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨264995, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081436, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17465, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨265029, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨115772, ⟨[(2,7), (4,7), (0,8), (1,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295203, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103484, ⟨[(2,7), (4,7), (0,8), (1,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166998, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨16988, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179801, ⟨[(0,7), (4,7), (0,8), (3,8), (3,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114201, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16954, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081402, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1115738, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591510, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨198294, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨460566, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (4,8), (0,9), (1,9), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104649, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327974, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨168227, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨168261, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329306, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨136390, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨168208, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296774, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104604, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199452, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨300133, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296556, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394921, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨105750, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BpkRAynPAQ-JAIHTACABAAHHAAA-AAJZAABKAALXAABYABHVAAOLAAAWAAqFAARNAAAKAAjhAAUDAABIAAWnAABMAAYbAAAiAAafAABAAAcjAADeAAedAABOAAglAABQAAipAAGaAABuAAlDAABIAAplAAonAAHaAAFaAAFcABAhAA7NAAufAAAmAAwbAAAiAAynAABsAA0dAABOAA2jAABoAA4lAABUAA6pAABqAABuAA9bAAAiAA_DAABIAAACABCDAABIABGnABFpAABGAABgAABwAB_DABKLAAAAABkNABdhABOFAAAKABQfAAAmABSnAABsABUbAAAiABWjAABoABYdAABOABalAABUABcpAABqAABuABfFAAAKABjnABipAABGAABgAABwAB-FAB1hABonAABMABqbAAAiABsfAABAABujAADeABwdAABOABylAABQAB0pAAGaAABuAB9lAB4bAAAiAB6fAAB2AB8jAAAUAADEAADIAABSAAAoAFUfACDZAABKADhVACGLAAAWACuDACJHAAByACLXAABYACbhACONAAAmACQbAAAiACSnAAB6ACUjAAB0ACWdAABOACYlAAB2ACapAAB4AABuACrFACeNAAFwACgbAAAiACinAAB6ACkjAAB0ACmdAABOAColAAB2ACqpAAB4AABuACtnAAB6AABwACwlAAB2ADEhACzNAAAmADDFAC2HAAF4AC4bAAAiAC6XAABYAC8nAAB6AC-dAABOADAjAAB0ADCpAAB4AABuAAACADGpAAB4ADSHADJdAABOADLXAABYADNbAAAiADPjAAB0ADRnAAB6AABuADgNADVdAABOADfFADYXAABYADabAAAiADcjAAB0ADenAAB6AABuAABgAAFcADjXAABYAEZhAD2HADnFAAF4ADpNAAAmADrpAAB4ADtlAAB2ADvdAABOADxbAAAiADzjAAB0AD1nAAB6AABuAD4NAAAmAEYDAEJFAD8LAAA0AD-bAAAiAEAnAAB6AECjAAB0AEEdAABOAEGlAAB2AEIpAAB4AABuAEXLAEMbAAAiAEOnAAB6AEQjAAB0AESdAABOAEUlAAB2AEWpAAB4AABuAABSAAAoAE5HAEclAAB2AEepAAB4AEgdAABOAEsDAEjLAABWAErNAEmbAAAiAEojAAB0AEqnAAB6AABuAADIAE4FAEvNAAAyAE3LAEybAAAiAE0jAAB0AE2nAAB6AABuAADIAACUAFTDAE8lAAB2AFSFAE_bAAAiAFBnAAB6AFJLAFEdAABOAFGjAAB0AFIpAAB4AABuAFRNAFMdAABOAFOjAAB0AFQpAAB4AABuAADIAADoAAAoAFWZAABKAHMHAGbDAFaVAAByAFylAFdXAAAOAFnhAFgFAADoAFiNAABUAFkLAABWAFmnAAHaAAGqAFpLAABWAFxFAFsNAAAyAFubAAAiAFwjAAAUAADEAABAAF0dAABOAGShAGDFAF4pAABgAF6jAADkAF8nAADmAF-LAABWAGAXAABYAGCbAAAiAABuAGPNAGGpAABqAGIXAABYAGKbAAAiAGMjAABoAGOnAABsAABuAGRLAABWAAIeAGULAABWAGaNAGXbAAAiAGZFAAAyAABAAADMAGdXAABYAHHVAGgbAAAiAG-hAGvNAGkFAAAyAGmnAABsAGodAABOAGqjAABoAGslAABUAGupAABqAABuAG7FAGynAADmAG0dAABOAG2jAADkAG4lAADoAG6pAABgAABuAG9LAAAWAAACAHAdAABOAHGFAHDNAAAyAHFLAAAWAADAAABAAHLlAHKjAAAUAADCAADGAIGlAHPXAAAOAHrVAHahAHTNAABUAHVLAAAWAHXbAAAiAHZjAAAUAAEUAHcbAAAiAHenAAHaAHqFAHhLAAAWAHlDAHkjAAAUAAEUAHpNAHojAAAUAAEUAADAAABAAIFDAH-hAHvNAABUAH3FAHyLAAIMAH0bAAAiAH2jAAAUAAEUAH9LAH6bAAAiAH8jAAAUAAEUAABSAIEFAIBbAAAiAIDjAAAUAAEUAABAAAAoAACqAM3BAKafAILHAAA-AJVDAI6VAIPLAAAAAIlFAISNAAAKAIUXAAEQAIWjAAB0AIYhAABAAIabAAFOAIcnAAB6AIeZAAFQAIgdAAFSAIilAAB2AIkpAAB4AABuAInlAAB2AIpZAAFQAI5hAIsNAAAmAIubAAFOAIwXAAEQAIynAAB6AI0dAAFSAI2jAAB0AI4pAAB4AABuAADoAI8LAAAAAJKFAI_hAABAAJBlAAB2AJDNAAAKAJJZAJGjAAB0AJIXAAAIAADEAADMAJMlAAB2AJQNAJPhAAAmAADoAJUZAJTXAAAIAAF8AAHgAJXlAAB2AJzhAJaNAAAmAJcFAABAAJuVAJtLAJgZAABmAJiXAAA2AJkbAABkAJmnAAB6AJodAACKAJqjAAB0AJspAAB4AABuAAACAJyZAJxXAAAIAADWAACwAKNVAKILAJ3ZAABmAKHFAJ6nAAB6AJ8XAAA2AJ-bAABkAKANAAAKAKCdAACKAKEjAAB0AKGpAAB4AABuAADoAKMNAKLFAAAKAADoAAFcAKZFAKQNAAAKAKYZAKTjAAB0AKXLAKWXAAAIAADWAAFWAACwAADoAKcHAAA-ALyVALHhAK6DAKrFAKiXAAEQAKkZAAFQAKmLAAAAAKoNAAAKAKqlAABQAAGEAKtXAAEQAKvZAAFQAKxdAAFSAK5lAK0NAABUAK2bAAFOAK4jAAAUAADUAAGEALAlAK9XAAAOAK_jAAAUAADUALGZALDjAACQALFXAAAIAADUAAGEALXZALKDAAFQALMLAABmALSlALPXAAAIALRjAAAUAADUALWNALVFAAAKAADoAAFcALxFALkDALbXAAEQALdbAAFOALfdAAFSALjlALijAAAUAADUAAGEALuLALnXAAA2ALpbAABkALtlALsjAAAUAADUAAGEALwNAAAKAAHAAADsAMchAMDlAL2FAABQAL4NAABUAL-ZAL7XAAAIAL9jAAAUAADUAMCDAMBLAAAAAAHgAACwAMbDAMQFAMHjAADeAMJnAABMAMLpAAGaAMPXAMOZAAAIAAGEAADUAMYNAMXZAMUjAABoAMWXAAAIAADUAAGEAMaLAAAAAAIgAAC2AMsDAMjFAMgLAAAAAMiNAAAKAAEGAMrZAMqlAMnXAAAIAMpjAAAUAADUAADoAADsAM2FAM1ZAM0lAMxXAAAIAMzjAAAUAADUAAC2AACwAAAuAO5fAM6lAAB2AOyHANphAM-FAAF4ANANAAAmANkVANTLANEZAABmANGDAABWANIXAAA2ANKbAABkANMnAAB6ANOdAACKANQjAAB0ANSpAAB4AABuANjDANWZAACwANYdAAC0ANapAAB4ANcXAACuANebAACOANgjAAB0ANinAAB6AABuAAACANoDANnLAABWAAFiAABIAOFZAN4VANtDAACwANvjAAB0ANxLAABmANzXAAAIAN3FAN2NAAAyAAF-AADSAN6jAAB0AN8XAAAIAOEFAN_NAAAyAODLAOCDAABWAABIAADEAADSAOxFAOeDAOZVAOKLAABWAOMNAAAyAOOdAAC0AOQpAAB4AOSXAACuAOUbAACOAOWjAAB0AOYnAAB6AABuAObLAABWAOdNAAAyAADMAOgNAAAyAOwLAOvVAOkXAAA2AOmbAABkAOonAAB6AOqdAACKAOsjAAB0AOupAAB4AABuAABIAAG8AADaAO4ZAO1jAAB0AO3XAAAIAAEWAACmAQ1HAQQVAPdDAO-XAACuAPOFAPBLAABWAPDNAAAyAPFZAACwAPNlAPIhAADoAPKbAACOAPMjAAAUAADUAAGEAPQZAACwAPchAPblAPULAABWAPWNAABUAPYbAACOAPajAAAUAADUAAGEAABAAQBhAPoNAPhlAABUAPnZAPkjAABoAPmXAAAIAADUAAGEAP2LAPrXAAA2APtZAABmAP1lAPwFAADoAPybAABkAP0jAAAUAADUAAGEAQAFAP5lAADoAP_ZAP8XAAAIAP-jAACQAADUAAGEAAACAQLLAQEZAABmAQKlAQHXAAAOAQJjAAAUAADUAAGEAQPFAQONAAAyAADAAABAAQshAQbNAQUlAABUAQaZAQXjAABoAQZXAAAIAADUAAGEAQrDAQoFAQfLAABWAQhlAADoAQnZAQkXAAAIAQmjAACQAADUAAGEAQqLAABWAAFiAABIAQ0DAQzFAQwLAABWAQyNAAAyAAEGAABAAABIAQ9ZAQ8lAQ5XAAAIAQ7jAAAUAADUAACqAACmAicNAYVhAU2LASJDAREFAAACARGHAABWARoBARJfAADAARRXARMlAAAOAROTAAGIARQZAAAIAAGEARXZARUjAABoARWTAAGOAADUARZnAABsARlTARcbAAGKARedAAGMARgjAABoARilAABUARkpAABqAABuARnjAABoAADUARqlAABUAR2ZARtjAABoAR1fARwTAADyAR0dARzXAAAIAAEWAACAAACqASITASHfAR6VAAEGAR8dAAD0AR-pAABqASAXAAD-ASCbAAD2ASEjAABoASGnAABsAABuAACqAACmATdVASMXAAA2AS0TASPfAAEGASRZAABmAShBASUFAAFiASWdAACKASYlAABUASabAABkAScnAABsASejAABoASgpAABqAABuASxHASkFAAAyASmnAABsASobAABkASqjAABoASsdAACKASulAABUASwpAABqAABuASzlAABUAACqAS2ZAABmATKHAS5FAAAyAS7nAABsAS9jAABoATJfATAbAABkATCBAAF0ATEdAACKATGlAABUATIpAABqAABuAADUATcBATNnAABsATPjAABoATbfATSbAABkATUFAABAATWdAACKATYlAABUATapAABqAABuAADUAAAkAUZHATgFAAAyAT8BATjfAAF0ATrXATmlAAAOAToTAACiATqZAAAIAAGEATtjAABoATvnAABsAT7TATybAACkAT0ZAACmAT2dAACAAT4lAABUAT6pAABqAABuAADUAT-lAABUAUIZAUBjAABoAUDXAAAIAUHfAUGTAADyAABIAADCAUYfAUXTAUMdAAD0AUOpAABqAUQXAAD-AUSbAAD2AUUjAABoAUWnAABsAABuAABIAAEMAU1ZAUclAABUAUqfAUfTAADyAUpBAUijAABoAUodAUlnAABEAUnXAAAIAADWAAC0AABIAU0BAUtjAABoAUzTAUydAUxXAAAIAADWAAC0AAC2AACqAACwAWaHAU5FAAAyAVZBAU8fAAF0AVEXAU_lAAAOAVBZAAAIAVDTAACiAAGEAVGjAABoAVInAABsAVYVAVXTAVMbAACkAVODAABIAVQZAACmAVSdAACAAVUlAABUAVWpAABqAABuAADUAACEAVblAABUAVpZAVejAABoAVoDAVhVAACwAVjXAAAIAVnfAVmTAADyAAAWAAC-AAAAAWJVAWIDAVtdAAC0AV7TAVwfAAEEAVypAABqAV0XAACuAV2bAACOAV4jAABoAV6nAABsAABuAV9pAABqAV_XAACuAWBjAABoAWHfAWEbAACOAWGnAABsAABuAADUAAAAAWZfAWYTAWNdAAD0AWPpAABqAWRXAAD-AWTbAAD2AWVjAABoAWXnAABsAABuAAAWAACYAWclAABUAX8fAXVTAXABAWhFAABAAWjZAADyAWldAAD0AWzDAWoVAABIAWqpAABqAWsXAAD-AWubAAD2AWwjAABoAWynAABsAABuAW_VAW2pAABqAW4XAAD-AW6bAAD2AW8jAABoAW-nAABsAABuAACwAXCZAADyAXUVAXFdAAD0AXTDAXIFAAAuAXKpAABqAXMXAAD-AXObAAD2AXQjAABoAXSnAABsAABuAAAAAAHSAX1BAXqDAXpVAXaFAABAAXcZAAEYAXedAAEcAXgbAAEgAXiXAAEeAXknAABsAXmjAABoAXopAABqAABuAAAWAX0ZAXtjAABoAXzdAXwnAABEAXyXAAAIAAEiAAH-AAEkAX7ZAX6dAX5XAAAIAAEWAACAAACmAYUDAYNZAYAjAABoAYCXAAAIAYMVAYLBAYGFAAFAAYInAABsAYKTAABIAADUAACqAAC-AYTBAYSVAYRTAABIAAGEAACYAACqAAGSAc1FAbKVAZZDAYaHAAAyAY6BAYdLAAACAYfZAAFAAYhTAABIAYxfAYkXAAE6AYmbAAFGAYonAAFKAYqjAAFIAYsdAAFCAYulAAFMAYwpAAFEAABuAYzXAAE6AY1bAAFGAY5lAY4jAAAUAADUAAGEAY8ZAAFAAY-XAAE6AZYTAZPfAZCLAAACAZEnAAFkAZGbAAFGAZIjAAFqAZKdAAFCAZMlAAIYAZOpAAFmAABuAZRbAAFGAZTdAAFCAZXlAZWjAAAUAAEUAACqAAAkAaVLAZcHAAAyAZ4BAZfTAAFiAZhXAAA2AZjZAABmAZxfAZmnAAFKAZobAABkAZqjAAFIAZsdAACKAZulAAFMAZwpAAFEAABuAZzbAABkAZ3lAZ2jAAAUAADUAAGEAZ6ZAABmAaUTAaLfAZ-XAAA2AaAnAACcAaCbAABkAaEjAACMAaGdAACKAaIlAACeAaKpAACgAABuAaTlAaOXAAAOAaQbAABkAaSjAAAUAAEUAACqAACmAbJBAaYHAAAyAa2TAarfAacZAAFeAaeXAAFYAagnAAFKAaibAAA6AakjAAFIAamdAAFgAaolAAFMAaqpAAFEAABuAatZAAFeAa1lAawXAAAOAaybAAA6Aa0jAAAUAAEuAAGSAbAfAa_ZAa6jAACQAa8XAAAIAa-lAAFMAAEiAAEkAbIlAbHZAbEXAAAIAbGjAAAUAADUAAEkAAGSAAAAAcIBAbNHAAAyAbrTAbQZAAFeAbqDAbTLAAACAbVXAAFYAbjfAbYnAAFKAbabAAA6AbcjAAFIAbedAAFgAbglAAFMAbipAAFEAABuAbpnAbmdAABEAbolAAHaAACYAACEAACwAb7fAbwDAbvLAAACAAAWAb6ZAbzjAACQAb5dAb2XAAAIAb4lAAFMAADWAAC0AACwAb_DAb-LAAACAAAWAcHZAcGlAcDXAAAIAcFjAAAUAADUAAC2AACwAcKHAAAyAcwZAcnlAcidAcPXAAAIAcRjAAAUAcdfAcUbAAB8AcWnAABEAcYTAAGEAccDAcbLAAACAAAWAABIAchDAcgLAAACAAC-AADCAcmDAclLAAACAAHsAAC0ActDAcqXAAAIAcsLAAACAAG-AcvXAAAIAADWAc0DAczLAAACAAHSAACwAgVHAfCBAd3DAc6LAABWAdaVAc9XAACuAdPfAdATAABIAdCZAACwAdEbAACOAdGnAACoAdIjAACCAdKdAAC0AdMlAACqAdOpAACsAABuAdRbAACOAdTTAABIAdVZAACwAdZlAdYjAAAUAADUAAGEAd2TAddXAACiAdtfAdgZAACmAdinAACoAdkbAACkAdmjAACCAdodAACAAdqlAACqAdspAACsAABuAdvZAACmAd1nAdydAABEAd0lAAHaAACYAACEAAAWAeJXAd6TAACiAeEfAd9lAAAOAd_ZAAAIAeDLAeCVAAA2AACWAAHIAeGZAAAIAeIlAAAOAAGEAe3VAekLAeNTAACGAePZAABmAedfAeSnAACoAeUbAABkAeWjAACCAeYdAACKAealAACqAecpAACsAABuAefbAABkAejlAeijAAAUAADUAAGEAe2fAenjAACCAe1TAeqbAACkAesnAACoAeuZAACmAewdAACAAeylAACqAe0pAACsAABuAAGuAAA0Ae7fAe6lAACqAACUAfBTAfAnAe_lAAHaAACUAACIAAAuAf6VAffDAfGXAACuAfILAABWAfKZAACwAfaTAfZfAfOnAACyAfQbAACOAfSjAACSAfUdAAC0AfWlAAC2AfYpAAC4AABuAABAAfelAfdjAAAUAABCAADSAf5LAfiXAAA2AfkZAABmAf0TAfzfAfonAACcAfqbAABkAfsjAACMAfudAACKAfwlAACeAfypAACgAABuAABAAf4lAf3jAAAUAABCAADSAAAAAgKDAf9LAABWAgDXAgAZAAAIAgClAAAOAACaAgJjAgGlAAAUAgIZAACQAACaAAC8AgQXAgNZAAAIAgPlAAAOAACWAgUjAgTlAAAUAACUAAC6AhRZAgwLAgZVAABmAgvlAgcXAAAIAgsDAglBAggfAAHyAgiTAAGOAgkjAAAUAADUAgnjAAAUAgrTAgqfAAGEAABAAAGUAgujAAAUAAC6AADoAhQlAgzXAAAIAg_fAg2jAAAUAg4TAAGEAg-DAg9BAg8VAAEMAAAWAAGUAAGuAhBjAAAUAhPVAhOTAhNpAhGbAAB-AhInAABGAhMBAhLDAABIAAA0AABAAABgAADUAAC-AADoAiblAh4LAhlVAhWXAAAOAheTAhZfAACeAhdBAhcnAAHaAABwAABAAhkBAhjfAhinAAHaAABwAADsAAAkAh3DAhwBAhpfAAHyAhvTAhsXAAAOAhunAAHaAABwAADsAh2TAhznAAHaAh1XAAAOAABwAACmAACwAiQVAiHBAiADAh9XAAAOAh_nAAHaAABwAiGfAiDXAAAOAiFnAAHaAABwAAA0AiPTAiOfAiLXAAAOAiNnAAHaAABwAABAAACmAiaDAiZBAiYfAiVnAAHaAiXXAAAOAABwAAH0AAHSAACwAADoArELAmBHAigDAABWAkAVAijXAAA2AjNTAimBAACGAi6fAipZAABmAi5FAishAAEIAiunAACcAiwbAABkAiyjAACMAi0dAACKAi2lAACeAi4pAACgAABuAAAKAi8ZAABmAjMFAjLhAjAnAADmAjCbAABkAjEjAADkAjGdAACKAjIlAADoAjKpAABgAABuAAAmAAAKAjbjAjQZAABiAjSlAAAUAjahAjVFAADkAjZBAjYfAACCAAGEAAAKAADQAj_hAjebAABkAjmnAjhFAADmAjlfAjkBAACoAAAKAADUAj-fAjzBAjqFAABAAjsZAABmAjudAACKAjwlAACqAjypAACsAABuAj9FAj2ZAABmAj4dAACKAj6lAADoAj8pAABgAABuAAAKAADUAABcAlYBAk_TAkEXAACiAkkfAkHZAACmAkJnAACoAkXFAkMhAABAAkObAACkAkQjAACCAkSdAACAAkUlAACqAkWpAACsAABuAkZlAACqAkjhAkcbAACkAkedAACAAkgjAACCAkipAACsAABuAACIAk-hAk1FAkoZAACmAkqnAADmAksbAACkAkujAADkAkwdAACAAkylAADoAk0pAABgAABuAk3ZAACmAk5bAACkAk9lAk8jAAAUAAH2AAGCAAAmAlLfAlClAACqAlGhAlFFAABAAAFwAlKXAlJZAAAIAADYAADQAlXhAlWFAlPlAADoAlVZAlSXAAAIAlUjAACQAADUAAGEAAFwAAAmAmAFAlzhAlclAADoAlufAltTAlgXAAD4AlibAADwAlknAADmAlmZAADsAlodAADuAlqjAADkAlspAABgAABuAABIAlyZAlxXAAAIAADGAAEMAl5XAl2ZAAAIAl4lAAAOAADKAl_jAl8lAAAUAl-ZAACQAADKAADOAAAKAoHVAmEZAABmAnqTAm5fAmkBAmJDAABIAmLlAACeAmNdAACKAmPpAACgAmZFAmSjAACMAmUnAACcAmWXAAA2AmYbAABkAABuAmjhAmcXAAA2AmebAABkAmgjAACMAminAACcAABuAABgAmmlAACeAm4hAm3FAmqDAAAuAmsdAACKAmupAACgAmwXAAA2AmybAABkAm0jAACMAm2nAACcAABuAAAKAAFuAnbBAnOFAnNhAm-DAABIAnAXAAA2AnCnAAEyAnEbAABkAnGjAAGYAnIdAACKAnKlAAEqAnMpAAEwAABuAAAmAnalAnRXAAAOAnTbAABkAnVnAAHaAnZhAnYjAAAUAAEsAAAmAAGAAnplAneXAAAOAnoFAnnhAniDAAIMAnkbAABkAnmjAAAUAAEUAAAmAAAKAACqAoGFAn_lAnuXAAAOAn-BAn1DAnyfAAHyAn0hAAIMAAAmAn3bAABkAn5jAAAUAn9fAn8hAABAAABcAADUAAAkAoFBAoEhAoDfAABAAAGEAADYAACmAAE4AqlDApyBAo9fAoMlAAHyAouTAoPZAAGOAofFAoShAABAAoUdAAGMAoWpAAHmAoYXAAGIAoabAAGKAocjAAGiAoenAAGkAABuAohdAAGMAojpAAHmAothAomXAAGIAoobAAGKAoqjAAGiAosnAAGkAABuAABgAo4FAoxhAABAAo3ZAo0jAACQAo2XAAAIAABcAADYAo8ZAo7XAAAIAAE0AAE4ApZFApYhApBlAAIMApJZApEjAACQApGTAAGOApIXAAAIAADUApXTApMdAAGMApOpAAGeApQXAAGIApSbAAGKApUjAAGgApWnAAGcAABuAAGEAAAmAppTApolApdXAAAOApfZAAGOAphnAAHaApnhApkbAAGKApmjAAAUAAEsAAAmAAGAApxZApwlAptXAAAIApvjAAAUAADUAAGAAAE4AqkFAqRhAp2lAAIMAqAZAp5jAACQAp_fAp8TAAHWAp-XAAAIAAEWAACqAqQTAqPfAqEdAAHQAqGpAAGeAqIXAAHUAqKbAAHOAqMjAAGgAqOnAAGcAABuAACqAACmAqjlAqcZAqVXAAAIAqXjAAAUAqbTAqafAAGEAAAmAABcAqeXAAAOAqiTAqhnAAHaAAFsAAAkAAFuAAAKArDZArAlAqpXAAAIAqrjAAAUAq3TAqufAAGEAq2BAq1FAqybAADqAq0hAADaAAAmAAH2AADCAq_FAq-BAq9fAq8hAABAAABcAADUAABIAAFwArCXAAAIAADWAACwAu6HAtTBAsYTArJXAACiArzfArMZAACmArgVArPDAABIArfFArShAABAArUnAACoArWbAACkArYjAACCAradAACAArclAACqArepAACsAABuAAACArwhArjFAABAArlnAACoArnbAACkArpjAACCArrdAACAArtlAACqArvpAACsAABuArylAACqAADIAsJVAr2DAABIAsIFAsHhAr6ZAACmAr8nAADmAr-bAACkAsAjAADkAsCdAACAAsElAADoAsGpAABgAABuAAAmAAACAsXhAsQFAsNZAACmAsPnAADmAACEAsSZAACmAsWlAsVnAAHaAACEAACYAAAmAs8fAsblAACqAs7VAswDAsfZAACwAsvhAsiFAABAAskbAACOAsmXAACuAsonAACoAsqdAAC0AssjAACCAsupAACsAABuAADYAs0hAszFAABAAAACAs6ZAs3jAACCAs5XAAAIAABcAADYAAAWAtSVAtFXAtADAACuAtClAAAOAtEZAAAIAAGEAtRhAtQjAtJFAADkAtPDAtMZAACQAtOlAAAUAAGEAAACAADUAAAmAAAWAu5DAuOVAtXXAACuAt1hAt0FAtbZAACwAtdnAADmAtfbAACOAthjAADkAtrTAtkfAAAuAtmdAAC0AtolAADoAtqpAABgAABuAttlAADoAtzfAtwdAAC0AtypAABgAABuAADUAAAKAuHTAuGfAt5ZAACwAt7nAACyAt9bAACOAt_jAACSAuBdAAC0AuDlAAC2AuFpAAC4AABuAAAmAuJZAACwAuNlAuMjAAAUAABcAADQAu4FAuthAuSnAADmAucXAuVlAAAOAuXZAAAIAubTAuafAAD4AACYAAAWAusfAurTAugZAADsAuibAADwAukjAADkAumdAADuAuolAADoAuqpAABgAABuAAAWAACEAuzXAuwZAAAIAuylAAAOAADMAu3lAu2jAAAUAADEAADIAAAKAAAAAxUDAwnFAvyBAvRXAvAlAAAOAvCZAAAIAvMVAvJhAvGfAABAAvITAABIAAGEAvLTAABIAADYAvQfAvPhAABAAADMAACYAvjVAvUTAABIAvejAvXZAACQAvZlAAAUAvdhAvcfAABAAAGEAADQAvihAvhfAABAAADUAABcAvthAvmfAABAAvsjAvpZAACQAvrlAAAUAACYAAC-AvxlAvwjAAAUAADEAADIAwUlAwFZAv2XAAAIAv4jAAAUAwAVAv7hAACWAv_TAv-fAAGEAAAmAABcAwEfAwDTAAGEAAAWAAC-AwTVAwIXAAAOAwSTAwLnAAHaAwRhAwOfAAAuAwQjAAAUAAEUAAFsAAAkAAHSAwmhAwfZAwYXAAAIAweVAwdTAwcfAAAuAACqAAEWAAG-AwlVAwkTAwjfAAAuAACqAACmAAHSAAFuAxNZAw-lAw9BAwyfAwtVAAEMAwvXAAAIAwxTAAGEAAAWAw0XAAAIAw6VAw3jAAAUAw5TAABIAADUAw8jAAAUAAC-AAAKAxMBAxJVAxIfAxDjAACQAxFTAABIAxHXAAAIAAE0AAGAAxLXAAAIAAF8AAAKAxTVAxSTAxRBAABIAAAKAAE4AAHgAySVAx9hAxwZAxllAxaXAAAIAxkBAxjFAxeTAADaAxgjAAAUAxifAABAAADUAAACAAAAAxvfAxoXAAAIAxuTAxtBAxsFAABAAAACAAAAAAEiAAGSAx8TAx3fAx2BAx1FAABAAAACAAAAAx7lAx6jAAAUAAEuAAGSAAEkAyRlAyIZAyHfAyCXAAAIAyETAAGEAyGjAAAUAABcAAAmAyQTAyPfAyMXAAAOAyOnAAHaAAFaAAAmAAEkAAFcAymZAyflAyeTAyXXAAAIAyZfAAGEAydFAycjAAAUAAC-AAACAAAWAylhAykfAyjXAAAIAADWAAGSAAFcAACwBIZJA6ITA1zHAysBAAA-A0GfAzPVAywDAAByAyyLAAAWAzANAy1hAAAmAy3FAAAyAy5ZAABKAy7lAAB2Ay_XAy-jAADUAAGgAAF2AzEhAzDFAAF4AAACAzGZAABKAzIlAAB2AzOFAzNXAzMjAADUAABoAADgAAACAzjhAzSNAAAmAzUFAAF4AzWZAABKAzeDAzZLAABWAzdXAzcjAADUAABiAAA2AziXAzhjAADUAAIUAAE6AzlZAABKAz5LAzoDAABWAzyFAzrNAAAyAztlAAB2AzxXAzwjAADUAABoAADgAz2XAz1lAAB2AACWAz4lAAB2AACUA0BNAz8FAAAyA0AXAz_jAADUAABiAAA2A0FXA0EjAADUAABiAAA2A0uDA0JVAAByA0LLAABWA0ZNA0OFAAAyA0YhA0RZAABKA0XXA0UlAABUA0WjAABcAABiAAA2AABAA0tXA0cZAAAsA0mFA0hhA0gjAAIcAABiA0ljA0klAAE-AADMAABiA0shA0rjA0qlAAE-AAIeAABiAABAAAA2A1CNA0xFAAAyA1BhA00ZAABKA0-VA03LAAAWA05lAABUA09XA08jAABcAAGiAAGmA1AlAABUAAEMAABAA1SVA1FLAAAWA1RhA1QFA1NXA1KZAAAsA1MjAAIcAAGiA1PlAADoAAGmAAACAADAA1qXA1VZAAAsA1hFA1ahA1ZjAAIcAAD8A1gLA1fjA1elAAE-AAEMAABoAADAA1pjA1oLA1nhA1mlAAE-AAEMAABAAAACAAD8A1yFA1xhA1wLA1vlAADoAADGAAA2AAEeAAE6A11ZAABKA4JVA14LAAAWA24DA2LNA18FAAFwA2EhA1_fAAAmA2BBAABIA2DlAABUAACqA2GBAABIA2KfA2JlAAB2AADoAABAA2NBAABIA2ffA2YFA2RhAAAuA2TlAAB2A2XXA2WjAADUAABoAADgA2alAAB2A2eXA2djAADUAAAaAAAEA2vFA2ohA2nlA2kXAACUA2mjAAIIAAEUAACqA2uXA2tjA2slAAE-AACqAABoAAIKA23jA22hA21XA20lAAE-AACqAAAEAABAAAAaA3kNA3LhA28fAAAmA3GBA2_lAABUA3FjA3CFAAAKA3EXAABcAAFyAAAQA3KjA3JXAABcAAFyAAAQA3bFA3OBAAAKA3UfA3TXA3SjAADUAAAQAAFyA3ajA3ZXA3YlAAE-AACqAAFyAAAQA3jlA3efAAB2A3iBA3hXAAE-AAFyAABAAADoA38hA37FA3uBA3plAABQA3tjA3sXAAGUAAFyAAAQA30fA3zXA3yjAADUAAAQAAFyA36jA35XA34lAAE-AACqAAFyAAAQAAACA4IjA4HXA4AfAADUA4GBA4FFA4ElAAE-AAFcAAACAADAAAFyAAAQA6HDA4-NA4dhA4OfAAAmA4aBA4RLAAAAA4ZXA4UlAABUA4WFAAAKA4YjAABcAABiAAA2A4clAABUAACqA4nBA4gLAAAAA4iFAAAKA4mXA4llAAE-AADoAAA2A4zfA4qlAAB2A4yFA4tLAAACA4xXA4wjAADUAABiAAA2AADoA49FA42LAAACA48jA47XA46lAAE-AACqAAA2AABiAABAA5oLA5BBAAAAA5TfA5MFA5FhAAA0A5HlAAB2A5LXA5KjAADUAABoAADgA5OlAAB2A5SXA5RjAADUAAAaAAAEA5fFA5YhA5XlAAIMAACqA5eXA5djA5clAAE-AACqAABoAAIKA5njA5mhA5lXA5klAAE-AACqAAAEAABAAAAaA6GFA5_hA5yBA5xXA5ulAABQA5wjAAGUAABiAAA2A54fA53XA52jAADUAABiAAA2A5-jA59XA58lAAE-AACqAAA2AABiA6FXA6EjA6DlAAE-AADMAABiAAA2AAHgAACwBACBA8BfA6MHAAA-A7GDA6lVA6QlAAB2A6WNA6TFAAAKA6VhAAAmAADoA6gjA6ZZAAD8A6bXAADCA6fFA6ehAABAAADgAAAEA6kFA6jhAABAAABoAAAcA6nLAAAAA6vNA6qhAAAmA6sFAAAKA6ulAAB2AADoA67FA6yhAABAA66XA65jA62ZAAIWA64lAAB2AADMAABoAAA2A7FXA7EZA6_jAAIWA7DhA7ClAAB2AAAcAABoAAHgAAA2A7WNA7JhAAAmA7LFAAAKA7TVA7QLA7PlAAB2AADoA7SlAAB2AADoA7VlAAB2AADoA76LA7nVA7alAAB2A7iFA7dhAABAA7hXA7gjAAC-AABoAADgA7mXA7ljAAC-AAAcAAF6A7vFA7qhAABAA7uZA7tjAAIWAABoAACwA75XA74ZA7zjAAIWA73hA72lAAB2AAAcAABoAACwAAE6A8AFA79hAABAA7_lAAB2AAFcAAACA-HhA9AVA8FHAAA-A8ZDA8MFA8JlAABQA8LZAAFQAAGEA8SNA8PZAAFQA8RlAABUAAGEA8UZAAFQA8YXA8XlAAHeAAGEAAAEA8tLA8gNA8dlAABUA8fZAABmAAGEA8mFA8jZAABmA8llAABQAAGEA8oZAABmA8sXA8rlAADcAAGEAAAEA81NA8wlAABUA80ZA8zjAAEKAAASAAGEA8_FA88ZA85jAAGWA87lAABQAAASA8-lAABQAAGEAAACA9CHAAA-A9oDA9FLAAAAA9PNA9OjA9JFAAAKA9LZAAEKA9NlAABUAAGEAACMA9XFA9WjA9TZAAGWA9VlAABQAAGEAACMA9nXA9mZA9ljA9kbA9jdA9ilA9hnA9gpAABuAAHcAACcAAIgAAHKAABkAACMAAHgAAA2A9uNA9tZA9slAABUAAC2AACwA90FA9zZA9ylAABQAAC2AACwA-GLA-FZA-EXA-DjA-CbA-BdA-AlA9_nA9-pAABuAAC4AAFkAAC2AAC0AAFGAAFqAAE6AACwAAACA_PVA-KHAAA-A-mNA-NFAAAKA-RDA-QZAAFQAADsA-VLA-UZAABmAADsA-lXA-kZA-jbA-ijA-hdA-glA-fnA-epAABuAABgAAGcAADoAADuAAGgAAHOAADsAAHUA-wDA-vXA-qZAAFQA-uFA-tlAAHeAAGEAADsAAD-A-8LA-7XA-4FA-1ZAABmA-3lAADcAAGEA-6ZAABmAADsAAD-A_OFA_NjA_MXA_LZA_KbA_JdA_IlA_HnA_GpAABuAAHiAABsAAFcAAHkAAD2AAHAAAD-AABoAAACA_pLA_SDAAAAA_oFA_VHAAA-A_XNAAAKA_nXA_mZA_lbA_kdA_jjA_ilA_hnA_gpAABuAAC4AABsAAC2AABoAAC0AAD2AACwAAD-AAAuBABNA_sFAAAKBAADA_vHAAA-A__ZA_-XA_9bA_8dA_7jA_6lA_5nA_4pAABuAABgAACcAADoAACMAADuAABkAAA2AADsAAAuAAEGBDOfBBxHBA0FBAHNAAAyBAJhAAF4BAVLBAMDAABWBAUVBAPlAAB2BATXBASjAAC-AABoAADgAABIBApDBAgVBAZZAACwBAblAAB2BAfXBAejAAHCAABoAADgBAoXBAnjBAkZAAIWBAmlAAB2AADMAABoAAA2BAzjBAslAAB2BAyVBAxXBAwZAAIWAAG8AADgAABIAABoBBILBA3DAABWBBHVBBANBA7hAAAmBA9ZAABmBA_lAAB2AADaBBGXBBDZAABmBBFjAAC-AAA8AAFYAABIBBmNBBLhAAAmBBbDBBSVBBPZAACwBBRlAAB2AADaBBajBBVlAAB2BBZXBBYZAAIWAADaAAA2AAGYBBlVBBkXBBjjBBgZAAIWBBilAAB2AADaAAGgAAGIAABIBBwDBBvVBBuXBBrZAAAoBBtjAAHCAAA8AAFYAAFiAAACBDNZBCQLBB1VAABmBCDhBB4NAAAmBCCDBB7FAAA0BB9lAAB2BCBXBCAjAAIWAAAcAAEWAABIBCFlAAB2BCPFBCODBCJNAAACBCNXBCMjAAIWAABoAADgAABIAADoBCsNBCThAAAmBChDBCeFBCXVAAFABCZlAAB2BCdXBCcjAAIWAAIiAAA2BCglAAB2AADoBCrVBCklAAB2BCqFBCpXBCojAAIWAAASAAEWAADoAABIBDEFBC5DBCwlAAB2BC4XBCzjAAIWBC3VBC2hAAIkAABoAAIiAAEWBC7lAAB2BDDhBDCVBDBXBDAjAAIWAAASAAEWAABIAAFcBDMDBDHlAAB2BDLXBDKjAAIWAAAcAAEWAAACAACmBFiHBEdDBDsNBDdVBDUFAAAyBDchBDXLAABWBDZZAACwBDblAABUAAGEAABABDfLAABWBDphBDojBDjFAAAyBDlZAAEKBDnlAABUAAGEAACMBDrFAAAyAABABEMFBEBhBD0VBDxlAADoBDzZAACwAAGEBD2LAABWBEAjBD5lAADoBD_XBD-ZBD9nAABwAACcAAGEAAA2AACMBEJVBEIXBEFZAAAoBEHlAADWAAGEAAD-BELLAABWAAEGBEaVBEZhBEQZAACwBEYjBETLAABWBEXXBEWlAADWAAGEAAFYAAA8AABABEcLAABWAAFiBFDLBFCVBEpNBEiFAAAyBEohBEllAABUBEnZAABmAAGEAABABE3FBEwhBEtlAADoBEvZAABmAAGEBE2XBEzZAABmBE1lAADcAAGEAAD-BFBhBFAXBE7ZAABmBE_jBE-lAADcAAGEAAA8AAFYAABAAABIBFhVBFchBFRNBFIlAABUBFQXBFLFAAAyBFPZBFOjAAEKAAGiAAGEAAGIBFbFBFaXBFVlAADoBFZZBFYnAABwAAGkAAGEAAGIAAACBFgFBFfNAAAyAADAAABAAABIBHmDBG3FBG2ZBF9VBFoNAAFABFshBFrlAACWAACqBF8XBFvLAABmBF7bBF6dBF5jBF4lBF3nBF2pAABuAACsAABsAACqAABoAACAAAD2AAD-BGTLBGChBGBlAAIMAACqBGENAAACBGSXBGRbBGQdBGPjBGOlBGNnBGMpAABuAACsAABsAACqAABoAACAAAD2AAD-BGlNBGkjBGXhAAEKBGjXBGibBGhdBGglBGfnBGepAABuAACsAACcAACqAACAAABkAAA2AACMBG1hBG0XBGzjBGybBGxdBGwlBGvnBGupAABuAACsAACcAACqAACAAABkAACMAAA2AAEGAACmBG_NBG-hBG9ZBG8lAABUAACqAACmAABABHlhBHkZBHTLBHSXBHRlBHGVAABmBHQbBHPdBHOjBHNnBHMpAABuAACsAAFKAAFIAACAAAA6AACqAAFYBHjVBHiXBHhjBHgbBHfdBHelBHdnBHcpAABuAACsAAFKAACqAACAAAA6AAFIAAFYAAFiAACmAABABIYVBHrLBHqZAABmAACmBIDhBICZBHxNBHwlAABUAACqBIBFBIAXBH_bBH-jBH9dBH8lBH7nBH6pAABuAACsAAGkAACqAACAAAGiAAGKAAGIAAACAACmBIXNBIWFBIVXBIUZBITbBISjBIRdBIQlBIPnBIOpAABuAACsAAGkAACqAACAAAGiAAGKAACmAAGIAABAAADAAABIBZjNBQ2LBLThBJQDBIfHAABWBI5BBIifAADABIuTBIlFAAACBInZAAGOBIplAABUBItjBIsXAAF-AAESAAB0BIwlAABUBI4XBI3ZBI0FAAACBI2jAAEKAAB0AAGEAABYBI7lAABUBJPfBJGTBI_FAAACBJFjBJCVAAEGBJEXAADUAAAMAAAgBJOXBJNjBJKFAAACBJMZAAEKAACmAAAgAAAMAACqBKGVBJtTBJUfAAEGBJgBBJXFAAFiBJZlAABUBJbHAACGBJfjBJeXAADEAAESAAB0BJqHBJjFAAAyBJllAABUBJpjBJoXAADEAAESAAB0BJslAABUAACqBKFXBJwlAABUBJ6HBJzFAAAyBJ1jAADEBJ5fBJ4ZAABmAAA4AAB0BJ8jAADEBKEBBKDfBKAFAABABKCZAABmAAA4AAB0AAAgAABYBK0BBKfHBKKfAAF0BKWTBKNFAAAyBKTXBKQZAAAkBKSjAAGGAAB0BKVlAABUAAESBKejBKZlAABUBKdXBKcZAAEKAAGEAABYAAB0BKpTBKoZBKjfAADyBKlFAAFeBKnjAAEKAAB0AACwBKxfBKwZBKtlAABUBKvjAAEKAAAYAACwBKzlAABUAAC2BLKHBLBfBLATBK5ZAADyBK7FAAAyBK_XBK-jAADUAAEOAAEQAABIBLJjBLElAABUBLIXBLHZAAEKAAEMAADGAAB0BLSZBLRTBLOfAADyBLQlAABUAACqAABIAACwBNNFBMCVBLXHAAAyBLvBBLmfBLbDAAACBLdTAAFiBLlXBLglAADcBLiZAABmBLkjAAGoAAA4AABYBLoTAAFiBLuXBLrZAABmBLtlAADcAAGEAABYBLxZAABmBMBTBL6fBL1lAACeBL5jBL4XAADUAAAGAAAeBMAjBL_XBL-lAADcAACqAAAGAAAeAACmBMuBBMLTBMGHAAAyBMIDAAACBMKZAAFeAACwBMZfBMODAAACBMQHAAAyBMYZBMTlAAFMBMXXBMWjAAIQAAAYAABYAACwBMbDAAACBMdHAAAyBMtXBMsZBMrjBMqbBMpdBMolBMnnBMmpAABuAAC4AAB6AAC2AAC0AAAiAAB0AACwAABYBMwHAAAyBMyDAAACBNMZBNLTBM8fBM7XBM4jAADUBM6lAAGEAAAgAAEQBNKXBNJjBNIbBNHdBNGlBNFnBNEpAABuAACsAAB6AACqAAC0AAFOAAB0AAEQAABIAACwBPrBBOaTBNlHBNSDAABWBNUVAACGBNefBNbXBNYZAAAkBNalAACqAACWBNdlAACqAACUBNkXBNhZAAAkBNjlAAEWAACWAAHEBNxDBNqfBNplAAHyAADoBNsZAAGOBNwXBNvlAAHoAADoAAIaBN9VBN2fBN1lAACeAADoBN8lBN5XAADcBN7ZAABmAAIaAADoBOTXBOEfBODZBOClAAGEAADoAACwBOSZBORbBOQdBOPjBOOlBONnBOMpAABuAABgAAB6AADoAAB0AAC0AAHGAACwBOZlBOYZBOXfAAGEAAHEAAAoAACUBPKfBOhDBOeHAABWBOglAAHyAADoBOvVBOqHBOpXBOmZAABmBOojAAG2AAA4AABYBOuXBOtlAADcAADoAABYBO5HBO4XBO3jBO0ZAAEUBO2lAACqAACWAAIGAABYBPJXBPIZBPHjBPGbBPFdBPElBPDnBPCpAABuAABgAAIEAADoAAC0AAAiAAIGAACwAABYBPWVBPTHBPSXBPPZAABmBPRlAADcAAGEAABYBPVZAABmAADsBPqDBPZHAABWBPpXBPoZBPnbBPmdBPljBPklBPjnBPipAABuAABgAAB6AADoAAB0AADuAAAiAADsAABYAAAuBQNHBQCVBP5TBP4fBPxDAABWBPzlAACeBP3XBP2jAADUAADeAADiAABABQBXBP8ZAABmBQAjBP_lAADcAADaAAA4AABYBQEDAABWBQMXBQLTBQKfBQJjAADUAADeAABAAABIAAEQBQfTBQefBQTVBQSlAACeAADoBQXXBQWjAADUAADeBQdDBQclBQbZAAGEAAAGAAAMAAEQAABABQ1XBQ0fBQzZBQkVAABmBQyDBQxjBQwbBQvdBQulBQtnBQspAABuAABgAABMAADoAACAAAAiAADeAABIAACmAABAAABYBWgBBT1fBSYTBRRFBQ8hAABABQ-HAAAyBRIVBRBDAABIBRDZAAFeBRHXBRGjAADUAAAQAAFyBRKZAAFeBRQDBRPXBROjAADUAABiAAA2AACwBRpHBRUhAAF0BReDBRXVAABIBRZZAACmBRdXBRcjAADUAABiAAA2BRkXBRhZAAAkBRjjAADUAAGgBRoVBRnlAACqAAF2AAA2BR9hBRsZAADyBR0DBRvVAABIBRzXBRyjAADUAABiAAA2BR8VBR3dAAD0BR7jBR6XAADUAAFyAAAQAACwBSJDBSAVAABIBSIXBSDjAADUBSHZBSGlAAGEAADoAABiAAA2BSTVBSSjBSNXAADUBSRlBSQZAAGEAAFyAADoAAGgBSXXBSWjAADUAAGgAAA2BT0VBTDDBSkZBSdFAAFABSfHAACwBShhAAEYBSjlAAEMAADoBSuhBSnFAABABSpHAAF0BStXBSsjAADCAAA4AABYBS2FBS1XBSylAADGBS0jAADCAAA4AABYBS-HBS9XBS6lAACqBS8jAADCAAA4AABYBTCXBTBjAADCAAA4AABYBTRHBTGhAAF0BTIFAAAyBTQjBTLlAACqBTPXBTOZAAEUAAHIAABYAAGgBTZhBTYZBTVlAABUBTXjAAEKAAASAAEkBTjFBTiZBTdlAAFMBThXBTgjAAIQAAASAABYAAEkBTzXBTyZBTxbBTwjBTvdBTulBTtnBTspAABuAABgAAGcAADoAAH-AAGgAAAiAAEkAABYAAAWBVRTBUWHBT5FAAAyBUHVBT8DAABIBUGhBUDXBUAZAAAkBUCjAAGGAAB0BUFlAABUAAESAAA0BUVXBUKZAAAkBUOhBUNjAAGGAABiBUUDBUTjBUSlAAEWAACYAABiAAA0AAA2BVADBUZVAABIBU_XBUoFBUhhBUelAABUBUgZAAFeAACYBUjZAAFeBUnjBUmlAAHuAACYAABiBUwhBUvjBUsZAAEKBUulAABUAACYAAB0BU-ZBU9bBU8dBU7jBU6lBU5nBU4pAABuAABgAAB6AADoAAB0AAHwAABkAAH0AAA2BVEhBVDlAABUAAGSBVQFBVHZAAFeBVPjBVOVBVNXBVMlAAHuAAGSAAFyAACwAAAQAAA0BWfVBV6DBV5XBVaFBVXZAAE8BVZlAAG0AAGEBViHBVdZAAAoBVhjBVglAADWAAGEAAA4BVqhBVpjBVmZAAEKBVolAABUAAGEAAB0BV4ZBV3bBV2dBV1jBV0lBVznBVypAABuAABgAAB6AADoAAB0AADuAAAiAADsAABYBWIHBWFhBWEjBV_lAABUBWDXBWCZAAEKAAGEAABYAAB0BWHFAAAyAAA0BWejBWNhBWMlAABUAAGSBWdFBWcXBWbZBWabBWZdBWYlBWXnBWWpAABuAAIAAAB6AAGSAAH-AAAiAAEkAABYAAA0AAB0AAAWBZiDBYbVBXOHBWlFAAAyBW5hBWyTBWpfAAEEBWrZAACwBWtlAABUBWxXBWwjAAEAAAB0AAESBW4XBW1ZAAAoBW3jAAEAAAA4AABYBXFTBXEfBW9lAAC2BXDXBXAZAAAoBXCjAADUAADeAADiAABABXNXBXIZAAAoBXMjBXLlAADWAADaAAA4AABYBXkFBXRZAAFABXjTBXafBXVhAAAuBXZXBXYjAADUAAAeAAAGBXijBXhXBXehAAC6BXglAAG0AACqAAAGAAAeAACmBX8hBXzTBXufBXpZAADyBXtjBXsXAADUAAAGAAAeBXyjBXxlAABUAACqAAB0BX7ZBX2lAABUBX6XBX5jAAEKAAAgAAAMAACmBYITBYHfBYGjBYBXAADUBYFlBYEZAAGEAAAGAAAMAADeAABABYaXBYZfBYYjBYXZBYWbBYVdBYUlBYTnBYSpAABuAABgAABMAADoAACAAAAiAACmAADeAABAAABYBY_HBY0hBYzTBYofBYhZAADyBYjFAAAyBYnXBYmjAADUAABiAAA2BYyXBYrFAAAyBYxjBYuZAAEKBYwlAABUAACYAAB0AAA2AAAWBY2FAAAyBY-TBY9fBY8XBY7jAADUAADeAAA2AABAAAAWBZhTBZMfBZLZBZEhAADyBZGlAAGEBZKXBZJjAADUAAAgAAAMAAHSBZgjBZflBZQhAABUBZeFBZdXBZcZBZbbBZadBZZnBZYpAABuAACsAAB6AAHsAABkAAHSAAA2AABAAACqAAB0AAAWAAAABiFLBfMBBcXTBa-fBZ_DBZqVAABIBZsHAABWBZulAAHyBZ2FBZxhAABABZ1jBZ0XAADUAADgAABoBZ-hBZ5ZAAGOBZ9XBZ8jAADUAAAaAAAEAADoBaVHBaCVAACGBaOFBaFhAABABaHZAACmBaJlAACqBaNXBaMjAADUAABoAADgBaUXBaRZAAAkBaTjAADUAAIUAAE6BanVBaYlAACeBagFBabhAABABafXBaejAADUAABoAADgBamhBalXBakjAADUAAAcAAF6AADoBazFBaqhAABABayZBatlAAGEBaxXBawjAADUAABoAADWAACwBa9XBa2jAADUBa8ZBa7hBa6lAAGEAAAcAABoAAAaAAE6BbYHBbBDAABWBbXhBbEVAACGBbOFBbHlAADoBbNXBbKZAAAkBbMjAAGUAAB0AAESBbWXBbRZAAAkBbVjBbUlAAEWAAGCAAB0AAE6AAAmBb0FBbzhBbmDBbdlAAIMBbfVAABIBbljBbiZAABCBbkXAAGUAAESAAB0BbuVBbplAAEqBbtjBbsXAAGUAAESAAB0BbyZBbxjAABCAAB0AACwAAAmBcWlBb9DBb4ZAAGOBb8jBb7XAAHoAAAEAAAaBcFVBcAZAABmBcEjBcDXAADcAAAEAAAaBcVhBcUZBcTXBcSbBcRdBcQjBcPnBcOpAABuAAHqAAB6AAB0AAC0AAFGAAE6AACwAAAmAAGABdzfBcyDBcbHAABWBcpFBcehAABABcojBchlAAGwBcnXBckVAADCBcmZAAIOAADYAABYAABoBcxZBcslAAHyBcwXBcvjAAIOAAAcAABYAAE4BdSVBdDHBc-hBc9XBc4FAABABc6ZAABmBc8jAAG2AAA4AABYBdCXBdBjAAG2AABoAABYBdPFBdGhAABABdOXBdJZAABmBdNjBdMlAADcAADYAAA4AABYBdRZAABmAAE4BdyFBdfHBdWhAABABdeXBddjBdaZAAEUBdclAACqAADYAABoAABYBdhhAABABdxXBdwZBdvjBdubBdtdBdslBdrnBdqpAABuAAICAABsAAISAAC0AAAiAABoAACwAABYAAFwBfLhBeqFBeDDBd4lAAIMBeCXBeBZBd8VAABmBd-HAABWBeAjAAHYAAB0AAGEAABYBeNVBeMXBeHZAABmBeLjBeKlAADcAAGEAAA4AABYBeZHBeYXBeTZBeSnAABwAAB6BeXjBeWlAADoAAGEAAA4AABYBepXBeoZBenjBembBeldBeklBejnBeipAABuAAC4AAB6AAC2AAC0AAAiAAB0AACwAABYBe2HBezVBeyXBevZAABmBexlAADcAAGEAABYBe1DAABWAAFwBfKZBe5VAABmBfJDBfIXBfHjBfGbBfFdBfElBfDnBfCpAABuAAHqAAB6AAGAAAH4AAAiAAB0AABYAAFwAAE4AAAmBiEFBhBhBf6HBfRDAABWBfjVBfcTBfVfAAEIBfXlAADoBfbXBfajAAECAAB0AAESBfiXBffZAABmBfhjAAECAAA4AABYBftfBfsTBfnZAADsBfrXBfqjAADUAAEOAAEQAABIBf5XBf4jBfxlAADoBf3TBf2ZBf1nAABwAAB6AAEMAABIAAB0AAEQBgQDBf9lAAIMBgPfBgGTBgFjBgCVAAAuBgEXAADUAAAMAAAgBgOXBgNjBgKVAAC6BgMZAAHYAACmAAAgAAAMAACqBgmVBgjTBgafBgVlAACeBgZjBgYXAADUAAAMAAAgBgijBghlBgeXAADcBggZAABmAAAGAACqAAB0BglZAABmAACmBhAZBg_TBgwfBgvXBgsjAADUBgulAAGEAAAgAAEQBg-XBg9jBg8bBg7dBg6lBg5nBg4pAABuAACsAAB6AACqAAC0AAFOAAB0AAEQAABIAACwBhhHBhWVBhVfBhOTBhHDAABWBhJlAACeBhNXBhMjAADUAABoAADgBhUXBhRZAABmBhTlAADcAADYAABYAAAmBhYDAABWBhgfBhfTBheXBhdjAADUAABoAAEQAABIAAAmBiDlBiCfBhvTBhmVAACeBhoZAAGEBhuDBhtjBhsXAADUAAAGAAAeAACwBiBZBhyVAABmBiADBh_jBh-XBh9bBh8dBh7nBh6pAABuAAH8AABsAACAAAAiAABYAABoAABIAACmAAAmAAFuAAAKBlZHBkOVBjZDBi4fBiXTBiMBAABIBiQhBiPFAAAuAAAKBiSlAAC2BiWXBiVjAADUAABoAADgBijBBiiXBibZAAAoBidlAACqBihhBigjAADCAAA4AADYAABYBi3FBiuhBitXBioZAAAoBiqlAACUBisjAAC6AAA4AABYBi2XBixZAAAoBi1jBi0lAADWAADYAAA4AABYAAAKBjYhBjLFBjEXBi9ZAAAoBi_lAACUBjDTBjCjAAC6AAB0AAGEBjKTBjHZAACwBjJlAADoAAESAABYBjXBBjOTAABIBjWXBjRZAAAoBjVjBjUlAADWAAGEAAA4AABYAAAKAAAmBkNBBj6hBjpTBjoFBjffAABABjhlAADoBjnXBjkZAAAkBjmjAAGUAAB0AAESAAACBjtfBjsFAABAAAACBj5XBj4FBjzZBjynAABwAAB6Bj3jBj2lAADoAAGEAAA4AAACAABYBkMfBkDTBj-lAACqBkCXBkBjAADUAABoAADgBkLjBkGlAACqBkKXBkJZAAEUAADYAABYAABoAAAmAAAABlYTBkzBBkifBkbhBkUFAABABkWZAACmBkaXBkZjAADUAABiAAA2BkhXBkeZAAAkBkgjAADUAABiAAA2BkyXBkxhBkmZAAAkBkqFBkplAADSAACYBkwDBkvjBkulAAEWAACYAABiAAACAAAmAAA2BlHfBlAhBk_FBk4ZAADsBk-DBk9XBk8jAADUAABiAAA2AAAAAAAKBlGXBlFFBlEjAADUAABoAAAKAAA2BlXDBlWFBlVhBlUXBlPZBlOnAABwAAB6BlTjBlSlAADoAACYAABiAAA2AAAmAAAKAAAAAAAWBoRDBm8BBmHVBlsfBlfTAABIBlrXBlijAADCBlmFBllhAABAAABoBlqZBlplAADGAAAcAAAaAABYBluTAABIBmGhBl1FBl0XBlzjAAC6AAB0AABYBmFZBmEXBmDjBmCbBmBdBmAlBl_nBl-pAABuAAHqAAB6AAGAAAH4AAAiAAB0AABYAAE4AAAmBmZFBmYTBmRhBmMfAABABmQXBmPjAAGUAAB0AAA2BmXXBmWfBmVjAADUAABoAAAmAAA2AAAWBmnfBmmXBmlTBmejAADUBmkZBmjhBmilAAGEAAAcAABoAAAaAAAWAAA2Bm7TBm6XBm5hBm4ZBm3jBm2bBm1dBm0lBmznBmypAABuAAHqAAB6AAGAAAHKAABkAAB0AAHgAAAmAAA2AAAWBoQFBnvVBnUhBnLXBnCjAAC6BnKfBnFTAAAuBnJZBnIlAACUAAAgAAAeAAB0BnTTBnOfAAAuBnSlBnRZAACWAAAGAAAMAABYBnulBntfBneTBndjBnaXAADUBncZAAGEAAAGAABoBnsZBnrjBnqXBnpbBnodBnnnBnmpAABuAAH8AABsAACAAAAiAABYAABoAACmAAAmAAFuBoPXBoEjBoDTBn0fAADUBoChBoBZBoAbBn_dBn-lBn9nBn8pAABuAACsAAB6AACqAAHsAABkAAHSAAAmAAAWBoOZBoNfBoMTBoLhBoKlAAGEAAAgAABoAAAWAAB0AAAeAAA2AAAKBpPVBowhBovBBouFBoXfAABABotjBoeTBobXAAGUBodZAABCAAFyBosXBorZBoqbBopdBoolBonnBompAABuAAIAAAB6AAGSAAH-AAAiAAEkAABYAAB0AAACAAAABpOBBpNFBpMfBpLjBo8TBo3XAADUBo7lBo6ZAAGEAAFyAADgBpKXBpJZBpIbBpHdBpGlBpFnBpEpAABuAAHiAABsAAFcAAH-AAAiAAEkAABYAABoAAAmAAACAAAABpjFBpiBBphTBpahBpZZBpWfAABABpYlAADaAAGSAACwBpgjBpfXBpefAADUAAAmAAA2AABoAAAWAAAAAAACCgiPCKxJB5oNBxHLBt0HBq9DBqAVBptFAAACBpvBAAAABpxTAAAWBp5hBp0jAABoBp2XAAA2Bp4fAAAmAADUBp7ZAACwBp_fBp-lAAGSAADaAABABqghBqDBAAAABqFFAAACBqHfAAAmBqJjAABoBqZTBqMXAABYBqOZAAEkBqQbAAAiBqSdAAH-BqUlAAFcBqWnAABsBqYpAAHiAABuBqfXBqclAADgBqeZAAFyAAGEAADUBqiBAAAABqkFAAACBq8fBqnjAAB0Bq3TBqqXAABYBqsZAAEkBqubAAAiBqwdAAH-BqylAAGSBq0nAAB6Bq2pAAIAAABuBq7XBq6ZAAFyAABCAAGUAABABsTBBrAFAAAKBriVBrDXAAA2BrPjBrGZAAAeBrIfAAB0BrKTAAAWBrMhAABoBrOlAAAgAAGEBrRTAAAWBrhfBrUhAAAmBrWZAAHSBrYbAABkBradAAHsBrclAACqBrenAAB6BrgpAACsAABuAADUBr-hBrllAAFuBrnfAAAmBr3TBrqZAACmBrsjAABoBruXAABYBrwbAAAiBrydAACABr0nAABsBr2pAAH8AABuBr5jAABoBr9XBr8ZAAAGAAGEAADUBsIXBsBTAABYBsHfBsElAAAMBsGZAAAGAACWAAAuBsSjBsLfAAB0BsRTBsOZAAAeBsQlAAAgAACUAAAuAAC6BtJVBs4FBsrfBsYTAAAWBsaXAAA2BschAAAmBseZAAHgBsgjAAB0BsibAABkBskdAAHKBsmlAAGABsonAAB6BsqpAAHqAABuBstXAAA2BsvTAAAWBs3jBsyZAAAaBs0hAABoBs2lAAAcAAGEAADUBs6TAAAWBtChBs9XAAA2Bs_fAAAmBtBjAABoAADUBtIfBtFXAAA2BtHjAAB0AAGUAABABtlfBtkTBtNhAAAmBtfFBtQZAAE4BtSXAABYBtUjAAB0BtWbAAAiBtYdAAH4BtalAAGABtcnAAB6BtepAAHqAABuBthXAABYBtjjAAB0AAC6AABIBtzTBtoXAABYBtyjBtvFBtsZAAAaBtulAAAcAADGBtxhAABoAABAAADCAABIBvAVBt3TAAAWBudBBuKfBt7DAAAABt9FAAAKBt_hAAAmBuBXAAA2BuHZBuEjAABiBuGlAACYAADoBuJnAAB6AABwBuShBuNXAAA2BuPFAAAKBuRjAABoAADUBuUFAAAKBucZBuXDAAAABuZXAAA2BubjAABiAADUAADsBuvfBugXAAA2BuihAAAmBuuZBurFBumDAAACBuojAABiBuqlAACYAAEWButlAACYAADSAAAkBu3hBuyXAAA2Bu2ZBu1jAABiAADUAAAkBu_FBu-ZBu7XAAA2Bu9jAABiAADUAACmAABABv2DBvDBAAAABvXhBvGfAAAmBvQTBvJjAABoBvPlBvMXAABYBvOZAADYAAEUAACqBvWlBvTXAADgBvVjAABoAADUAACqBvpTBvmfBvbXAABYBvdFAAACBvjZBvgjAAA4BvilAAGEAADoBvlnAAB6AABwBvoFAAACAABABvrFAAACBv1fBv0lBvvXAAESBvzZBvyjAAB0AAGUAAAkAADoAABABwYfBv5hAAAmBwHFBv8BAAAKBwGTBv_XAABYBwFZBwCjAAA4BwElAAGEAADWAAAoAABIBwPXBwKTAABYBwOZBwNlAAESAADoAACwBwXZBwWlBwTTAAGEBwVjAAB0AAC6AACUAAAoBw6TBwvBBwcFAAAKBwmhBwfXAABYBwlZBwijAAA4BwklAADYAADWAAAoBwoXAABYBwuZBwtlBwsjAAA4AAC6AACUAAAoBwxXAABYBw5ZBw4lBw1hAADYBw3jAAA4AADCAACqAAAoBxGBBxDhBxClBw_XAADgBxBjAABoAADUAAC2BxFFAAAKAAAuAABIB0BBBxKFAAAKByOhBxvHBxOlAAFuBxQfAAAmBxkTBxTZAACmBxjVBxWDAABIBxYjAABoBxaXAABYBxcbAAAiBxedAACABxgnAABsBxipAAH8AABuAABmBxuVBxtZBxoDAACwBxqjAAAeBxsXAAAGAADUAAGEAACeBx7VBx6DBxzfAAAmBx1TAABIBx3XAAEQBx5jAABoAADUAABWBx9fAAAmByFTByAXAABYByEZByDlAADYAADcAABmByNDByMlByJXAADgByLjAABoAADUAACeAABWBzWHBzBDBysVByTZAACwByVTAABIBylfByYXAAEQByajAAB0BycbAAFOByedAAC0ByglAACqByinAAB6BykpAACsAABuBynXAAEQByrjByqlAAAgAAGEAADUBywTByvZAACmAABmBy6fByzjAAB0By1lAACqBy5XBy4ZAAAGAABmAADcBzAlBy9jAAAgBy_XAAAMAADUAACeBzVlBzEfAACqBzOTBzHXAAAMBzJjAAAgBzNVBzMZAACmAAHYAAC6BzQjAAAgBzUVBzTXAAAMAADUAAAuAAIMB0ADBzvVBzmfBzbXAAEQBzdjAAB0BzllBzgTAABIBziZAAEMBzknAAB6AABwAADoBzoTAABIBzuZBzrXAAEQBztjAAEOAADUAADsBz3TBzyXAABYBz2ZBz1jAAA4AAECAABmBz_fBz-lBz7XAAESBz9jAAB0AAECAADoAAEIAABWB23TB1cfB0FhAAAmB0nFB0cHB0JZAAE4B0bVB0MDAAFwB0OXAABYB0QjAAB0B0SbAAAiB0UdAAH4B0WlAAGAB0YnAAB6B0apAAHqAABuAABmB0gVB0fDAAFwAABWB0iXAABYB0mZB0llAAGEAADcAABmB1PDB1GVB07HB0sXAABYB0uZAACwB0wjAAB0B0ybAAAiB00dAAC0B02lAAC2B04nAAB6B06pAAC4AABuB09XAABYB1DZB1AjAAA4B1ClAAGEAADoB1FnAAB6AABwB1IXAABYB1OZB1LjAAA4B1NlAAGEAADcAABmB1blB1SXAABYB1UZAAGEB1aVB1ZHB1YjAAB0AAHYAABWAABmAAIMB2eDB1_VB1gFAAFwB10HB1zhB1kXAABYB1mZAACwB1ojAABoB1qbAAAiB1sdAAC0B1ulAAISB1wnAABsB1ypAAICAABuAABAB1-hB13XAABYB15jAABoB19ZB18lAADYAACqAAEUAABAB2PHB2EFB2DZAAE4AABmB2OhB2HXAABYB2NZB2KjAAA4B2MlAADYAADcAABmAABAB2VhB2SXAABYB2UjAABoAAG2B2XXAABYB2dFB2cZB2bjAAA4AAG2AABmAABAB22HB2pFB2iZAAE4B2olB2lXAABYB2njAAAcAAIOAAHyB21hB2sjAABoB20lB2vXAABYB2zVB2yZAADYAAIOAADCAAGwAABAAABWB4RfB34HB3dFB28lAAGAB3WDB3PVB3AhAAAmB3CZAACwB3EXAAE6B3GbAAFGB3IdAAC0B3KjAAB0B3MnAAB6B3OpAAHqAABuB3VZB3SjAAAaB3UXAAAEAADcAABmB3cZB3ZjAAAaB3bXAAAEAAHoAAGOB3fhAAAmB3tDB3mVB3jZAACwB3ljAAB0AABCB3slB3pjAAB0B3rXAAESAAGUAAEqB33lB32VB3xjAAB0B31ZB30XAAESAAGUAABCAABIAAIMB4QDB37hAAAmB4PVB4GFB3_XAAE6B4FZB4CjAAB0B4ElAAGCAAEWAAAkB4OlB4JXAAESB4NZB4MjAAB0AAGUAAAkAADoAACGAABWB5RDB48HB4rVB4gFB4XXAAE6B4fjB4aZAAAaB4chAABoB4elAAAcAAGEAADUB4qhB4jZAACwB4plB4mXAADWB4ojAABoAADUAAGEAABAB47lB40FB4vhAADoB4xXAAF6B4zjAAAcAADUB46hB43XAADgB45jAABoAADUAABAAACeB5QVB5FFB5AXAAE6B5EZB5DjAAIUAADUAAAkB5PhB5OZB5NlB5KXAADgB5MjAABoAADUAACqAACmAABAAACGB5nVB5mHB5llB5eFB5XhAADoB5dZB5aXAAAEB5cjAAAaAADUAAGOB5khB5hjAABoB5jXAADgAADUAABAAAHyAABWAABICCWLB8tBB5sDAAAAB60VB6RHB5wTAAAWB6GfB5zjAAB0B51lAACqB6FhB54FAABAB56XAAA2B58ZAAHSB5-bAABkB6AdAAHsB6CnAAB6B6EpAACsAABuAABUB6IZAAHSB6QhB6PlB6MXAAAMB6OjAAAgAADUAAGEAADyB6dhB6cFB6VTAAAWB6XfAABAB6ZXAAA2B6bjAADeAADUAAAyB6fTAAAWB6rfB6iXAAA2B6qFB6ljAAB0B6pZB6olAACYAABUAAEKAAAyB6zZB6yFB6vXAAA2B6xjAABiAADUAAAyAADyB8CHB7tFB7WhB7LTB66XAABYB68fAABAB6-jAADeB7AZAACmB7CbAAAiB7EdAACAB7GlAADoB7InAABMB7KpAABgAABuB7NfAABAB7PjAADeB7VXB7SlAAAMB7UZAAAGAAGEAADUB7gTB7ZZAACmB7flB7cXAAAMB7ejAAAgAAEKAABUB7mfB7jjAAB0B7llAACqAABUB7sZB7pjAAAeB7rXAAAGAADUAADyB8BZB7wTAACmB76fB7zjAAAeB71XAAAGB75hB74lAACqAAG0AAC6B8AhB79XAAAGB7_jAAAeAADUAAAuAAFAB8sFB8ZhB8OTB8HXAABYB8NZB8KjAAA4B8MlAADaAADWAAAoB8QfAABAB8YlB8TXAADiB8XZB8WjAADeAADUAAAoAAC2B8hTB8cXAABYB8gZB8fjAAA4AAEAAAAoB8rfB8qZB8plB8mXAAESB8ojAAB0AAEAAABUAACwAAEEAAAyB_ZfB9-TB8xVAAAWB9XDB9KHB81jAAB0B9HhB84FAAA0B86XAABYB88ZAAEkB8-bAAAiB9AdAAH-B9ClAAGSB9EnAAB6B9GpAAIAAABuB9JlAAGSAABUB9OhB9NFAAA0AAAyB9QjAAB0B9WlB9TXAABYB9VZAAGEAAEKAABUB9ZXAABYB95FB9yHB9rhB9eZAADsB9gbAAAiB9idAADuB9kjAAB0B9mlAADoB9onAAB6B9qpAABgAABuB9tjAAB0B9xZB9wlAAGEAABUAAEKB94ZB91jAAA4B93lAAGEAADWAAAoB99ZB98lAAGEAAG0AAE8B-6HB-RDB-OhB-DFAAA0B-NZB-GjAAAQB-IVAACwB-KXAAFyB-MlAAGSAAHuAAFeB-QlAAGSAABUB-5VB-UXAAA2B-sFB-lhB-YZAAH0B-abAABkB-cdAAHwB-ejAAB0B-glAADoB-inAAB6B-kpAABgAABuB-njAAB0B-rZB-qlAACYAABUAAEKB-0hB-zZB-wjAABiB-ylAACYAAHuAAFeB-4lB-3ZAACYAAFeAABUAABIB_YFB_LVB--XAAA2B_KZB_HhB_CDAAA0B_EjAABiB_GlAACYAAEWB_JjAABiAAGGAAAkB_XDB_OhAAA0B_SXB_RlAAESAABUB_WZB_VjAAB0AAGGAAAkAABIAAAyCA3TB_cVAAAWCAODCABHB_6hB_xFB_iXAABYB_kZAAEkB_mbAAAiB_ojAAGgB_qdAAH-B_slAADoB_unAAGcB_wpAABgAABuB_zZAAEkB_5lB_2XAABYB_4jAAASAAIQAAFMB_8ZAAEkCAAlB__jAAASAAEKAABUCANhCAMFCAFjAAGgCALlCAIXAABYCAKZAAHIAAEUAACqAAAyAAF0CAuZCAlhCAeFCAXHCAUXAABYCAWjAAA4AADCCAZXAABYCAdlCAcjAAA4AADCAACqCAgXAABYCAklCAjjAAA4AADCAADGCAtFCAsHCApXAABYCArjAAA4AADCAAF0AABACA2FCA1HCA0hCAzlAADoAAEMAAEYAACwAAFACB_FCBoHCBVhCBKDCBBVCA-XAAA2CBAjAAGgAADUCBDjAAGgCBJXCBGlAADoCBIZAAFyAAGEAADUCBUVCBNXAAA2CBTjCBQZAABiCBSlAADoAAGEAADUAABICBnZCBgDCBZVAACwCBfdCBcjAAAQCBeXAAFyAADUAAD0CBmVCBjXAAA2CBljAABiAADUAABIAADyCB-hCB1DCBwXCBtVAAA2CBvlAAF2AACqCB0ZCBzjAAGgAADUAAAkCB9VCB8ZCB5XAAA2CB7jAABiAADUAACmAABIAAF0CCVhCCUHCCLVCCKZCCFDAACwCCHXAAA2CCJjAABiAADUAAFeCCTDCCSZCCPXAAFyCCRjAAAQAADUAAFeAABIAAAyAABACH6hCGBFCDkBCDDHCCyTCCdXAABYCCffAABACChZAACmCCxVCCkDAABICCmjAADeCCobAAAiCCqdAACACCslAADoCCunAABMCCwpAABgAABuAABmCC0fAABACDAVCC9XCC4DAAEQCC6lAAAMCC8ZAAAGAAGECC_jAADeAADUCDClAADoAACeCDPVCDODCDHXAAEQCDJTAABICDLfAABACDNjAADeAADUAABWCDZTCDSXAABYCDYZCDVjAAA4CDXlAADaAADcAABmCDbfAABACDjDCDilCDfXAADiCDhjAADeAADUAACeAABWCE2TCEHfCD8VCDpDAAAuCD7HCDsXAABYCDuZAADsCDwbAAAiCDydAADuCD0jAAB0CD2lAADoCD4nAAB6CD6pAABgAABuAABWCEAHCD_ZAADsAABmCECXAABYCEGZCEFlAAGEAADcAABmCExDCEkVCEbHCEMXAABYCEOZAACwCEQjAAIGCESbAAAiCEUdAAC0CEWlAADoCEYnAAIECEapAABgAABuCEdXAABYCEfjAAIGCEjZCEilAACWAACqAAEUCEqHCEnXAABYCEplAADoAADcCEsXAABYCEwZCEvjAAA4AAG2AABmCE1HCE0lAADoAAHyAABWCFsHCFhDCFWVCFBXCE8lAACUCE-ZAAAoCFAfAAHEAAGECFRfCFEZAACwCFGbAAHGCFIdAAC0CFKjAAB0CFMlAADoCFOnAAB6CFQpAABgAABuCFTZAACwCFVlAADoAAGECFefCFZlAADoCFdXCFcZAAIaAABmAADcCFglAADoAACeCFpfCFoZCFlXAAIaCFnlAADoAAHoAAGOCFrlAADoAAHyCGADCF_VCF2fCFxXAAHECF1ZCF0lAACWAAEWAAAkCF6XCF5lAACUAACqCF-ZCF9lAACWAACqAAAkAACGAABWCHNVCGiBCGhHCGgDCGHZAACwCGJTAABICGZfCGMXAAEQCGOjAAB0CGQbAAFOCGSdAAC0CGUlAACqCGWnAAB6CGYpAACsAABuCGbXAAEQCGfjCGelAAAgAAGEAADUAAACAAAyCHGTCG5fCG4DCG3HCGoXAABYCGqZAACwCGsjAAB0CGubAAAiCGwdAAC0CGylAAC2CG0nAAB6CG2pAAC4AABuAAAyAAACCHFDCHEHCG9ZAACwCHDlCHAXAABYCHCjAAAYAAIQAAFMAAAyAAACCHMHCHLDCHKZAACwAAFeAAACAAAyCH5HCHiBCHhZCHSTAACmCHafCHVjAAAeCHXXAAAGCHZlAACqAADcCHglCHdjAAAeCHfXAAAGAADUAACeAABmCHsfCHrTCHmXAABYCHqZCHplAAGEAADcAABmAAFiCH4DCH3TCHwXAABYCH2lCH1ZCH0jAAA4AAGoAABmAADcAAFiAAACAAAyCJ-DCJJVCIcBCIHHCIAZAACwCICTAABICIGfCIFlAACqAABUAADyCIRfCIKjAAB0CIQlCINXAADGCIPZAAEMAAEKAABUCITTAABICIbZCIaFCIXXAAEQCIZjAAEOAADUAAAyAADyCIyHCIpTCIifCIhlAAC2AABUCIkZAACwCIolCInjAAAYAAEKAABUCIrZAACwCIxfCIwFCIvjAAB0AAEKAAFeAADyCJIfCI9TCI2jAAB0CI8lCI5XAABYCI7ZAAGEAAEKAABUCJHFCJCXCJBlAAESAABUCJGZCJFjAAB0AAGGAAAkAAAyAAF0CJjTCJMXAABYCJilCJZHCJYjCJRBAAAgCJTfAAB0CJXFCJWZAAA4AABmAABAAADECJhFCJgjCJdfAAB0CJfZAAA4AABmAADEAAAyAABUCJ9fCJyBCJpHCJolAACqAABUCJxFCJwlCJtjAAB0CJvXAAESAADEAABUAAAyCJ8FCJ7lCJ6HCJ3jAAB0CJ5XAAESAADEAACGAABUAAFiAAEGCKwHCKXBCKWlCKDfAACqCKNTCKGXAAAMCKIjAAAgCKMFCKLZAACmAAEKAAACCKVFCKQjAAAgCKUVCKTXAAAMAADUAAEGAAACAABUCKvfCKkTCKjlCKcXAABYCKeZAAGECKiFCKhjAAB0AAEKAAACAABUCKuFCKtZCKslCKpjAAB0CKrXAAESAAF-AABUAAGOAAACAADAAABWCZDTCTKBCP_fCNsHCLpDCK4VAABICLmLCLPhCK8NAADACK-FAABACLAXAAGICLCZAACmCLEbAAGKCLGjAAGiCLIdAACACLKlAACqCLMnAAGkCLOpAACsAABuCLRZAACmCLjNCLUFAAACCLWXAAGICLYbAAGKCLajAAGiCLcdAACACLelAACqCLgnAAGkCLipAACsAABuCLllAACqAABUCLoZAACmAABmCMZFCMSNCLthAABACLvZAACmCMBLCLyVAAFiCL0XAAFYCL2jAAFICL4bAAA6CL6dAACACL8lAACqCL-nAAFKCMApAACsAABuCMDXAAFYCMFlAACqCMRVCMIbAAA6CMKdAACACMMjAAFICMOnAAFKCMQpAACsAABuAABmCMUhAABACMWZAACmCMYlAACqAABUCMbZAACmCNVVCNALCMvNCMghAAEGCMiXAAA2CMkjAACMCMmbAABkCModAACACMqlAACqCMsnAACcCMupAACsAABuCMxjAACMCM_hCM0XAAA2CM2bAABkCM4dAACACM6lAACqCM8nAACcCM-pAACsAABuAAEKCNShCNRNCNEXAAD-CNGbAAD2CNIdAACACNKjAABoCNMlAACqCNOnAABsCNQpAACsAABuAAACCNUlAACqAAIMCNrNCNohCNZXAAD-CNnLCNcbAAD2CNedAACACNgjAABoCNilAACqCNknAABsCNmpAACsAABuAABmCNqlAACqAACWAAFACOyDCONLCNwVAABICN2hCNzFAABACN1NAADAAAAyCOCNCN5FAAACCN7XAAGICOBlCN-ZAAGECOAnAAGkAABwAADoCOMlCOFXAAGICOLFCOIZAAGECOKjAAGiAAEKAAAyAABUCOPVAABICOpNCOcFCOThAABACOVXAAFYCObZCOYjAAA8COalAAGEAADcAABmCOkhCOfXAAD-COjZCOilAAGEAADcAABmCOolCOnZAAGEAABmAADoCOxFCOshAABACOwlCOvZAAGEAABmAABUAAAyCPkNCPFFCO4VCO3LAAFiAABWCO6hAABACPEZCO9jAAA8CPDLCPAXAAFYCPClAAGEAADWAABWAACwCPRhCPKVCPJLAAEGAABWCPMXAAD-CPQZCPPlAAGEAADWAAAoCPfVCPeLCPVjAACMCPdlCPYXAAA2CPaZAAGECPcnAACcAABwAADoAABWCPjlCPiZAAGEAACwAADoCP0VCPzLCPqhCPpFAABAAAAyCPsjAACMCPyFCPxZCPwlAAGEAABUAAEKAAAyAABWCP-FCP3hAABACP9LCP8ZCP7lAAGEAABUAACwAABWAAAyCRdHCQCZAACmCRALCQlNCQOFCQHDAAACCQNlCQKXAAEWCQMjAAAcAAIWAAB2CQaDCQZlCQShAAFcCQUVAABICQWXAAEWCQYjAAASAAIWAAB2CQklCQdXAAEWCQjjCQgVAAIiCQihAABoAAIkAAIWAAB2CQ_hCQyDCQpVAABICQxlCQsFAADoCQuXAAEWCQwjAAASAAIWAAB2CQ2FCQ1lAADoAAB2CQ-VCQ9lCQ6XAAA2CQ8jAAIiAAIWAAB2AAFAAAAmCRcVCRPhCROlCRFFAADoCRHDAABICRNNCRKXAADgCRMjAABoAAIWAAACAAB2CRbNCRSDAABICRaFCRZlCRWXAAEWCRYjAAAcAAIWAAB2AAA0AAAmAABmCSbFCSILCRrNCRiDAAACCRkVAAFiCRmXAAFYCRqZCRpjAAA8AAHCAAAoCSHhCR4DCRvVAABICRxXAAGICRzjAAGgCR3ZCR2lAADaAAB2AAIWCSCVCR7jAAGYCSBlCR-XAAA2CSAZAADaAAIWAAB2CSGZCSFlAADaAAB2AACwAAAmCSaDCSLVAABICSTNCSOXAAFYCSSZCSRjAAA8AAC-AABmCSZhCSYZCSXlAADaAAB2AABmAAAmAABWCTJNCTIhCS9LCSqDCShjAABoCSplCSkVAABICSmXAADgCSoZAAG8AAIWAAB2CS0VCStXAAA2CSvjAABoCSzZCSylAADMAAB2AAIWCS8ZCS7lCS4XAADgCS6jAABoAAHCAAB2AACwCTHDCTAVAABICTGlCTDXAADgCTFjAABoAAC-AAB2AABWAAF4AAAyCXMfCVHhCUAVCTnLCTQNAAEGCTmFCTTDAAAuCTlHCTWZAADsCTYXAAA2CTabAABkCTcdAADuCTejAACMCTglAADoCTinAACcCTkpAABgAABuAAA-AAAKCT_DCTqFAAAuCT-HCT9NCTuXAAD-CTwZAACwCTybAAD2CT0dAAC0CT2jAABoCT4lAAC2CT6nAABsCT8pAAC4AABuAAAKAAA-AAAACVGHCUrNCUiDCUXLCUGFAAACCUIjAABoCUKXAAD-CUMZAAHACUObAAD2CUQdAAHkCUSlAAFcCUUnAABsCUWpAAHiAABuCUZXAAD-CUdFCUcZAADsAABmCUhZCUglAAGEAADcAABmCUkXAAD-CUqZCUnFAADsCUplAAGEAAHeAAFQCVFFCVCDCU_LCUwXAAHUCUyZAADsCU0bAAHOCU2jAAGgCU4dAADuCU6lAADoCU8nAAGcCU-pAABgAABuCVBZAADsAABmCVEZAADsAAFQAAAKAAA-CWPVCWOHCVpDCVkNCVfFCVOLAAACCVQZAACwCVSXAAE6CVUjAAFqCVWbAAFGCVYdAAC0CValAAC2CVcnAAFkCVepAAC4AABuCVhZAACwCVjlAAC2AABQCVmZAACwCVolAAC2AABUCWNLCWENCV9FCVuXAAA2CVwZAAHgCVyjAACMCV0bAABkCV2dAAHKCV4lAAIgCV6nAACcCV8pAAHcAABuCV_jAACMCWDZCWClAAGEAABQAAGWCWGjAACMCWMFCWLZCWKlAAGEAABUAAEKAAAKAAAAAAA-CXLHCW4DCWlLCWeNCWVFAAACCWZZCWYlAAGEAABQCWdjCWclAAASAABQAAGWCWklCWhZAAGECWjjAAASAAEKAABUCWzNCWuFCWtZCWqXAAAECWslAAGEAADcAABmCWyZCWxlAAGEAABQAABmCW3lCW2ZAAGEAABmAABUCXGFCXBNCXAZCW9XAAAECW_lAAGEAAHeAAFQCXFZCXElAAGEAABUAAFQCXKlCXJZAAGEAAFQAABQAAA-CZCHCYJDCX6NCXXLCXSFAAACCXWhCXVlAAFcAAB2AABACXrVCXkFCXbXAAE6CXdZAACwCXjjCXghAABoCXilAAAcAAB2AAIWCXqhCXnZAACwCXpjAABoAAIWAABACX5lCXyFCXvXAAF6CXxjAAAcAAC-CX4hCX1XAADgCX3jAABoAAC-AABAAAB2CYIhCYHFCYAVCX_lAADoAAB2CYELCYDlAADoAAB2CYGlAADoAAB2AAAKAAAmCYrVCYqLCYjNCYYFCYPXAAA2CYRZAAHgCYXjCYUhAABoCYWlAAAcAAB2AAIWCYihCYbXAAA2CYdjAABoCYhZCYglAADMAAB2AAIWAABACYphCYoFCYnlAADoAAB2AAAKAAAmAAAACZBlCY8NCYzjCYwFAAAcCYyhAABoAABACY7ZCY6XCY3FAAAECY5hAADgAABAAADCAAD8CZAFCY_hAADoAAAmAAAKAAB2AAA-CdZHCdYZCbFVCZIDAACwCaSNCZpLCZMFAAHgCZUhCZPXAAA2CZRjAABiCZTlAADMAAE-CZiBCZdfCZYjAABiCZaXAAA2CZclAACqAAE-CZfXAAA2CZhjAABiAADUCZkXAAA2CZolCZnjAABiAAGUAABQCaRBCaAfCZ1FCZujAAAaCZwhAABACZyXAAAECZ0lAACqAAE-CZ9hCZ4XAAIKCZ6jAABoCZ8lAACqAAE-CZ_lAACqAAIMCaIFCaHlCaEXAAAECaGjAAAaAADUAAB2CaQhCaPlCaMXAADgCaOjAABoAADUAAB2AAA0AAAACa0hCarBCagfCaXFAABACafLCaajAABiCacXAAA2CaelAACqAAE-AAACCaqlCajFAADoCapLCamXAAA2CaojAABiAADUAAACAAB2CazLCayFCavXAAA2CaxlAADoAAE-AAAKAAAACbEfCa5BCa4lAACqAABUCbDLCa8XAAA2CbClCbBFCbAjAABiAABcAAAKAABUAAAAAAAmCdXLCcYDCbtNCbWhCbLjAAAQCbNXAAFyCbVfCbQBAADACbSFAAACCbUlAAFcAAE-AADUCbYFAAACCbmBCbhfCbcjAAAQCbeXAAFyCbglAACqAAE-CbjXAAFyCbljAAAQAADUCbslCbpjAAAQCbrXAAFyAAGUAABQCcHhCb4FCbxlAADoCb3fCb0BAABACb2XAAFyAAE-AAB2CcGBCcBfCb8jAAAQCb-XAAFyCcAlAACqAAE-CcDXAAFyCcFjAAAQAADUAAAKCcXfCcOBCcLjAAAQCcNXAAFyAABcCcWlCcRjAAAQCcVFCcUXAAFyAABcAAAKAABUAAAmCdGNCdFBCc0fCclFCcejAAAaCcghAABACciXAAAECcklAACqAAE-CcthCcoXAAIKCcqjAABoCcslAACqAAE-CcvlAACqCczXCcyjAAEUAAIIAACUCc8FCc7lCc4XAAAECc6jAAAaAADUAAB2CdEhCdDlCdAXAADgCdCjAABoAADUAAB2AAAuAABICdWFCdPhCdOBCdLfAABACdNlAADoAAB2AABICdVfCdUBCdTlAACqAABUAABIAAAmAAFwAAAWAABKCghBCfIfCehDCeONCd_VCdoXCdhFAAE6CdjhAAEeCdlLAAA2CdnlAADGAADoCd-ZCdzFCdsjAAD8CduLAAACCdwhAABACdylAAEMAAE-Cd7hCd2LAADACd4jAABoCd6lAAEMAAE-Cd9jAAD8AAIcAAAsCeNLCeChAADACeEFAAACCeIXCeHlAAGmAADoCeMZCeLjAAGiAAIcAAAsAAAWCegFCeRhAABACefZCeWVCeVlAAEMAABUCeeLCedlCeaXAAGmCecjAAGiAABcAABUAAAWAABKAAAyCfHVCfGLCe5NCemXAAA2Ce4ZCevFCeqhAABACesjAABiCeulAAIeAAE-Ce1hCeyjAABiCe0lAADMAAE-Ce3jAABiAAIcAAAsCfFFCe8hAABACfEZCe_XAAA2CfDlCfCjAABiAABcAABUAABKAAAyAABWAAByCgAVCfthCfsZCfZLCfSNCfPXAAA2CfRjAABiAADUCfYFCfVXAAA2CfXjAABiAADUAAAyCfrDCfiFCffXCfelAACUAAB2CfhlAACWAAB2CfqNCfplCfmXAADgCfojAABoAADUAAB2AAAyAABWAABKCf_NCf-FCf9ZCf2DCfzXAAE6Cf1jAAIUAADUCf8LCf5XAAA2Cf7jAABiAADUAABWAABKAAF4AAAmCggDCgfLCgSNCgPhCgOZCgNlCgIFAAACCgKXAADgCgMjAABoAADUAAB2AABKCgRFAAACAAF4CgehCgdFCgcZCgblCgYXAAF2CgajAAGgAADUAAB2AABKAAAyAAAmAAAWAAByAAA-DCMJCwvNCoILCkTHCh6DCg9VCgqZAACwCgylCgthAAFcCgvfAAGSCgxXAADWAAAICg0TAAAWCg8XCg7fCg4FAAACCg6jAAC-AAAUAAGEAAAIChThChAlAAFcChKZChDTAAEkChFfAAAmChJXChInAAFaAAHaAAAOChMfAAAmChSXChRTChQjAABcAAAUAAGEAAAIChhZChWTAAEkChcfChZlAAGSChbjAAEuAAAUCheBAAAAChgFAAACAABAChtlChkfAAGSChsXChnTAAEiChpBAAAAChrFAAACAABAAAAICh5XChwBAAAAChyFAAACCh4TCh3jCh2fAADUAABAAAAUAADaAAAICioFCiDZCh-VAAHgCiATAAE4CiCBAAAKAABICiTlCiGBAAAKCiKVCiJXAAF8AAAICiMfAAGACiSjCiRTCiQXAAE0AAAIAABIAACQCiVBAAAKCihfCigXCibVCiajAAC-AAAUCifjCieTAADUAABIAAAUAAAICinVCimXCilTAAAWAAGEAAAIAAEMCjeBCi9lCishAAFuCi0ZCivVAAHSCixTAACmCizfAACqAAAuCi8XCi3VAAG-Ci5TAAEWCi7fAACqAAAuAAAICjNZCjAVAAHSCjMXCjDTAAAkCjLnCjGhAAFsCjKfCjJjAAEUAAAUAAAuAAHaAAAOCjdXCjcjCjVVCjSfAAC-CjUTAAAWAAGECjbhCjYTAABcCjafAAAmAAGEAACWAAAUAAAICkAXCjvVCjmhCjjlAADICjljAADEAAAUCjufCjpjAAC-CjtZCjslAACYAAAUAACQAABACj_TCj2jCjzhAABcCj1fAADUAABACj-ZCj9lCj6hAADQCj8fAAGEAABAAAAUAACQAABICkSlCkRZCkIVCkFfAACYCkHhAADMAABACkMhCkLTAADYAABICkQfCkPTAAGEAABIAABAAAAIAAAOCl7BCkWDAAAAClCVCkZFAAAKCklhCkgXCkdlAADICkfjAADEAAAUCkkZCkjlAADMAAAOAAAIClBnCk4XCkpfAACECkrTAAAWCk3ZCk2bCk1jCk0dCkzlCkypAABuAABgAADoAADuAADkAADwAADsClAlCk_ZCk8TAAAWCk-fAACYAAD4AAAIAAAOAADmCl6XCldhClMTClLZClIlAADQClKjAABcAAAUAACwClOfAAAmClcZClbnClabClZjClYdClXlClWpAABuAAC4AAC2AAC0AACSAACOAACyAACwClfFAAAKCl5ZCl4nCl3bCl2jCltTClslClnfAADUClrdClqpAABuAABgAAC0AADoCl1fCl0dClzlClypAABuAABgAADoAAC0AAAuAADkAACOAADmAACwAACuCm3TCmUfCl_VAAAWCmNXCmChAAAmCmEjAADUCmMFCmHDAAACCmLZCmKlAAGEAAAUAACQAADkCmTDCmSlCmRZAAGEAAAIAAAOAACuCm2lCmXVAAAWCmjDCmghCmbZAADYCmfjCmeXAABcAAAIAACCCmiFAAACAABACm1ZCmmhAADYCm0FCmzbCmyXCmxnCmwdCmvjCmupAABuAACsAACCAAC0AACoAACuAACOAABAAACwAACqCoHXCnefCnJVCm8hAAAmCnEFCnDZCnAlAACYCnCnAACEAAHaAACmCnIZCnHnAACEAADmAACmCndDCnMFAAACCnOhAAAmCncZCnbnCnabCnZjCnYdCnXlCnWpAABuAABgAADoAACAAADkAACkAADmAACmAABICoGZCnzVCnkhCnjlAADIAACqCnyFCnxnCnwbCnvjCnudCntlCnspAABuAACsAACqAACAAACCAACkAACoAABACoFDCn2FAAACCoEhCoDnCoCbCoBjCoAdCn_lCn-pAABuAACsAACqAACAAACCAACkAACoAABAAABIAACmAACiCtMHCrHVCoqDCoNZAACwCoRlCoQXAADWAAAICopXCoojCodTCoWFAAFwCoYBAABICoafAADUCochAABcAABAConfCogBAADCCoiFAAH2CombColhAAAmAADaAADqAAGEAAAUAAAICpeBCotFAAAKCpBhCowlAAFuCo4ZCo3XCo0TAAAkCo2nAAFsAAHaAAAOCpAXCo_jCo8TAABcCo-fAAAmAAGEAAAUAAAICpdlCpUZCpFTAACmCpHfAACqCpTdCpSpCpRXCpQbCpPjCpOnAABuAAGcAAGgAAHOAAHUAAGeAAHQCpcjCpXfAACqCpbTCpaXAAEWAAAIAAHWAACQAAIMCqUfCp5FCpqTCpjZAAE4CpllAAGACppXCpojAADUAAAUAAAICpslAAGACp4XCp3ZCp2nCpxhAAAmCp1bCp0jAAEsAAAUAAGKAAHaAAGOAAAOCp7hAAAmCqTlCqMZCp_TAAGECqLdCqKpCqJXCqIbCqHjCqGnAABuAAGcAAGgAAGKAAGIAAGeAAGMCqSjCqRTCqQXAADUAAAIAAGOAACQAAIMCrGlCqlTCqcFCqZZAAE4CqbXAAE0AAAICqkhCqfZAADYCqjjCqiXAABcAAAIAACQAABACrFZCq2FCq1dCq0pCqrhAABgCqzXCqybCqxjCqwnAABuAAGkAAGiAAGKAAGIAAHmAAGMCrEhCrDdCrCpCrBXCrAbCq_jCq-nAABuAAGkAAGiAAGKAAGIAAHmAAGMAABAAAGOAAHyCtLZCrmTCrLFAAE4CrTlCrOBAACmCrQhAADYCrSfAAGEAABACrlXCrWBAAAkCrgDCrfbCrejCrbfAADUCrdhAABcAABAAAAUAABkCrkfCrjhAAAmAAIMAAHyAAAOCsYfCr3BCrqlAACqCr2XCrtFAAAKCrvhAAAmCr1DCr0bCrzjAAEUAAAUAABkAAIMAAAOCsFFCr6lAAGACsEXCsDbCsCnCr_hAAAmCsBjAAEsAAAUAAHaAABkAAAOCsHhAAAmCsXDCsWXCsVnCsUbCsTjCsSdCsRlCsQpAABuAAEwAAEqAACKAAGYAABkAAEyAAA2AABICsuBCstlCschAAFuCseFAAAKCssDCsrdCsqpCspXCsobCsnjCsmnAABuAACcAACMAABkAAA2AACgAACKAAAuAACeCtKDCtJlCtIdCtHpCs-FCs1hAABgCs9XCs8bCs7jCs6nAABuAACcAACMAABkAAA2CtGjCtFnCtEXCtDbAABuAABkAAA2AACcAACMAACgAACKAACeAABIAABmCwuDCvPVCt4BCtRFAAAKCtfhCtaXCtVjAADOCtZlCtYZAADKAACQAAAUCteZCtdlAADKAAAOAAAICt3lCtmfCtjZAAEMCtlXAADGAAAICtoTAABICt2XCt1bCt0nCtzZCtydCtxjCtwpAABuAABgAADkAADuAADsAADmAADwAAD4AADoCuSTCuHfCt8hAAAmCt-FAAFwCuGlCuBZAAGECuFXCuEjAADUAACQAAAIAADoCuRlCuOhCuLXAADQCuNZAADYAAAICuQFAAFwAABAAACqCvOXCuvfCuWhAAAmCugFCufZCuebCublAAGCCudjAAH2AAAUAACkAACmCuuZCutnCusbCurjCuqdCuplCuopAABuAABgAADoAACAAADkAACkAADmAACmCvNZCvMnCu_FCu-lCu1hAACICu9bCu8dCu7jCu6pAABuAACsAACCAACAAACkAACqCvLhCvKbCvJjCvIdCvHlCvGpAABuAACsAACqAACAAACCAACkAABAAACoAACmAACiCwtXCwETCv3jCvUhAABcCv2bCvvnCvYfAADUCvkBCvbFAAAKCvjZCvidCvhlCvgpAABuAABgAADoAACKAABmCvuFCvtZCvsdCvrlCvqpAABuAACsAACqAACKAABmAABACv1FCvyfAADUCv0BAAAKAACoAADmAABkCwDZCwClCv7hAADQCwBFCv-BAAAKCwAfAAGEAACCAADkAAAUAABiCwsBCwZfCwYZCwJFAAAKCwLhAAAmCwXnCwWbCwVjCwUdCwTlCwSpAABuAABgAADoAACKAADkAABkAADmAABmCwrZCwcFAAAKCwqhCwpnCwobCwnjCwmdCwllCwkpAABuAACgAACeAACKAACMAABkAACcAAEIAABmAACGAAA2AABWC63hC2YFCy5HCx-ZCw1lAADoCxZLCxCVCw5DAACwCw7BAAHSCw9fAAH0CxBnCxAXAABwAAAOAAHaCxMBCxFTAACmCxHfAABACxLXCxKnAABwAAHaAAAOCxUDCxPfAAA0CxTXCxSnAABwAAHaAAAOCxYXCxXnAABwAAHaAAAOCxtVCxcDAACwCxkBCxfTAACmCxjnCxiXAABwAAAOAAHaCxsfCxnTAADsCxrXCxqnAABwAAHaAAAOAAHyCx9XCx2TCxxBAAAkCxzfAADsCx1nAABwAAHaCx8fCx5BAABACx7nAABwAAHaAACeAAAOCygLCyBlAADoCyfXCyUfCyTjCyGVAAC-CyITAADUCyKpAABgCySbCyRnCyOBAABACyQDAAA0AABIAABGAAB-AAAUCyejCydTCyYDAAGuCyaBAAGUCycVAAAWAAEMAAGEAAAUAAAICy4VCyjlAADoCy3XCyoDCynjAAC6AAAUCywBCyvjCysTAAGUCyufAABAAAGEAAAUCy2fCy1TCy0jAADUAAAUAAGOAAHyAAAIAABmC0NBCzWVCzHDCzCXCy_jAAC6CzBlAACUAAAUCzGZCzFlAACWAAAOAAAICzVLCzQXCzLjAAC8CzPlCzOZAACaAACQAAAUCzUZCzTlAACaAAAOAAAIAABWCzyDCzZLAAAACzxXCzwZCzhTCzelAADSCzgjAABCAAAUCzjfAABACzvnCzubCztjCzsdCzrlCzqpAABuAACgAACeAACKAACMAABkAACcAABmAAA2C0MXC0LLC0KZCz7TCz4lAADSCz6jAABCAAAUCz9fAABAC0JnC0IbC0HjC0GdC0FlC0EpAABuAAC4AAC2AAC0AACSAACOAACyAACwAABWAACuC1ZDC1IXC0bVC0YfC0TTAAAuC0VnAACIC0XlAACUAAHaC0alAACUAACqC0vLC0efAAA0C0ujC0hTAAGuC0tbC0snC0rZC0qdC0plC0opAABuAACsAACqAACAAACmAACoAACkAACCC1HTC1GZC05fC04bC01lAAGEC03jAADUAAAUAABkC1FnC1EbC1DjC1CdC1BlC1ApAABuAACsAACqAACKAACCAABkAACoAABmAACGC1YTC1PfC1OZC1NlAAGEAAAOAAAIC1XlC1WZC1TLAAHIC1VVAACWAAA2AAAIAAAOAACiC2XLC14VC1dTAAAWC13XC1ofC1nZC1inAACEC1mdC1llAACYAAHaAABEAACmC12ZC11nC10bC1zjC1ydC1xlC1wpAABuAACsAACqAACAAACCAACkAACoAACmAACiC2WXC2FfC2EbC2DTC2CZC1_lAAGEC2BjAADUAAAUAACwAABIAACOC2VTC2UZC2TbC2SnC2RjC2QdC2PlC2OpAABuAACsAACqAAC0AACCAACoAACOAACwAABIAACuAABWC4EVC3HBC3GHC2hZC2eDAACwC2gLAAHSAAACC2rlC2mDC2lXAADWAAAIC2qXC2pLAAG-AAACAAAIC2xdC2uDAAC0C2wLAAHsAAACC3FXC3EjC25fC22DAADCC24LAAC-AAACC3DbC3CnC3BTC2-DAABIC3ALAAAWAAACAAGEAABEAAB8AAAUAAAIAAAyC4DHC3mTC3XfC3UDC3NZAACwC3PlAAC2C3TXC3SjAADUAAAUAAAIC3WLAAAWAAACC3jDC3aZAACwC3ijC3ddAAC0C3hXC3glAADWAAFMAAAIAACQC3lLAAAWAAACC4CZC3pDAACwC4BLC4AXC3zfC3unAACEC3ydC3xlAACYAAHaAABEC3_nC3-bC39jC38dC37lC36pAABuAAFEAAFMAAFgAAFIAAA6AAFKAAFYAAACAAFeAAAyC52DC47LC4IBAAAAC46HC4dTC4UfC4NlAAGSC4PZAAEkC4TXC4SjAADUAAAUAAAIC4WZAAEkC4cjC4bXC4alAAEiAAFMAAAIAACQC4pfC4oZC4hlAAGSC4nXC4mbC4ljAAEuAAAUAAA6AAAOAAFeC45ZC44XC43nC42bC41jC40dC4zlC4ypAABuAAFEAAFMAAFgAAFIAAA6AAFKAAFYAAFeAAAyC51HC5aBC5ZZC5ATAACmC5KfC5DlAACqC5JXC5IbC5HjAAEUAAAUAABkAAAOC5YXC5XnC5WbC5VjC5UdC5TlC5SpAABuAACgAACeAACKAACMAABkAACcAAA2AABmC50TC5zXC5yZC5lfC5kbC5hlAAGEC5jjAADUAAAUAABkC5xnC5wbC5vjC5udC5tlC5spAABuAAFEAAFMAACKAAFIAABkAAFKAABmAAA2AAFiAAAyC62HC6XBC6WZC6VXC58TAAAkC6GfC6FbC6EdC6BlAACqC6DjAAEUAAAUAAFCAAFGC6ULC6TnC6SbC6RjC6QdC6PlC6OpAABuAAFmAAIYAAFCAAFqAAFGAAFkAAACAAE6AAFAC61LC60ZC6zTC6kfC6jXC6ibC6flAAGEC6hjAADUAAAUAAFGAAE6C6yXC6xbC6wnC6vjC6udC6tlC6spAABuAAFEAAFMAAFCAAFIAAFKAAFGAAE6AABIAAFAAAACAAAyC-XLC80HC8zlC7UfC69DAAGSC7FZC7ABAACqC7CVAACYC7ETAAGEAABIC7TjC7SXC7JVAAC-C7LBAACqC7RFC7QnC7PTAADUAABIAABsAAFAAAAIAABoC78TC7dBC7YZAACmC7adAACAC7cXAAEWAAAIC7pDC7gZAAEkC7ojC7jdAAH-C7nnC7mXAAEiAAAIAABEAABoC7rVAAAWC77FC76ZC75dC74bC73XC72nC71jC70pAABuAABqAABoAABsAAEeAAEgAAEcAAEYAABAC8SBC8RZC8AVAAHSC8QdC8DDAAAAC8PFC8OpC8NXC8MbC8LjC8KnAABuAABsAABoAAD2AAD-AABqAAAuAAD0AADyC8yFC8xZC8wdC8jDC8YVAACwC8ipC8hXC8gbC8fjC8enAABuAABsAABoAAD2AAD-AABqC8vVC8upC8tXC8sbC8rjC8qnAABuAABsAABoAAD2AAD-AABqAABIAAD0AADyAABAAABUC-WFC93BC92lC9pZC9KVC87fAACYC89TAAAWC9JdC9IpC9HXC9GbC9FjC9EnAABuAABsAABoAAD2AAD-AABqAAD0C9MDAAAAC9odC9bTC9apC9ZXC9YjC9TfAADUC9XbC9WnAABuAABsAACOAABoAACuAABqC9nfC9mpC9lXC9kbC9jjC9inAABuAABsAABoAACOAACuAABqAAEEAAC0C91jC9sDAAAAC90VC9zXC9wfAAC-C9yTAAAWAADyAAAIAACwAABoAABUC-VfC-OXC-NjC-MnC99VAACEC9_TAADUC-LbC-KDC-JZC-IdC-HlC-GpAABuAABqAABUAACAAACmAABIAACkAABsAABoC-UlC-TZC-STAAGEAACiAAAIAAAOAAF0AAAyDBFDC_yVC-3HC-cZAACwC-2lC-pfC-gBAACqC-ojC-jTAAC2C-ldAAC0C-nXAADWAAAIAABoC-1TC-sBAABIC-0jC-vdAAC0C-znC-yXAADWAAAIAABEAABoAADyAABUC_xFC_WBC_VlC_MZC-9fAAEMC-_TAABIC_LdC_KpC_JXC_IbC_HjC_GnAABuAABsAABoAAD2AAD-AABqAAD0C_UjC_TXC_QfAADCC_STAABIAADyAAAIAABoAABUC_wfC_pXC_ojC_nnC_cTAADUC_mbC_lZC_kdC_jlC_ipAABuAABqAABUAACAAACmAACkAABsAABoC_vlC_uTC_tZAAGEAAAIAACiAAAOAAF0AAAyDBEXDAdTDAcZDAJHC_4BAAAkDAInDAHjC_8fAADUDAGbDAFFDAEdDADlDACpAABuAABqAABUAACKAABAAABkAABoAABsDAbFDAanDAZjDAOfAADUDAYbDAXBDAWdDAVlDAUpAABuAABqAABUAACKAAF0AABkAABoAABsAAAyAABmDBDfDBCZDAzBDAkHDAjlAACqAABUDAyFDAxnDAwbDAvjDAudDAtlDAspAABuAABqAABUAACKAABoAABkAABsAAAyDBBFDBAdDA_lDA-bDA9nDA8jDA7pAABuAABqAABoAABsAABkAABUAACKAAFiAABmAAEGAAA2DCLFDCKHDBpBDBolDBdZDBMTAACmDBOfAACqDBcVDBbdDBapDBZXDBYbDBXjDBWnAABuAABsAABoAAD2AAD-AABqAAD0AAEGDBnjDBgfAACqDBmTDBjdAACADBlXAAEWAAAIAADyAABoAABUDCJfDCCXDB9ZDB8nDBxTDBwjAADUAABoDB7bDB6dDB5jDB4lDB3pAABuAABqAABUAABoAAGMAAGKAABsDCBjDCATAADUAAGOAABoDCIlDCHTDCGZAAGEAAAIAAGIAAAOAADAAABWAAACDLETDGVBDEUfDCZHDCSZAACmDCUlAACqDCYXDCXjAADUAAAUAAAIDC_VDCkhDCdDAABIDCfFAABADCjLDCiNAAEGAAAyAABWDC2NDCnDAABIDCrFDCqLAAFiAABWDC1LDC0lDCvZAAGEDCzXDCyjAADUAACQAAAIAADoAABWDC-lDC5ZAAGEDC9jDC8XAADUAAAIAABoAABUDDzDDDQhDDHLDDEFAABADDGNAADAAAAyDDPZDDKlAAGEDDOXDDNjAADUAAAUAAAOAABmDDqNDDdLDDUFAAACDDclDDXZAAGEDDbXDDajAADUAACQAAAIAADoDDpXDDoZDDhlAAGEDDnFDDmbDDljAADUAAAUAABkAADoAABmAAA2DDylDDtZAAGEDDxjDDwXAADUAAAIAABoAABUDETXDEEFDEDZDD4hAABADD6lAAGEDECLDEBNDEAbDD_jAADUAAAUAACOAABUAABWAACwDESLDERNDEQZDEJlAAGEDEPhDEObDENjAADUAAAUAACOAADoAACwAAAyAABWAACuDGUlDEdHDEYZAACmDEcjDEbXAAEWAAAIAAB0DFnhDFMZDEhFAADaDE1DDE0NDElLAAG8DEnVAABIDEzXDEybDExnDEwdDEvjDEupAABuAAB4AAB0AACKAAB6AABkAAA2AAAyDE7VDE6LDE5NAADMAAAyAABWDFLLDFKNDFJdDFIpDFHXDFGbDFFjDFEnAABuAAB6AAB0AACOAACuAAB4AAC0AAAyAABWDFaVDFZjDFYXDFRFAADSDFXNDFULAADEDFWDAABIAABWAAAyAAAIAAB0DFmDDFljDFkLDFjXDFgFAADSDFiNAAF-AAAyAAAIAABmAAB0AACwDGTFDGSNDFvVDFsDAABIDFuLAAFiAABWDGBLDFyDAAACDGAZDF_dDF-pDF9XDF8bDF7jDF6nAABuAAB6AAB0AACOAACuAAB4AAC0AACwDGRZDGQDDGPXDGObDGNnDGMdDGLjDGKpAABuAAB4AAB0AACKAAB6AABkAAA2AABWAABmAAAmAAF4AAB2DIzfDIyHDHdVDG0hDGlDDGcFAAAuDGeZAACwDGglAAC2DGkXDGjjAADUAAAUAAAIDGvFDGoZAADsDGqlAADoDGuXDGtjAADUAAAUAAAIDGzLDGyNAAEGAAAKAAAADHOlDG3DAAC2DHDFDG8NDG7LAAIgAAAADG-ZAAGEDHCjDHBXAADUAAAIAABoDHNjDHMnDHLpDHIXAADUDHKZAAGEAAAIAAGaAABMAADeDHcFDHbNDHWZDHTDAACwDHVLAAHgAAAADHaXDHZjAADUAAAUAAAIAABUAABQDIJhDH6ZDHhFAADsDHvDDHmLDHlNAAHAAAAKDHuXDHtbDHqlAAGEDHsjAADUAAAUAABkAAA2DH5XDH4bDH3dDH0lAAGEDH2jAADUAAAUAAFSAAFOAAEQDIIDDIHLDIClDH_NAAFcDIBFAADoAAAKDIGXDIFjAADUAAAUAAAIAABmAAFQDIXDDISlDINZAAGEDIRjDIQXAADUAAAIAACQDIWXDIVjAADUAAAUAAAODInFDImXDIlZDIkdDIdlAAGEDIjNDIibDIhjAADUAAAUAAFOAABUAAFSAAFQAAEQDIxXDIwZDIvLDIuNDItlAAGEAABQAAAKAAAAAAFQAAEQAAA-DLDHDJ6DDJ5lDJehDJFVDI6FAADoDJENDI9ZAACwDJDjDJALAAFWDJCXAADWAAAIAAB0AAAKDJLLDJINAAFcDJKFAADoAAAKDJdZDJOFAADoDJcnDJbXDJabDJZNDJYdDJXjDJWpAABuAAB4AAB0AACKAAAKAABkAAA2AAB6AABmDJ4NDJ3FDJmVDJjZAACwDJlXAADWAAAIDJoLAAACDJ2ZDJ1XDJ0bDJznDJydDJxjDJwpAABuAAB4AAB0AACKAAB6AABkAAA2AABmAABAAAAmAAB2DKWVDKVLDKIFDKHlDKENDKBZAAHgDKDXAAF8AAAIDKGhAADoAAAmAAB2DKUhDKTlDKSNDKNZAADMDKRjDKQXAADEAAAIAAB0AAAKAAB2AABAAAAADLCLDKtFDKslDKrZDKchAADoDKqNDKpbDKoXDKnnDKmdDKljDKkpAABuAAB4AAB0AAFSAAB6AAEQAAFOAAAmAAFQAAB2DLBNDLAXDK_jDK-hDK9bDK8nDK7ZDK6dDK5lDK4pAABuAAB4AAB2AAFSAAFQAAB6AAFOAABAAAB0AAEQAAAKAAAAAAA-DRMBDN5fDN4ZDMDHDLKlAACqDMCXDLnVDLODAAAoDLWhDLRFAABADLVbDLUjAAEUAAAUAAAiDLmNDLfFDLaLAABSDLebDLdjAAEUAAAUAAAiDLlLDLkbDLjjAAEUAAAUAAAiAAIMAABUDL5hDL4bDL3nDLsFAABADL2LDLzDDLwNAADADLyjAAEUAAAUDL1jAAEUAAAUAAAWAAHaAAAiDMBNDMALDL_bDL-jAAEUAAAUAAAiAAAWAABUAAAODM1DDM0XDMLVDMIlAADGDMKjAADCAAAUDMzbDMWhDMVdDMQFAABADMUNDMTLAADAAAAWAAAyAABODMmNDMbFDMaLAAACAAAWDMlnDMkdDMjjDMilDMhpAABuAABgAADoAADkAABOAADmDMyFDMxnDMwdDMvjDMulDMtpAABuAABqAABUAABoAABOAABsAAAyAAAiAABYDN3VDNglDNfdDNChDNBLDM8NAADMDNAbDM_FAABAAAAyAAAiAABWDNSFDNHNDNGLAAIeAABWDNRpDNQXDNPbDNOjDNNnAABuAABsAABoAAAiAABYAABqDNepDNdjDNcnDNbLDNaXDNZbAABuAAAiAABYAABWAADmAADkAABgAABODN2XDNthDNsLDNlFAABADNrNDNqbDNpjAADEAAAUAAAiAAAyAABWDN1FDN0NDNzLDNynAAGqAAHaAABWAABUAADoAAAOAAByAABKDRLZDPuVDPtXDO4hDOZHDOADAAAoDOYlDODFAADoDOXbDOWnDOPLDOINAADIDOOdDONjDOMpAABuAAB4AAB0AABODOVdDOUjDOTpAABuAAB4AAB0AABOAAB6AAAiAAB2DO3lDO2pDO1dDOqDDOfFAACUDOpNDOiLAADIDOobDOnjDOmnAABuAAB6AAB0AAAiAAAyDO0LDOtNAADIDOzbDOyjDOxnAABuAAB6AAB0AAAiAABWAABOAAB4AAB2DPcHDPbNDO8DAAAoDPMFDO_LAABSDPLbDPKnDPJjDPIdDPHlDPGpAABuAAB4AAB2AABOAAB0AAB6AAAiDPaLDPZbDPYnDPXjDPWdDPVlDPUpAABuAAB4AAB2AABOAAB0AAB6AAAiAAA0AAAmDPsFDPrNDPqpDPplDPodDPnbDPmjDPlnAABuAAB6AAB0AAAiAABOAAB2AAB4AAAmAAF4AABYDRKLDQjDDQilDQPhDQOpDQDHDP2NAAFcDQCdDP5FAABgDQBXDQAbDP_jDP-nAABuAAB6AAB0AAAiAABYAABODQNdDQMXDQLbDQKjDQJnAABuAAB6AAB0AAAiAABYAABOAAB4DQhNDQSFAAACDQgHDQfbDQeXDQdnDQcdDQbjDQapAABuAAB4AAB0AABOAAB6AABYAAAiAAF4AAAmAAB2DRJHDRIXDQ5hDQqFDQpnAABwAAB6DQ4NDQ3bDQ2nDQ1jDQ0dDQzlDQypAABuAAB4AAB2AABOAAB0AAB6AAAiAAFwDRHNDRGbDRFnDREjDRDdDRClDRBpAABuAAB4AAB2AABOAAB0AAB6AAAiAAAmAABYAAByAAAWAABKDTGHDTFZDTEXDSJVDRSDAAAoDSILDRvNDRWFAABSDRghDRZlAADIDRfbDRefDRdjAADEAAAUAAB2AAAiDRunDRtbDRsfDRrjDRqdDRplDRopAABuAAGaAABQAABOAADeAABAAAAiAABMDR3hDR2FDRznAABwDR1pAABgAABGAAAKDSHFDSGfDSFnDSEbDSDjDSCdDSBlDSApAABuAABqAABUAABOAABoAAAiAABsAAAmAAAKAAAADTDLDSoFDSThDSSDDSPnAABwDSRpAABgAABGAABIDSZNDSYbDSXDAAACAABIAAAiDSnfDSmbDSlnDSkdDSjjDSilDShpAABuAABqAABUAABoAABOAABsAAAiAAAmDTCNDSxhDSwDDStlAAFcDSvnAAFaAAHaAABIDTBDDTAnDS_bDS-fDS9jDS8dDS7lDS6pAABuAAGaAABQAABOAADeAABAAAAiAABMAABIAAAKAAAWAABYAABKAAA-"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03537
