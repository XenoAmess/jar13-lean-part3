module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel03217MaskWindow013

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 896, 1408, 2016, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 584, 592, 1025, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 80, 528, 544, 1040, 1056], [130], [132], [257], [136], [258], [260], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6156, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨6346, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨264394, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨6528, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨264576, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨264518, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1584, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨1619, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨165, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1817, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨6928, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨264976, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨265225, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨264485, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨265504, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3077, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨98384, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨362774, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5226, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨168208, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨264204, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3232, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨393600, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393228, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393509, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9221, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨2613, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨8757, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨98355, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196614, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨330, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨196709, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨163893, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨101258, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨101056, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨135733, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [130]⟩⟩,
  .edge ⟨98586, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨172544, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨136197, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨168448, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2704, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨12672, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1996800, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327690, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590218, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨17168, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114122, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8848, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨590016, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1114432, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328000, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4880, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295184, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299520, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨103232, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115520, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107200, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨115210, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107402, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102922, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6437, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24588, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4698, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1056780, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨12490, ⟨[(2,7), (4,7), (2,8), (3,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340160, ⟨[(2,8), (3,8), (3,9), (4,9), (2,10), (4,10)], [260]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332368, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨295002, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24960, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1057152, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163984, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨540684, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12300, ⟨[(3,7), (4,7), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196771, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6313, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨135337, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393385, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17417, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115305, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99936, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨196800, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨12614, ⟨[(2,7), (3,7), (2,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨339974, ⟨[(2,7), (3,7), (3,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨589830, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨2844, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨8988, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨590156, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨199683, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨3267, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨135824, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101196, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨100870, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨107014, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨107340, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨17696, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1083168, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558892, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨9516, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296736, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9411, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨3372, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨136387, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨1081616, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557340, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨205827, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨201731, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨558597, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨1082889, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296457, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9376, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨136352, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨5129, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5408, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1685, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨595978, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨596288, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100138, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨332438, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨173104, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨332803, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨199776, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨4764, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332997, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨99843, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨100037, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨199248, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨541701, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨221504, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300181, ⟨[(1,7), (3,7), (0,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨557200, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297104, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨199978, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨199450, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨295068, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081500, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165381, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨1572876, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165536, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327971, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558752, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨17580, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296620, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨200995, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1083052, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115404, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327884, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114316, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98454, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨5443, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164124, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨115987, ⟨[(1,7), (2,7), (0,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115491, ⟨[(1,7), (2,7), (1,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114403, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100965, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨135370, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107109, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨589925, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨17731, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1083203, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557142, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨296771, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨200714, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨115590, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328070, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17797, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296837, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114502, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1083269, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201824, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨4665, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332896, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨3465, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨165769, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨329734, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨9609, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨197002, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨2646, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨136294, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6470, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081434, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558787, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨17514, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082986, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16953, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114217, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17052, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1115737, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨169008, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨300080, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨9318, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨340069, ⟨[(1,7), (3,7), (1,8), (2,8), (3,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨300115, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨332339, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨327785, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨294969, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨168026, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨135180, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100006, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨135494, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12581, ⟨[(1,7), (3,7), (1,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201024, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101523, ⟨[(1,7), (2,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [130]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107667, ⟨[(1,7), (2,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨101027, ⟨[(1,7), (2,7), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨107171, ⟨[(1,7), (2,7), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨589987, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨296554, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115770, ⟨[(2,7), (4,7), (0,8), (1,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558985, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨100169, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163926, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨200009, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨297046, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨196940, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨393418, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394905, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104726, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103203, ⟨[(1,7), (2,7), (1,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨395029, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393542, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104602, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12457, ⟨[(1,7), (4,7), (1,8), (3,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103017, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨265539, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5292, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103116, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591445, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1115923, ⟨[(1,7), (2,7), (0,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3174, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨558694, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨107574, ⟨[(2,7), (3,7), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨101430, ⟨[(2,7), (3,7), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨103699, ⟨[(1,7), (2,7), (0,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198291, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165571, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨329491, ⟨[(1,7), (2,7), (0,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨200809, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329305, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591507, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨103482, ⟨[(2,7), (4,7), (0,8), (1,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198229, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨165676, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199219, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨5509, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332966, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨264761, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103302, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨265322, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166995, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨167193, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329920, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨329891, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨165478, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨166400, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BtsFAkfHAOERAAFPAAAeAHbhACADAAJNAABCAA5JAAMfAABOAAyTAAPXAACwAAVBAASVAAAWAAULAACGAAAwAAXbAACyAAZjAABAAAlLAAcdAABgAAeZAABsAAgnAACuAAilAABcAAkpAABiAABaAAxVAAonAACuAAqZAABsAAsdAABgAAulAABcAAwpAABiAABaAAAwAA0jAABAAA4ZAA3XAAAAAAICAABUABhVABGBAA9ZAADmAA_XAAAkABFTABCfAAD-ABEnAACuAAEKAABWABIjAABAABgfABbTABMLAADwABOZAAB8ABQXAAC-ABSbAADAABUnAACuABWdAAB4ABYlAABcABapAABiAABaABfXABeZAAAAAAC6AABWAACUABjjAABAAB_fAB2TABnZAAB8AB1LABqlAABcABsdAAB4ABupAABiABwXAAC-ABybAADAAB0nAACuAABaAADkAB-LAB9XAB6lAAAuAB8ZAAAAAAC6AABWAAAQAACUAEENAC9LACEBAACGACiJACHfAAAmACPZACKjAAGQACMTAABsACOXAAAAAAICACfTACSXAACwACUbAACyACWdAABgACYjAAGyACanAAC0ACclAABqACepAABoAABaAChjAAGyAABUACkjAAGyAC8fAC3TACoVAACmACqZAAByACsbAADCACunAAC0ACwXAAC8ACydAAB0AC0lAABqAC2pAABoAABaAC7XAC6ZAAAAAAC6AABWAACUADjJADYTADBfAAAmADDZAABsADVVADGBAAAWADIXAACwADKbAACyADMnAAC0ADOjAAGyADQdAABgADSlAABqADUpAABoAABaADXXAACwAAAwADajAAGyADcfAAAmADiVADhZADgXAAAAAAICAABUAAEaADljAAGyAEDfAD8TAD5VADqBAAGqADsZAAByADubAADCADwnAAC0ADyXAAC8AD0dAAB0AD2lAABqAD4pAABoAABaAD7ZAAByAADkAECVAEBXAEAZAAAAAAC6AABWAAAQAACUAGGVAFHBAEILAACGAEmJAELTAAAWAENZAADmAEdfAEQXAAAkAESdAACiAEUpAADUAEWjAAEyAEYbAAA4AEalAABuAEcnAADWAABaAEfXAAAkAEljAEidAACiAEklAAA0AABwAABUAEoZAADmAFETAE5fAEsXAAAkAEubAAA4AEwnAADcAEyjAAEWAE0dAACiAE2lAADgAE4pAADeAABaAE7XAAAkAE9dAACiAE_bAAA4AFDjAFClAAA0AAEMAACUAFGXAAAkAABWAGFLAFoJAFLTAAAQAFdfAFOZAADoAFQbAADKAFSlAABuAFUnAADWAFWXAADQAFYdAADEAFajAAEyAFcpAADUAABaAFfZAADoAFhXAADQAFnjAFkbAADKAFmlAAA0AABwAABUAFqXAADQAGETAF7fAFuZAADoAFwbAADKAFynAADIAF0jAAHqAF2dAADEAF4lAADMAF6pAADGAABaAF9bAADKAGDjAGAZAADoAGClAAA0AAEMAACUAABWAAACAG2JAGRTAGKXAACwAGMbAACyAGQBAGPLAACGAAAwAAC4AGhfAGUjAAEyAGcBAGXLAACGAGbbAGaZAACYAADkAADiAGgbAGfZAACYAADSAADOAGxjAGqBAGlLAACGAGnZAAGQAGplAAA0AABwAGwbAGtZAACYAGvlAAA0AABwAADOAG1BAG0LAACGAAEaAAHcAHKLAG5BAACGAHJTAHEjAG9ZAAGQAHDbAHAfAABQAHClAAA0AAGGAADOAHIXAHHZAAAAAADSAAC4AAASAHaTAHVjAHUbAHPZAACYAHRfAABQAHTlAAA0AAGAAADiAHZZAHYbAACYAADiAADkAAAQALZVAIoBAHfLAACGAIFJAHiTAAAWAH4fAHljAAEyAH3NAHoDAABCAHqXAAAkAHsbAAA4AHunAADWAHwZAADmAHydAACiAH0lAABuAH2pAADUAABaAACoAH6ZAADmAICNAIBlAH-XAAAcAIAjAAA0AABUAABwAIEXAAAkAABKAIHZAADmAIlTAIafAILlAADgAINbAAA4AIZNAIQdAACiAISpAADeAIUXAAAkAIWjAAEWAIYnAADcAABaAACKAIkNAIdXAAAkAIfdAACiAIjjAIilAAA0AAEMAACUAAAmAInXAAAkAABWAKALAJXJAIsTAAAQAJGfAIvZAADoAJBNAIyDAABCAI0bAADKAI2lAABuAI4nAADWAI6XAADQAI8dAADEAI-jAAEyAJApAADUAABaAJDlAABuAJFbAADKAACKAJUNAJJZAADoAJLXAADQAJTjAJODAABCAJQbAADKAJSlAAA0AABwAABUAJWXAADQAABKAJ3NAJaDAABCAJcXAADQAJ2TAJtfAJgZAADoAJibAADKAJknAADIAJmjAAHqAJodAADEAJqlAADMAJspAADGAABaAJvbAADKAJ1jAJyZAADoAJ0lAAA0AAEMAACUAABWAJ5XAADQAJ_TAJ-fAJ9jAAHqAACoAAAmAABWAK4JAKfNAKEDAABCAKSTAKHXAACwAKRjAKKfAAEyAKMZAABsAKObAACyAKQlAAA0AAH-AACaAKWfAKVjAAEyAACaAKejAKdXAKaZAAAAAKclAAAuAABwAAGeAACaAKrTAKiXAACwAKqjAKlfAAEyAKnZAABsAKplAAA0AAH8AACoAKvfAKujAAEyAACoAK3jAK2XAKzZAAAAAK1lAAAuAABwAABKAACoALMNAK7DAABCALLjALKfAK_ZAAGQALHTALCXAAICALEbAABQALGlAAA0AAH-ALJlAAA0AAGIAAA-AACaALYjALXfALQZAAGQALSlAAA0ALWTALVbAABQAACKAACMAAAmAACoAM3JAMCTALdZAABsAL1LALgBAACGALwDALjNAABCALtlALmXAAAaALofAABuALqbAACyALsjAAA0AACoALvbAACyAACKAL0jALzlAAA0AAD2AADaAL9NAL4DAABCAL8jAL7XAACwAAAwAADkAMBjAMAlAAA0AAFcAACoAMYfAMFjAAEyAMXNAMIDAABCAMQBAMLLAACGAMPbAMOZAACYAADkAADiAMWLAMVZAMUbAACYAADYAADaAACaAACoAMujAMnNAMcDAABCAMgLAMfBAACGAAD-AMmbAMjZAACYAMllAAA0AABwAADiAMtLAMqlAAA0AMsZAAGQAABwAACmAM2LAM1NAM0ZAMzXAAAAAAICAABUAACoAAEaANpjANeNAM7DAABCANPLAM-BAACGANIfANBZAAGQANFTANElAAA0AAD2ANHlAAA0AAD2ANOXANLZAAAAANNlAAAuAAD2AAGaANdTANWfANTZAABUANVbAABQAADiANcXANZZAAAAANblAAAuAAGAAAAwAAAQANofANhZAAGQANjlAAA0ANnTANmbAABQAACKAACMAAAmAN3LAN2NANtBAACGANvDAABCAN1TAN0bANzZAACYAADaAADYAAHaAACoAODfAOCNAN7DAABCAOBBAOAbAN_ZAACYAADkAADiAACaAACoAACUAWgZATJPAPwVAOJBAADmAOLLAAHIAPBDAOmhAOPNAAAIAORjAABAAOdfAOUJAAEuAOWTAAB8AOYXAAAAAOabAACYAOclAABcAAAaAOfXAAAAAOlTAOiJAAD6AOkpAABiAADUAAICAOoNAAAIAO0JAOrTAAD6AOvfAOulAAESAABqAOxbAACYAOzjAAGQAABQAPAlAO3jAAA0AO5XAAAAAO_TAO8bAACYAO-fAABwAAAmAAECAABqAPZJAPETAAD6APQhAPPNAPIlAAEqAPKfAAAmAPMjAACoAPObAACYAABQAAACAPUfAPTlAAESAAEcAPWbAACYAPYjAAGQAABQAPlhAPkNAPdlAAEqAPjfAPgTAAHKAPiXAAAAAAAaAABuAAACAPvfAPulAPpjAAA0APrXAAAAAPtTAABwAAHsAAEcAAA-ARohAQLDAP0NAAAIAP-JAP3TAAD6AP5jAABAAP7fAAEuAP9XAAAAAAICAQAjAABAAQClAABcAQKfAQFTAAB8AQJLAQIXAAAAAAAaAAAQAABuAQrNAQUTAQPfAAHKAQRJAAD6AQTlAAEqAABuAQWlAAEqAQmLAQZBAAAUAQhJAQcfAAAmAQejAACoAQgbAACYAABQAQjjAACoAQlXAAAAAAAaAQqJAQpfAAAmAADMAAAQARJJAQuTAAD6AQ6fAQxlAAESAQ3BAQ0LAAAUAQ2XAAAAAAAiAQ5XAAAAAAHGARCBAQ9LAAAUAQ_XAAAAARBjAAGQAAICARIlARFjAAA0ARHXAAAAAAICAAFIARZBARMLAAAUARYTARPjAAGQARRbAACYARXfARUXAAAAARWlAABwAAAiAAD0AAAQARnTARcjAAGQAReXAAAAARmfARldARibAACAARklAABwAAHGAAFCAAH4AAASASWJARrTAAD6AR_fARujAACUAR8NARxDAAAIARzXAAAAAR7BAR2LAAAUAR4bAACYAR6lAAESAAAiAAC2AR-lAAESAABqASNNASCDAAAIASGLASFBAAAUAAD-ASIjAAGQASMBASLXAAAAAAICAAD-ASVLASQBAAAUASSjAAGQASUbAACYAABQAACmAS2NASZDAAAIAShLAScBAAAUASejAAGQASgbAACYAADYAS1TASufASljAABUASnXAAAAAStBASqbAACYASslAABwAAAiAAC2AS0lASxjAAA0ASzbAACYAAD0AABuAAAQATIfAS5jAAGQAS7XAAAAATHLAS-BAAAUATGDATFTATCbAACYATElAABwAABqAAECAAC2AAD4AAAmAUjhATQDATNjAABAATPlAABcAAAyATwVATTBAADmATVbAACYATXjAAGQATpJATolATfTATcLAAAQATeNAACMAAACAThXAAAAATnfATkLAAGAATmNAAAmAAACAABQAAAyATvfATuTATtlAABwAAAyAABkAACUATybAACYAUiLAUJBAT-JAT3jAAGQAT5TAAFaAT9lAT8fAAGMAABQAAAyAUAjAAGQAUIfAUHTAUENAAHEAUGlAABwAAAyAABkAACUAUhNAUWJAUNjAAGQAUVlAUQTAACMAUSXAAAAAUUfAAAmAABQAAAyAUelAUdTAUafAABwAUcjAAA0AACUAABkAUgXAAAAAAAMAADOAADiAVvVAUmBAADmAVqNAVLDAU4JAUrLAAAqAUtjAAGQAUvbAACYAUxXAAAAAU1fAU0lAACOAAAMAU3TAACCAABQAU6bAACYAU8XAAAAAVKTAVFfAVALAAAqAVCjAABUAVElAABwAAAMAVJlAVIjAAA0AACUAAAMAABWAVflAVObAACYAVQjAAA0AVeLAVZJAVUTAAAQAVWXAAAAAVYfAAGAAABQAVdTAVcfAABwAACUAABkAACaAVpLAVibAACYAVmJAVljAAGQAAAyAVoXAAAAAAAMAAEcAVulAVtjAAA0AACoAABqAVxXAAAAAWbNAWaLAWJJAV2jAAGQAV4bAACYAWADAV7TAACCAV_fAV-lAACOAAAMAABQAWIBAWDTAAFaAWHfAWGlAAGMAAAMAABQAAC2AWZTAWSfAWNjAABUAWPbAACYAWRlAABwAAAMAWYlAWVbAACYAWXjAAA0AACUAAAMAABWAAAwAWflAWejAAA0AACoAAAMAfWPAbNhAYyJAXVfAWmDAAEuAWoNAAAmAXQVAW9BAWsTAADqAWuLAAAUAWwlAAESAWydAACiAW0pAAEUAW2XAAAkAW4bAAA4AW6jAACUAW8nAAEKAABaAXPLAXATAAAQAXCbAADiAXElAAESAXGnAAEKAXIXAAAwAXKdAAEgAXMjAACUAXOpAAEUAABaAAACAXUBAXTLAAAUAADoAAEwAYdTAXcBAXZVAADqAXbLAAAUAADoAX6NAXfDAAAIAXhXAABWAXjdAAF6AXlpAAEsAXvLAXobAABkAXqjAACoAXslAAEqAXunAABmAABaAX5VAXyjAACoAX0bAABkAX2lAAEqAX4nAABmAABaAADEAYYDAX9lAABcAX_dAAF6AYLLAYCbAABkAYEXAABWAYGnAACuAYIjAABAAYKpAABiAABaAYXVAYOpAABiAYQXAABWAYSbAABkAYUjAABAAYWnAACuAABaAADEAYcVAYbLAAAQAAACAAEwAYxlAYgNAAEqAYiDAABcAYsVAYpBAYmXAAAcAYojAAA0AABUAYrjAAA0AABUAYwBAYvLAAAUAADoAAEwAABwAbMTAavfAZeNAY3DAAAIAZLVAY6BAAEAAY8LAACmAY-XAABKAZAbAAB2AZCnAABmAZEjAACoAZGdAAEoAZIlAAEqAZKpAAEsAABaAZdLAZOBAAAUAZQXAABKAZSbAAB2AZUnAABmAZWjAACoAZYdAAEoAZalAAEqAZcpAAEsAABaAADoAaWVAZzBAZiDAAD-AZkLAAAUAZmXAAAkAZobAAA4AZqnAADcAZsjAAEWAZudAACiAZwlAADgAZypAADeAABaAaFDAZ2LAAGSAZ4XAAC-AZ6bAADAAZ8nAACuAZ-jAABAAaAdAAB4AaClAABcAaEpAABiAABaAaVLAaIbAADiAaKXAAAwAaMnAAEeAaOjAAEaAaQdAAEgAaSlAAEiAaUpAAEmAABaAAACAaqDAapLAaaBAAAUAacXAAC-AaebAADAAagnAACuAaijAABAAakdAAB4AamlAABcAaopAABiAABaAADoAauBAatLAAAUAADoAAEwAbLlAayNAAEqAa0DAABcAbGVAa9BAa4XAAAcAa6dAACiAa8jAAA0AAAsAbFLAbAXAAAuAbCbAADiAbEjAAA0AAAsAAACAbKLAbJBAAAUAAEwAADoAABuAABsAdjJAcsVAbpTAbSBAADqAbULAAAQAbiNAbXDAAAIAbhlAbafAAESAbcXAAAuAbebAABkAbgjAAA0AAEkAAEcAbojAblfAACUAbnlAAA0AABqAAGYAcVfAcSNAbtDAAAIAb_BAbwLAAAUAbylAAESAb0dAACiAb2pAAEUAb4XAAAkAb6bAAA4Ab8jAACUAb-nAAEKAABaAcPLAcCbAADiAcElAAESAcGnAAEKAcIXAAAwAcKdAAEgAcMjAACUAcOpAAEUAABaAcRlAAESAAEcAcUlAAESAABqAcrNAcgBAcZXAAAkAcbbAAA4AcfjAcelAAA0AABwAABQAciDAAAIAcqLAclbAADiAcpjAcolAAA0AABwAABQAAG6AAByAdMNAc3fAcwDAAAIAc2LAczBAAAUAc1jAACUAADaAADoAdFTAdELAc7BAAAUAc9DAAAIAc_bAABkAdDjAdClAAA0AAD2AADYAADoAdLLAdKjAdJlAAA0AABwAABUAADoAdiLAdPBAAAUAdTfAdSjAACUAAGYAdhTAdgDAdXbAABkAdZXAABWAdbdAAF6AdfjAdelAAA0AABqAAEGAAEwAAByAADoAe9VAe8TAehfAd-BAdpLAAAUAd7NAdsDAAAIAduXAAAkAdwbAAA4AdynAADcAd0jAAEWAd2dAACiAd4lAADgAd6pAADeAABaAd9jAAEWAAGYAeULAeRNAeCDAAAIAeEbAADiAeGXAAAwAeInAAEeAeKjAAEaAeMdAAEgAeOlAAEiAeQpAAEmAABaAeTjAAEaAAGYAecNAeXDAAAIAebjAealAAA0AAEcAAEkAegjAeflAAA0AABqAAGYAe7NAeuBAelLAAAUAetlAeoXAAAcAeqbAAA4AesjAAA0AAAsAABuAewDAAAIAe6LAezbAADiAe5lAe2XAAAuAe4jAAA0AAAsAABuAAA-AAAmAABsAfNNAfMLAfBDAAAIAfDBAAAUAfLTAfKjAfJfAfIlAAA0AAD2AAHYAADaAABsAADoAfVTAfULAfTjAfSlAAA0AABqAAGYAADoAABsAiShAhdJAgeVAfpBAfmDAfjfAfeTAAD-AfgLAAA-AfiXAAAkAAAKAflXAAAkAAAKAfobAAA4AABYAgFDAf8fAftNAAAmAf7bAf6XAfxTAAC-AfzlAAAuAf1LAAHUAf3pAABiAf5jAABAAAAyAAAKAABYAf-lAABcAgEbAgDXAgCjAABAAAAyAAAKAABYAgdbAgcXAgZjAgQTAgLfAABQAgNLAAAQAgPNAAECAAACAgSlAAAuAgYfAgVLAAD0AgXNAAAmAAACAABwAgblAAAuAAAyAAAKAABYAhcLAg3DAgilAABcAgsfAglNAAAmAgrbAgoTAADAAgqjAABAAAAyAABYAg2bAg1TAgwBAAA8Ag0XAgzjAABAAAAyAAAKAABwAABYAhLBAhKbAg7TAAA8AhBlAg-NAAGKAhAXAAAuAAAKAhJfAhENAAAmAhIXAhHjAABGAAAyAAAKAABwAABYAhbNAhabAhZXAhWjAhRTAAECAhTlAAAuAhVfAAAmAABwAhYlAAAuAAAyAAAKAABYAAEwAADoAiRTAiMfAhzVAhmBAhjDAAD-AhlbAAA4AABYAhqDAhpbAADAAABYAhybAhxXAhujAABQAhwlAAAuAAAyAAAKAABYAiLbAh2DAADAAiKLAiBBAh6NAAE-AiAXAh9jAABQAh_lAAAuAAAyAAAKAiJXAiEjAABQAiINAiHlAAAuAAAyAADSAAAKAADoAABYAiQlAiPjAAA0AAAsAABuAABsAkaNAjjJAjEVAiZBAiYXAAAkAAAKAivDAiubAilfAieLAAGCAiglAACOAikXAijjAAGsAAAyAAAKAitXAioLAAGCAiqlAAAuAisTAAFoAABwAAAKAABYAi_LAi-bAi1lAi0XAAAuAAAKAi3TAAAQAi9XAi8fAi7jAAD0AAAyAABwAAAKAABYAjDlAjCjAAA0AACaAAEcAjiLAjhbAjKlAjJXAAAuAAAKAjWBAjNTAAA8AjVfAjQDAAACAjUXAjTjAABGAAAyAAAKAABwAjgDAjfXAjcfAjbjAAGsAAAyAjeTAAFoAABwAAAKAAD2AABYAADoAkZTAkIVAj_fAjqBAjpbAAA4AABYAj-bAj1DAjuLAAGCAj0XAjxjAABQAjzlAAAuAAAyAAAKAj3jAABQAj9LAj8XAj7lAAAuAAAyAAAKAACaAABYAkHlAkGbAkDBAAA4AkFjAAA0AAAsAABYAABuAkYLAkTfAkSbAkNjAABQAkRXAkQlAAAuAAAyAAAKAABYAkXlAkWjAAA0AAAsAABuAADoAABsAkelAkdjAAA0AACoAABqBJBDA2GBAsBVAnohAlPNAkmLAAACAkoPAAAIAk8RAkzJAksTAAASAkuZAAEwAkwfAAAmAkyjAABAAABUAk1jAABAAk7fAk4TAAD-Ak6XAAAkAABWAACUAlGJAk_jAABAAlBTAAASAlDfAAAmAlFbAAA4AABQAlIjAABAAlOfAlLTAAD-AlNXAAAkAABWAACUAmbPAlSLAAAUAmARAldJAlWTAADqAlYfAAEuAlajAABAAlcZAAHuAABUAlfZAAHuAlhjAABAAlxTAlkfAAD-AlmXAAAkAlobAAA4AlqdAAFQAlslAAFOAlunAACuAlwpAAFUAABaAlzXAAAkAl_fAl2bAAA4Al4dAAFQAl6lAAFOAl8nAACuAl-pAAFUAABaAABUAmKJAmDTAADqAmFfAAEuAmHjAABAAmJXAAAkAAICAmMjAABAAmUTAmPfAAD-AmTlAmSZAAD2AAAsAABuAmaZAmXlAAD2AmZXAAAkAAAaAABsAmdjAABAAnNRAm2fAmhTAAD-AmzJAmkLAAA-AmmlAABuAmoXAAAkAmqdAAE0AmsZAAHYAmubAAA4AmwnAACuAmypAADUAABaAm1XAAAkAABWAnMJAnJTAm6LAAAQAm8lAAHeAm-XAAAkAnAdAABgAnCZAABsAnEbAAA4AnGnAACuAnIpAAHOAABaAnLXAAAkAAICAACUAndfAnQTAAD-AnaJAnTbAAA4AnVXAAAkAnZZAnYlAAD2AAAMAAAKAncXAAAkAABWAnnJAngbAAA4AniXAAAkAnmZAnllAAD2AAAMAAAKAACUApaNAopRAnsPAAAIAnuLAAACAoKJAnxTAAASAnzZAAEwAoDfAn2XAAAkAn4dAAFCAn6jAAGsAn8bAAA4An-lAABuAoAnAAFGAoCpAADUAABaAoFXAAAkAoJjAoIlAAG-AABwAABUAoMZAAEwAomTAodfAoQXAAAkAoSjAAEWAoUdAAFCAoWbAAA4AoYlAAFIAoanAADcAocpAAFEAABaAofXAAAkAohdAAFCAoljAoklAAG-AAEMAACUAooXAAAkAABWAorPAAAIAo_JAouLAAACAowXAAAkAoybAAA4Ao-ZAo5fAo2jAABSAo4lAAGGAAAMAo7jAABSAo9TAAASAABQAAAKApXTApMfApDjAAEWApFbAAA4ApHXAAAkApLZApKlAABwAAAMAAAKApOXAAAkApWlApRbAAA4ApVZApUjAABSAACUAAAKAAAMApZXAAAkAABWArCPAqbRApeLAAAUAp8JAphTAADqApzfApkZAAHuApmlAABuApobAAA4ApqdAAFQApsXAAAkApujAACUApwnAAEKApypAADUAABaAp1ZAAHuAp3bAAA4Ap7jAp6lAAAyAABwAABQAp-ZAAHuAqafAqPTAqCbAAA4AqEXAAAkAqGdAAFQAqIjAAEWAqKlAAFSAqMnAADcAqOpAAFWAABaAqRXAAAkAqTbAAA4AqVdAAFQAqZjAqYlAAAyAACMAAECAAAmAqvJAqeTAADqAqofAqhjAACUAqjXAAAkAqnZAqmlAAEIAABqAAGYAquZAqrjAABSAqtbAAA4AABQAAByArBfAq6TAqzjAAEWAq1LAAAUAq5ZAq4lAABwAABqAAGYArAZAq9XAAAkAq_jAABSAAECAABsAAAmArsRArjJArSTArHLAAAQArRjArKfAAEWArMZAABSArOlAAG8ArQXAAAkAAH8AACoArgfArXLArWjAABGAACoArfjAraZAAAsArclAABuAreXAAAkAAH8AACoAriXAAAkAABKArrfAroTArnjAAEWAACoArqXAAAkAABWAAAmAsAjAr3TArwfAAEWAr2JArzXAAAkAr1ZAABSAAAKAAAmAr9JAr6ZAABSAr8bAAA4AABYAr_XAAAkAABWAACoAvlLAt8hAtBRAsGNAAACAsIPAAAUAsmJAsdTAsMfAAA-AsOZAABsAsQXAAA6AsSjAABAAsUbAAA8AsWdAABgAsYlAAEcAsanAACuAscpAAE4AABaAsffAAA-AshjAABAAslZAskXAAB-AAICAABUAsojAABAAtAfAs5TAssZAAG6AsuXAAC-AswbAADAAsydAAE2As0lAAEcAs2nAACuAs4pAAE4AABaAs_XAs8lAAAgAs-ZAAB-AAC6AABWAACUAtDPAAAUAthJAtGNAAACAtIjAABAAtSbAtLTAAA8AtRlAtOXAAFiAtQZAACsAAAKAAAyAtYXAtVTAAA6AtXfAAA-AABQAtgZAtflAtcTAAGIAtefAAA-AABQAAAMAAAKAtxTAtufAtlbAADAAtnXAAC-AttZAtqjAABAAtslAABwAAAMAAAKAtwjAABAAACUAt7ZAt2lAt1bAACsAABkAt6XAt5jAABAAAAyAAAMAABsAt-NAAACAuuRAuBPAAAUAubJAuOTAuFZAABsAuLlAuIXAAAaAuKjAAA2AACoAuNXAAA6AAH8AuSfAuRjAABGAACoAuaXAuVZAAB-AuZjAuYlAAAgAABwAABUAABKAutfAusjAulTAugZAABUAuilAAA2AukXAAICAAH8AunlAAA2AurXAuqZAAB-AACMAABWAACoAAAmAuwPAAAUAvKJAvJjAu4TAu1XAAA6Au3ZAABMAAAKAu6fAABGAvIZAvHXAvGbAvFdAvElAvDnAvCpAABaAABoAABmAABqAAB0AAB2AABKAAByAACoAvkfAvTTAvSjAvPZAABUAvRXAAICAAAKAACoAvjZAviXAvhbAvgjAvfdAvelAvdnAvcpAABaAABoAABmAABqAABgAACoAABkAABWAABsAAAmAy5RAxMPAwjhAvqNAAAIAwIJAvtfAAEuAv_TAvwZAABsAvylAAFOAv0bAABkAv2XAABWAv4dAABgAv6jAABAAv8nAACuAv-pAAFUAABaAwBlAAFOAwHZAwEbAABYAwGjAABAAABQAABwAwKlAAFOAwiTAwbfAwObAADAAwQXAAC-AwSZAAH0AwUdAAFMAwWjAABAAwYnAACuAwapAAFUAABaAwhZAwebAABYAwgjAABAAAD0AAGAAAAQAw7JAwmNAAAIAwwTAwpZAABsAwvlAwsXAAAMAwujAAAyAAD4AAFcAw6fAwzjAACUAw5XAw2lAAAMAw4ZAAAKAAFYAAD4AACmAw9NAAAIAxHZAxGTAxFfAxCjAABUAxEXAAAKAAD4AAAmAAAQAxLjAxKlAAAyAAFcAAFYAySJAxnNAxafAxRhAAAmAxZXAxUZAAFsAxWlAAAOAxYjAAGsAADkAAAwAxeTAxdXAAFoAAAwAxmjAxhhAABAAxjZAAGUAxllAAG-AABwAAEaAx_hAx0fAxzXAxsTAAC-AxulAAAoAxwZAAG4AxyjAABAAADkAAAwAx8TAx7XAx4ZAAAYAx6jAABAAADkAAAwAx-jAABAAAEaAyJTAyCZAABsAyIjAyHlAyGXAAAaAAAwAAFcAACoAyRfAyQjAyNlAABuAyPZAAAsAAFcAACoAACmAychAyVjAABAAybfAyaTAyZXAAC-AAAwAAAQAACUAywNAypjAyoTAyhZAAGUAynXAykfAAICAymlAAAOAAGAAAAwAAAQAyvfAyuZAytXAAFsAAAwAADkAACUAy4fAy3jAy2TAy1XAAICAAAwAAAQAACoAAAmA0LPAzmJAzThAy-fAAEuAzITAzBNAAAIAzHZAzElAADyAzGXAABWAAAiAADoAzSlAzLjAABAAzRZAzONAAAIAzQXAAFiAAICAABUAADMAzVNAAAIAzlZAzcTAzZjAAC6AzbXAABWAAD4AzkfAzjlAzgjAACUAziXAAEMAAD4AABqAACmAADoA0KTAz_hAz0fAzrNAAAIAztXAAC-AzzZAzwjAABAAzylAABwAAAiAADoAz-lAz3jAABAAz9ZAz6NAAAIAz8bAACsAAD0AAAsAABuA0BNAAAIA0JZA0IfA0FjAABUA0HlAABwAABqAAAmAADoAAAQA2FZA06fA05XA0ahA0RTAAC-A0ZJA0YbA0VlAACsA0XjAABAAAAyAADiAAAQA0qNA0hTA0ejAABUA0glAABwAAAyA0pJA0obA0ljAAGsA0nlAAGwAAAyAADiAAAQA04jA0tTAABUA03bA02dA01lA00nA0zpAABaAABoAABmAABqAADEAADiAACoAAAwA1uTA1hlA1AhA0_bAACsAADiA1SNA1RbA1GJA1FXAAFoAAAwA1QXA1PdA1OjA1NnA1MpAABaAADUAAEKAACUAADEAAAwAADiA1gJA1fbA1eXA1ddA1cjA1bnA1apAABaAABoAABmAACoAADEAAAwAADiAAAmA1tXA1sJA1lNAAFoA1rhA1qbA1pjAABAAAAyAADiAABqAABuAAAMA2EJA1zhA1yjAABAAAEaA2DNA2CXA2BbA2AjA1_dA1-lA19nA18pAABaAADGAAEeAADMAADEAAEaAADiAAAwAACmAAAQAADoBBuRA6VPA36hA2LNAAAIA2NlAAFOA3BfA2QJAAEuA2mTA2jVA2ULAAGSA2WbAADAA2YXAAC-A2aZAAH0A2cdAAFMA2ejAABAA2gnAACuA2ipAAFUAABaA2lZAAH0AADmA28LA23VA2qZAADoA2sbAADiA2uXAAAwA2wdAADEA2yjAABAA20nAACuA22pAAFUAABaA27ZA26XAAAKAAAcAADmA3AZA2_XAAAKAAHyAAFaA3vTA3WJA3FZAABsA3VVA3IbAABkA3KLAAAQA3MXAABWA3OdAABgA3QjAABAA3SnAACuA3UpAAFUAABaAADmA3oVA3nLA3aZAADoA3cbAADiA3eXAAAwA3gdAADEA3ijAABAA3knAACuA3mpAAFUAABaAAGMA3uZA3rbAABYA3tXAAAKAAAcAADmA35VA34ZA3zLAADoA31bAABYA33jAABAAABQAABwAADgA38NAAAIA5OJA4PTA4AZAABsA4OVA4DLAAAQA4NlA4GXAAAMA4IfAABuA4KbAABkA4MjAAAyAAHgAAGKAADmA4pfA4SlAABuA4oLA4jVA4WZAADoA4YbAADiA4aXAAAwA4cdAADEA4ejAACUA4gnAAEKA4ipAADUAABaA4nZA4mXAAAKAAAcAADmAAGKA5BLA42VA4tZAADoA4vXAAAwA41jA4ybAADiA40lAAAyAABwAABUA5AZA45XAAAKA47bAABYA4_jA4-lAAAyAAAcAABQAADmA5NZA5MVA5FbAABYA5HXAAAKA5LjA5KlAAAyAAGKAABQAACmAAHEA6ALA5tVA5SZAADoA5sfA5jTA5WXAAAwA5YbAADiA5ajAAEaA5cdAADEA5elAADMA5gnAAEeA5ipAADGAABaA5lXAAAwA5nbAADiA5rjA5qlAAAyAACMAAECAAAmA55lA54ZA5xXAAAKA51TA50fAABwAAAmA53jAAAyAAECAADmA5_TA5-ZA59XAAAKAAAcAADmAAHiA6KTA6JlA6GZA6FfAABwAAAmA6IjAAAyAAHgAAGKA6UVA6TZA6SlA6PXAAAKA6RjAAAyAAECAAGKAAFaAAAQA8pNA7KZA61JA6ofA6bhAAAmA6djAAAsA6fXAAFsA6lVA6iLAADoA6klAABuAACgA6nlAABuAAAcA6qTAABsA6wVA6tjAAGUA6vXAAFsAAICA6yjAAGUA60XAAFsAAICA63jAAGUA7JfA7GTA67hAAByA7BVA6-LAADoA7AlAABwAACgA7DXAAFsA7FlAABwAAAcA7IXAAFsAABWAACUA8ILA8HVA72fA7hTA7QhAACmA7SJAAAQA7UXAAHQA7WjAAIAA7YbAAGCA7adAADEA7clAADMA7enAAHSA7gpAADGAABaA7zJA7khAAAmA7mlAABuA7obAAGCA7qXAAHQA7sdAADEA7ujAAGsA7wnAAFGA7ypAADUAABaA71XAAHQAABWA74XAAHQA8CTA77JAAAQA8BjA7-hAABAA8AlAAG-AAEMAACUA8GjA8FlAAG-AABwAABUAADmA8aJA8NfA8MjAAGsAACeA8ZjA8YVA8RhAABAA8XXA8UlAAAOA8WTAAFoAABwAACcAADmAACeA8oTA8njA8ehAABAA8mVA8lXA8ifAAICA8klAAAOAAGMAACcAADmAACeAAFaA_BhA9uJA9bVA9ILA9BfA8wTAAAQA8yZAADoA80XAAHWA82bAAHUA84dAADEA86jAABAA88lAABuA8-nAACuA9ApAADUAABaA9DTAAAQA9FjAABAA9HZAADoAABUA9YZA9LTAABsA9RfA9OlAABuA9QjAAAsAACgA9TjAABAA9XlA9WXAAFiAAICAACgA9ajAABAAACeA9tZA9eTAABsA9kfA9hlAABuA9jXAAG4AAAcA9mjAABAA9sLA9rlA9qXAAFiAAICAADgAAEaAADmA-mLA-NVA-GTA-DfA90lAADMA92jAABAA94XAAC-A96ZAADoA98bAADAA9-dAADEA-AnAACuA-CpAADGAABaA-FjAABAAACUA-IjAABAA-MfA-LZAADoAAC6AACUA-bTA-YfA-RXAAC-A-XZA-UjAABAA-WlAABwAAAcAADmA-ajAABAAACUA-djAABAA-lfA-kZA-jlA-iXAAFiAABWAAG2AAC6AACUA-yTA-vfA-qjAABAA-uZA-tlAABwAACgAACeA-xjAABAAACUA_AVA-_ZA-4lA-3XAAFiAABWA--fA-9XA-8jAABAAACgAABWAAGMAAFaAAAQBAlLA_4JA_ZVA_GTAAAQA_QfA_JZAADoA_LlAABuA_PbA_OjAAD0AACoAACKA_YXA_TZAADoA_XjA_WlAAAiAABwAABUAABKA_dTA_cZAABsAADmA_nfA_glAABuA_mXA_lZA_kjAAAsAACoAADmAAAcA_3lA_2jA_1XA_0ZA_zbA_ydA_xnA_wpAABaAADeAABmAACiAAB2AADmAABKAACoAADgBAKTBAJfBAEVA_9lAADMBADjBAAZAABUBACXAAICAAH8AACoBAIjBAHZAABUAADmAACoAAAmBAkfBATVBASXBAPZAADoBARlAAAiAACMAABWBAjlBAijBAhXBAgZBAfbBAedBAdnBAcpAABaAAF8AABmAACiAABkAADmAABWAACoAAHiAAAmBBXZBAuTBApJAABsBAtfBAsjAABUAACoAAAmBBEfBAzJBAylAABuAAGKBBDVBBCXBBBjBBAbBA_dBA-lBA9nBA8pAABaAAF4AABmAAGKAAF2AABkAACoAABWAAAQBBWVBBVJBBUjBBTXBBSbBBRdBBQlBBPnBBOpAABaAAF4AABmAAGKAACkAAB2AABKAACoAAAmAACmBBtjBBmTBBllBBeJBBdXAAAaAACcBBkVBBjfBBiXAAICAACcAAAmAADmAAGKBBsJBBrfBBqlAABuAAGKAAHEAAFaAACeBESPBDHhBCWJBBzfAAEuBB_VBB-LBB3NAAAIBB5TAAAQBB7jAABABB9XAAAwAAICAACGBCJTBCCNAAAIBCIZBCFlAADyBCHXAABWAAAcAADmBCVlBCMjAABABCUZBCPNAAAIBCTLBCSXAAFiAAICAACGAABUAADgBCwVBCvLBCaNAAAIBCmTBCdfAAGSBCllBCgZAAHwBCiXAAAwBCkjAABAAAAsAABuBCuZBCplAAHwBCrjAABABCtXAAAwAAAaAABsAACGBDGTBC5fBC0XAAC-BC4ZBC3lAABwAAAcAADmBDFlBDEZBC9NAAAIBC_jAABABDDLBDCXAAFiAAH6AACGAADmAABuAAAWBDJNAAAIBERLBDwVBDfJBDOTAAAQBDYfBDRjAACUBDXlBDUXAAAwBDWZAAGAAAGYAABqBDeZBDbjAADkBDdbAADiAABQAAByBDvfBDoTBDjjAAEaBDnZBDmlAABwAABqAAGYBDuZBDrXAAAwBDtjAADkAAECAABsAAAmBEETBD7JBD4jBD1fAACUBD3ZAAC6AADmBD6XAABWAAGuBEDfBECZBD_jAABUBEBlAABwAABqAADmAAAmBEQJBEPfBEIjAACUBEOXBENZBEMlAAEMAABqAADmAAGuAAGqAAAWAACGBG-VBG9LBFmJBEtNBEifBEZjAAGsBEbhAAAmBEdXAAHQBEhlBEgZAAGAAAAKAAAMBEkXAAHQBEsZBEnjAAFqBErlBEqTAAAQAAICAAAMAAAKBFNhBE6bBExfAAHUBE3lBE0XAAFiBE2ZAACsAAAKBE5jAABAAAAyBFCXBE9fAAHWBE_jAABABFBTAAAQAABQBFMZBFFjAABABFLlBFITAAAQBFKfAAGAAABQAAAMAAAKBFljBFUfBFRZAAF-BFTbAAD0AABYBFWTAAAQBFkZBFjXBFibBFhdBFglBFfnBFepAABaAABoAABmAABqAAB0AAB2AABKAAByAACoBGYTBGHfBF0hBFrjAABABFtbAADABFvXAAC-BFzZBFylAABwAAAMAAAKBGANBF3jAAIABF5bAAGCBF7XAAHQBF_ZBF-lAABwAAAMAAAKBGGjBGDZAABUBGFXAAICAAAKAACoBGLhBGKjAABAAACUBGXNBGOXAAHQBGWlBGVZBGSbAAGCBGUjAAFqAACUAAAKAAAMAAAmBG8ZBGdNBGcXAAHQAABWBGrhBGilBGhbAACsAABkBGqXBGpfBGobBGnjAABAAAAyAABkAABuAAAMBG7fBG6XBG5bBG4jBG3dBG2lBG1nBG0pAABaAABoAABmAABqAABgAACoAABkAABWAAAmAABsAACGBJALBIBTBIAXBHPhBHEfAAC-BHMJBHLbBHIlAAFiBHKjAABAAAAyAAFkBHOjAABAAACUBHtNBHcfBHbbBHUjAABQBHWJAAFoBHaZBHZlAABwAAAyAADmAAFkBHeJAAFoBHsbBHrjBHqZBHpdBHolBHnnBHmpAABaAADUAAEKAABuAACiAADmAACUAAFkBH_jBHwfAAICBH-bBH9JBH8ZBH7dBH6lBH5nBH4pAABaAABoAABmAABqAACiAADmAAAmAAFkAACoAAFeBI_JBIofBINhBIMXBILbBIIlAAFiBIKjAABAAAAyAAFkAAFeBIXNBIWXBIVbBISjAAGsBIUlAAGwAAAyAAFkAAFeBInXBImbBIljBIkZBIjdBIilBIhnBIgpAABaAABoAABmAABqAACiAADmAACoAAFkAAFeBIshBIrjAABAAAFgBI-NBI9XBI8bBI7ZBI6jBI5dBI4lBI3nBI2pAABaAADeAAGoAADgAACiAAFgAADmAAFkAAFeAAGqAAAWAACGBcDBBP0PBNRRBK8VBJHLAAAUBJJZAAHuBKDTBJMJAADqBJifBJfhBJQNAAEABJSbAAA4BJUXAAAkBJWdAAFQBJYjAAEWBJalAAFSBJcnAADcBJepAAFWAABaBJhjAAEWAAFKBJ8hBJzNBJmlAABqBJobAAA4BJqdAAFQBJsXAAAkBJujAACoBJwnAABmBJypAABoAABaBJ1bAAA4BJ7lBJ4XAAAMBJ6jAAAyAAGOAACOBKClBJ_XAAAMBKBjAAAyAAFKAABcBKvhBKYNBKHlAABqBKXfBKKJAAAmBKMbAAA4BKOdAAFQBKQXAAAkBKSjAACoBKUnAABmBKWpAABoAABaAABwBKqfBKpJBKclAABuBKebAAA4BKgdAAFQBKiXAAAkBKkjAACUBKmnAAEKBKopAADUAABaAACCBKujBKtlAAAyAABwAABUBK7fBK0JBKzlAABuAABcBK6lBK3XAAAMBK5jAAAyAAFKAABcAAB8BK-LAAAUBMOJBLhTBLCZAABsBLgNBLVhBLGfAAAmBLIXAABWBLKbAABkBLMjAACoBLOdAABgBLQlAABqBLSnAABmBLUpAABoAABaBLflBLYXAAAMBLafAABuBLcbAABkBLejAAAyAAFKAABcAAAqBLtfBLklAABuBLshBLnNAAAmBLrZBLqXAAAKAAH2AAAqAABcBMBhBL2NBLxjAACoBL1ZBL0XAAAKAAICAABUBMAZBL5XAAAKBL7bAABYBL_jBL-lAAAyAAGkAABQAAAqBMNZBMMNBMFbAABYBMHXAAAKBMLjBMKlAAAyAABcAABQAACmAAB8BM-NBMphBMSjAACoBMkfBMjTBMWZAAByBMYXAABKBMabAAB2BMcdAAB0BMelAABqBMgnAABmBMipAABoAABaAAAQBMoZBMnbAABYAAD0AAF-BM3ZBMsbAABYBM2lBM1TBMwfAABwBMyXAAAKBM0jAAAyAAD0AAAQAABcBM9fBM8jBM7lAAAyAABcAAFKAAHmBNQZBNHfBNCXAAAKBNGTBNFlAABwAAH2AAAQBNPhBNOlBNLbAABYBNNjAAAyAAD0AACOAAAmAAAqBOhJBN2VBNVTAADqBNhhBNgNBNZLAAAUBNbfAAAmBNdjAACoBNfXAAAkAAICAABCBNtfBNkjAACUBNsNBNnXAAAkBNrZBNqlAAEIAABcAAFKAABCBN1ZBNwjAABSBN0NBNzXAAAkAAICAABCAAB8BN4LAAAUBOgNBONhBN8fAAAmBOETBN_XAABWBODZBOClAACMAAAiAADoBOMlBOHjAACoBOLZBOKXAAH8AAICAABUAADMBOVTBOQXAABWBOUZBOTjAAC6AAEOAADoBOffBOYjAACUBOeXBOdZBOclAAEMAABcAADoAAEOAADwAABCBPRhBPQNBOlLAAAUBO7VBOyTBOpfAAEABOxlBOsZAAD8BOuXAAAkBOwjAACoAAAsAABuBO6ZBO1lAAD8BO3jAABSBO5XAAAkAAAaAABsBPPTBPGfBO_XAABKBPFZBPCjAABUBPElAABwAAAiAADoBPOZBPNlBPKbAACKBPMjAACoAAD0AABuAADoAAAQAABCBPzfBPmVBPfTBPWjAAEWBPeNBPZLAAAUBPdZBPclAABwAABcAAFKAABCBPlZBPiXAAAkBPkjAABSAAEQAABsBPoLAAAUBPyNBPxTBPwZBPtjAABUBPvlAABwAABcAADoAAAQAABCAABOBXwRBVRNBSehBQ1LBQmTBQPfBP8VAACmBP-JAAAmBQAZAAByBQCjAABEBQEXAAE6BQGbAAE-BQIdAAB0BQKlAABqBQMnAAFABQOpAABoAABaBQjJBQSZAABsBQUVAAAQBQWXAAA6BQYjAABEBQabAAA8BQcdAABgBQelAABqBQgnAAFABQipAABoAABaBQljAABEAACUBQojAABEBQwfBQrJAAAmBQvZBQuXAAB-AABWAAC6BQ0ZBQzXAAB-AAICAABUBRlJBRSTBQ5fAAAmBRLVBQ8ZAABsBQ-jAAHoBRAXAAAkBRCdAABgBREbAAA4BRGlAABqBRInAAHMBRKpAABoAABaBRNZAABsBRRXBRQjAAECAADkAAAwBRUfAAAmBReVBRbjBRYZAABSBRalAABqAABwBRdXAAAkAAICBRkjBRhZAAGYBRjlAABqAABwAAEaBSLVBSCTBR5fBRqjAAEWBRsZAAByBRudAAB0BRwXAAAkBRybAAA4BR0lAABqBR2nAADcBR4pAABoAABaBSBjBR8ZAABSBR-XAAAkBSAlAABqAAEMAACUBSGjBSFXAAAkAABWBSKfBSJXAAAkAABWAACUBSdTBSUfBSPZAAByBSTjBSSbAABQAADiAADkBScjBSXlAABqBSbXBSaZAAGYAAGAAAAwAACUAAAQBTcVBTBTBSsJBSjLAAAQBSlZAABsBSrjBSofAAEWBSqlAAG8AABcAAFKBS4fBSvjAAEWBSzLBSyZAADoAAFKBS3ZBS2lAABwAABcAAFKBS6XAAAkBTAZBS9LAADoBS_jAABSAACUAAHABTTZBTELAADoBTQJBTLfBTIjAAAsBTKlAABuAABcBTNjAABSBTPXAAAkAAICBTSXAAAkAABWBTbfBTYJBTXlAABuAABcBTaXAAAkAABWAAB8BUWJBT1LBToTBThZAABsBTnlBTkXAAAaBTmjAAA2AAFKAABcBTsfBTrlAABuAABcBT0ZBTvXAAB-BTzjBTylAAA2AABcAAICAAB8BUBTBT4ZAABsBUAjBT_XBT8fAAICBT-lAAAaAABcAAAwAADkBUFfBUElAABuAABcBUVjBUUZBUTXBUSbBURdBUQlBUPnBUOpAABaAABiAAEeAABcAAB4AADiAAAwAAB8AAEaBUyLBUjZBUilBUbXAAAgBUhTBUefAABwBUgjAAA2AACUAABWAABcBUpfBUojBUnlAAA2AABcAAFKBUxTBUwXBUvjBUulAAAgAABcAACUAAHAAAB8BU-fBU9TBU4jBU3XAAICAAAwBU8ZBU7lAABwAABcAADkAAAQBVQTBVPZBVOXBVNbBVMdBVLjBVKlBVJnBVIpAABaAABiAAEKAABcAACUAAGmAADiAAAwAAHmAAAQBXZZBWWJBVrLBVWTAABsBVYVAADoBVilBVbfAABuBVdXAAAgBVhhBVgjAAA2AAICAABKBVqhBVpjBVmfAAAsBVoXAAB-AAAGAAG0AABcBV5VBVuTAABsBVwjAABSBV4hBVzXAAAkBV3fBV2lAABuAAAGAAICAACoBV7TAABsBWFfBV-lAABuBWEXBWDhBWCjAAAsAAG0AABcAAAGBWVhBWUXBWTjBWSbBWRdBWQlBWPnBWOpAABaAAF0AAEeAAGkAAFyAADiAAEaAAAwAACmBWyfBWhVBWeTBWbjAABSBWdlAABwAAG0BWgXAAAkAABWBWrLBWolBWlTAABwBWnXAAAgAABWBWqXAAB-AAAGBWxTBWujAABUBWwlAABwAAG0AAAQBW8VBW1XAAAkBW7hBW6lBW5jAABSAACUAAAGAAAmBXGLBXFlBXEhBXBXAAAgBXDjAAA2AACUAAAmAACOBXYTBXXhBXWlBXVbBXUXBXTdBXSjBXRnBXQpAABaAAFuAAEKAACUAAFyAAAwAADiAACOAAAmAAAQBXvjBXuXBXdVAAAkBXtLBXmJBXhTAAA6BXjlAAAgBXlfAABGAABwBXolAAAgBXsfBXrTAAICAACCAACOAAAqAAAEAAE8BaQhBaPNBY6JBYLLBX2jAABEBYCTBX5VAAAQBX7bAAA8BX9XAAA6BYBZBYAlAACMAAAMAAAKBYEfAAAmBYKbBYJZBYIlAAGEAAAyAABUAABQBYdVBYObAAA4BYWTBYRjAAHoBYVZBYUlAACMAAAyAABYBYcZBYZjAABSBYbfAAAmAABQAABYBY5ZBYgfAAAmBYqTBYpXBYobBYljAAECBYnlAACMAAAyAADiAAAwBY4XBY3bBY2jBY1dBY0lBYznBYypAABaAADGAAEeAADMAADEAAEaAADiAAAwAADoBZ8TBZffBZIVBY_jAAEWBZBbAAA4BZDXAAAkBZHZBZGlAABwAAAMAAAKBZULBZLbAAE-BZNXAAE6BZTZBZQjAABEBZSlAABwAAAMAAAKBZeZBZdXBZYjAABUBZcbBZblAABwAAAyAADiAAAwAADoBZnVBZmjBZjXAAAkBZlZAABSAAAKAACUBZrLBZqjAABEAACUBZ7ZBZ6lBZ5bBZ4XBZ3dBZ2jBZ1nBZ0pAABaAADUAAEKAACUAADEAAAwAADiAABuAADoBaOZBaBVBaAXAAAkAABWBaNLBaMbBaFlAAGEBaLXBaKfBaJjAABEAAAyAABuAAAMAABkAAAQAABsAABCBcCNBbHfBbGjBabTBaWVAAEWBaYZAABUBaaXAAICAAAKBazJBaiVBafZAABSBahbAAA4AABYBakLAABGBayXBaxbBawZBavdBaulBatnBaspAABaAABiAABeAABcAADEAADoAADiAAAwBbFXBa2VAAAkBbEbBbDLBbCZBbBdBbAlBa_nBa-pAABaAABiAABeAABcAABgAABsAAAQAABkAABWAAFmBcBJBbqTBbRVBbMbAAA4BbQZBbPjAABSAAFmAABYBbZLBbUbAAA8BbYZBbXjAABMAAFmAABYBbpXBboZBbnbBbmjBbldBbklBbjnBbipAABaAABiAABeAABcAADEAAFmAADiAADoAAAwBcAZBbvVBbubAAA4AAB6Bb_LBb-bBb9XBb8jBb7dBb6lBb5nBb4pAABaAABiAABeAABcAAB4AAFmAABIAAB6AADwAAB8AABOAABCBl5hBisNBfxRBd4PBctZBcWTBcLJAABsBcNfAAByBcPlAABqBcVLBcSVAADoBcUXAAAKAAAcAAGMBcYlAABqBcmVBcbLAADoBcdjAACoBcjJBcgfAAAmBcibAABYAABQBclXAAAKAAHyBcsfBcpJAAAmBcrXAAAKAAAcAADgBcvlAABqBdXfBdETBczJAAAmBdDVBc2LAACmBc4bAAB2Bc6XAABKBc8dAAB0Bc-jAACoBdAnAABmBdCpAABoAABaAADmBdGJAAAmBdWLBdVVBdKbAADiBdMXAAAwBdOdAADEBdQjAACoBdSnAABmBdUpAABoAABaAADmAAFaBd3TBd2VBdnJBdcbAABkBdeXAABWBdgdAABgBdijAACoBdknAABmBdmpAABoAABaBd1LBdqbAADiBdsXAAAwBdudAADEBdwjAACoBdynAABmBd0pAABoAABaAAGMAADmAABwBekJBeNZBd8TAABsBd-fAAAmBeGVBeBjAAGYBeDLAADoBeFlAABqAACgBeIjAAGYBeMLBeLlAABqAADgAAEaBejVBeYLBeRfAAAmBeTTAAAQBeXjBeWlAABqAABwAABUBeafAAAmBeijBefTBeeXAAECAACcBehlAABqAABwAACeAADmBfULBe3VBeoZAADoBeyTBerfAACmBetlAABqBexjBewXAAD4AAEMAACUBe2jBe1XAAD4AABWAAC6BfFTBe8fBe7ZAAByAADmBe-lAABqBfEXBfDZBfCjAAGYAACUAADmAAAcBfPfBfOZBfNXBfKjAAGYBfMlAABqAAG2AABWAADmBfTjBfSlAABqAADgAACUBfmTBfbZBfYfAAByBfalAABqAAGMBflVBfkjBfhfBfgbAABQAAHCBfjlAABqAAGMAACeAADmBfwZBfvVBfqjAAGYBfufBftlAABqAACgAACUAAAQAAFaBg9PBgSJBf1fAAAmBf_VBf-LBf5jAACoBf7TAAAQBf9XAAAwAAICAACGBgHTBgCXAABWBgGZBgFlAACMAAAcAADmBgRlBgQZBgLjAACoBgPLBgOXAAH8AAICAACGAADmAADgBgoVBgnLBgeTBgXfAACmBgZjAACoBgdlBgcZAAFcAAAsAABuBgmZBghjAACoBgjlAAFcBglXAAAwAAAaAABsAACGBg8TBgxfBgsXAABKBgwZBgvlAABwAAAcAADmBg7LBg6lBg5ZBg2XAAH8Bg4jAACoAAH6AADmAABuAACGAAAWBhvVBhQJBhPLBhGZBhDjAAFYBhFlAAFcAAAyBhITAAAQBhKfAAAmBhOjBhNXAAD4AAAKAABUAACGBhiTBhVfBhULAACmAACGBhhlBhaZBhZLAAFcAACGBhgLBhfjBheXAAD4AAAKAAAsAACGAABuBhuZBhnlBhmLAAFcAACGBhtXBhsLBhrjAAD4AAAyAACGAAAMAABsBirLBiMJBiLXBiKbBh1fAAAmBh9TBh8ZBh5jAAECBh7lAACMAAAyAADmBiJZBiIjBiHdBiGlBiFnBiEpAABaAADeAAGoAADgAACiAAFgAADmAAFkAAFeBiqTBiZfBiYXBiXbBiSjAABQBiWZBiVlAABwAAAyAADmAAFkAAFeBipXBiobBinjBimZBildBiklBijnBiipAABaAADUAAEKAABuAACiAADmAACUAAFkAAFeAAAWAACGBkQVBkPLBjsPBjrRBjQJBizTAAAQBjFfBi2ZAADoBi4lAABuBi6bAADiBi8XAAAwBi-dAADEBjAjAACUBjCnAAEKBjEpAADUAABaBjHZAADoBjJXAAAwBjPjBjMbAADiBjOlAAAyAABwAABUBjSZAADoBjkfBjjTBjWXAAAwBjYbAADiBjajAAEaBjcdAADEBjelAADMBjgnAAEeBjipAADGAABaAACCBjqlBjnXAAAMBjpjAAAyAAGOAACOAABCBkORBj9JBjwZAADoBjyTAAAQBj8jBj7XBj4fBj3bAAD0AACIBj6lAAAiAABwAAAEAAE8Bj_ZAADoBkHfBkGTBkFXBkEjAAICAAE8AAAEAACCBkNjBkMXBkLlAAAiAACOAAAEAACUAABCAAACBl4RBk5PBkmJBklZBkWTAABsBkcfBkZlAABuBkbXAAAKAAAcBkklBkfXAAAKBkhbAABYBkjjAAAyAABQAADgAADmBk4ZBk3TBkufBkrXAAAKBktlAABwAAAcBk2lBkxXAAAKBkzbAABYBk1jAAAyAAH4AACOAAASAADmBl3ZBlYTBk9JAABsBlHfBlGXBlBjAABUBlFLBlElAABwAAG0AAACAAC4BlXlBlWLBlVXBlUbBlTdBlSjBlRnBlQpAABaAAFuAAEKAACUAACiAADOAAC4AAACAACOBlkfBljJBlclAABuBliXBlhLBlgjAAAsAAG0AAACAAAGAAASBl2LBl1JBl0XBlzjBlybBlxdBlwlBlvnBlupAABaAADeAAFwAADgAACiAADOAAHcAAC4AAASAAACAADmAABCBqpVBowLBnLRBmcPBl_ZAADoBmRfBmGJBmDTAAAQBmFlAABuAABcBmKTBmJjAAEaAAFKBmQlBmNXAAAMBmPjAAAyAAFKAABcBmbTBmUJAAAQBmalBmXXAAAMBmZjAAAyAAFKAABcAAB8BmmJBmfZAADoBmhTAAAQBmlfBmklAABuAABcAAB8BnANBm1fBmsTBmrlAADMAABcBmuZAADoBm0XBmzjBmylAAAiAABcAAC6AABWBm3ZAADoBm_TBm-XBm9jBm8lAAAiAABcAACUAAHAAAB8BnKfBnDZAADoBnJjBnITBnHXAAICAAAEAACCAACoAAAmBn5PBnkJBnPTAAAQBnbfBnSjAACUBnaNBnZlBnWXAAAwBnYZAAGAAAFKAABcAABCBnjZBniNBnfjAADkBnhXAAAwAAICAABCAAB8Bn4fBnvTBnojAAEaBnuNBntZBnslAABwAABcAAFKAABCBn3ZBn2NBnzXAAAwBn1jAADkAAEQAABCAABsAABOBovNBoUJBoTjBoCfBn_ZAAF-BoBbAAD0AABYBoETAAAQBoSZBoRbBoQXBoPdBoOlBoNnBoMpAABaAABiAABeAABcAAB4AABIAAB6AAB8AAFmBoufBodTBocjBoZZAABUBobXAAICAAAKAAFmBotXBosZBorbBoqjBopdBoolBonnBompAABaAABiAABeAABcAABgAAFmAABkAABsAABWAABOAABCBqoRBphPBpOJBo9TBo2ZAABsBo8lBo5XAAAMBo7jAAAyAAFKAABcBpBfBpAlAABuAABcBpNZBpEbAABYBpMNBpHXAAAKBpLjBpKlAAAyAABcAABQAAACAAB8BpgNBpflBpaZBpTXAAAKBpXTBpWfAABwAAA-BpZjAAAyAAHsBpeTBpdjAAAyAAFKAAFaAABcAAACBqnNBqKJBp5ZBpmTAABsBpqfBpplAABuAABcBp4jBp3XBp2bBp1dBp0lBpznBpypAABaAABiAAGiAABcAAB4AAGgAAGeAACaBqJjBqCfBqBXBp-TAAICBqAlAABuAABcAACcBqITBqHXBqGlAAAaAABcAACcAAB8AACaBqUTBqTfBqSjBqPZAABUBqRXAAICAACcAACaAAA-BqmfBqlZBqkXBqjjBqibBqhdBqglBqfnBqepAABaAABiAAGiAABcAAF2AABkAACaAABWAAFaAAA-AAACAACGBtFNBr4RBr3ZBrEPBq3TBqwJAABsBq2lBqzjAAAyBq1bAABYAADYAABcBrDfBq8JBq7lAABuAABcBq-XAAAKBrClBrBjAAAyAAC2AAAcAAD-BrgTBrHJAABsBrPfBrKjAABUBrOLBrNlAABwAABcAACaBrfLBreXBrdbBrcdBrbjBralBrZnBrYpAABaAABiAAEKAABcAACUAACiAAGcAAGaAAA-Br2fBrlJBrklAABuAABcBr1LBr0jBrzXBrybBrxdBrwlBrvnBrupAABaAABiAAHkAABcAACiAABkAABWAAHaAAAQAAD-AADmBtELBsXPBsMJBsLZBsCTBr_jAAC6BsBXAABWAAC2BsKfBsFjAACUBsJXBsIlAAEMAABcAAC2AAD-AADmBsWTBsVfBsUZBsRjAABUBsTlAABwAABcAADmAABOAAAWBs7JBs6ZBs5jBsqTBspXBsefAABUBsobBsndBsmlBslnBskpAABaAABiAABeAABcAACiAAFkAAFeBs4fBs3XBs2bBs1dBs0lBsznBsypAABaAABiAABeAABcAACiAAFkAAFeAAD-AAFmAADmBtDTBtCfBtBjBtAZAABUAADmAAFmAABOAAAWAACGBtrRBtYPBtXZBtQJBtLTAABsBtPfBtOlAABuAABcAAD-BtWfBtVTBtUlAABwAABcAAASAAAmAADmBtqLBtpZBtiJBtdTAABsBthfBtglAABuAABcAAD-BtoTBtnfBtmjAABUAACoAAAmAAASAADmAAACAABCC26HCSZDB_YBB1jhBw0VBuZNBt0RAABCBuIPBt3LAAACBt5ZAADmBuBJBt8TAAASBt-fAAAmBuAjAACoAABUBuHTBuEfAAD-BuGlAABcAABuAABsBuKZAADmBuSJBuNfAAAmBuPTAAASBuRlAABcAABwBuYTBuVfAAD-BuXlAABcAABuAABsBvnRBucLAACGBvKPBunJBugTAAAWBuifAABOBukjAAFmBumZAADmAABUBupZAADmBurjAAFmBu7TBuufAAD-BuwXAAFeBuybAAFkBu0dAACiBu2lAABcBu4nAABeBu6pAABiAABaBu9XAAFeBvJfBvAbAAFkBvCdAACiBvElAABcBvGnAABeBvIpAABiAABaAABUBvWJBvNTAAAWBvPfAABOBvRZAADmBvVjBvUlAABcAABwAABUBvYZAADmBviTBvbfAAD-BvhjBveXAAC2BvglAABcAAEMAACUBvmjBvlXAAC2AABWAAC6BvpZAADmBwdPBwCTBvtfAAD-Bv_JBvwLAAAQBvyjAAHaBv0XAABWBv2bAABkBv4dAACiBv6lAABcBv8nAAHkBv-pAABiAABaBwBlAABcAABuBwcJBwVfBwGLAAA-BwIXAAGaBwKbAAGcBwMdAACiBwOjAACUBwQlAABcBwSnAAEKBwUpAABiAABaBwbjBwYLAACaBwalAABcAABwAABUAABsBwrTBwgfAAD-BwoJBwnXBwklAAAcBwmjAAC2AAAyAAAKBwqlAABcAABuBwzJBwulAABcBwyjBwxbAADYAABYAAAyAABsByuLBw3RAACGBx_PBw6NAAACBxYJBxPTBw-fAAA-BxAZAAFaBxCXAABWBxEjAACaBxGbAABkBxIdAAF2BxKlAABcBxMnAAGiBxOpAABiAABaBxRfAAA-BxTjAACaBxXZBxWXAACcAAICAABUBxqZBxbjAACaBxjfBxeTAAB8BxgXAACcBxilAABcAAAaBxlXAACcBxpTBxolAABcAABuAAICBx-TBx7fBxujAACaBxwXAAGeBxybAAGgBx0dAAB4Bx2lAABcBx4nAAGiBx6pAABiAABaBx9lAABcAABuAABsByTJByCNAAACByElAABcByKZByHTAAFaByJjAAFKAAAyBySXByPTByOjAAHsAAAyByRfAAA-AABwAAAKBylTByifByXZAAB8ByhbByaNAAACBygXBydjAABQByflAABcAAAyAAAKAABYByklAABcAABuBytZByolAABcBysXByrjAAFKAAAyAAAMAABsB0URBznPByyNAABCBzOJBy1fAABOBzHTBy4XAABWBy6ZAABsBy8bAABkBy-jAAFmBzAdAABgBzClAABcBzEnAABeBzGpAABiAABaBzJjAAFmBzNZBzMXAAAKAAICAABUBzQjAAFmBzifBzhTBzUZAAB8BzWbAAB6BzYXAABIBzadAAB4BzclAABcBzenAABeBzgpAABiAABaAAAQBzmZBzlbAABYAAD0AAF-Bz9JBzqfAABOBz0TBztZAABsBzvNAABCBzzXBzyjAAEQAADkAAAwBz8jBz3NAABCBz5ZAAFKBz7lAABcAABwAAEaB0TTB0IfB0BZAAB8B0DNAABCB0HjB0GXAAICAAAwAADkB0SjB0LNAABCB0NlAABcB0RXB0QZAAFKAAGAAAAwAACUAAAQB1EPB07JB0iNB0ZfAAAmB0hZB0cjAACoB0eTAACCB0gXAAAEAAICAADoB0ufB0tZB0mTAAB8B0oXAAHAB0qjAACUB0slAABcAAAiAADoB04TB03ZB0yXAABWB00jAAC6B02lAABcAAAiAADoB06lAABcAADMB1DZB1CTB0_fAAB8B1BlAABcAABuAAAQAADoB1iZB1RfB1ITAAB8B1QJB1LlAABcB1PXB1OjAAFKAAAyAAAMAAAQB1dJB1aTB1VlAABcB1ZXB1YjAAFKAAAyAAAMB1cjAAFKAAEaB1hTB1glAABcAABuAAAQAADoB4xNB3OVB1nRAABCB2nPB1qZAADmB2KTB1_fB1uLAAACB1wJAAASB1yXAAC4B10jAAHcB12bAADOB14dAACiB16lAADgB18nAAFwB1-pAADeAABaB2BJAAASB2JlB2EXAAAGB2GLAAACB2IjAAG0AAAsAABuB2mJB2dfB2OlAACOB2QLAAACB2SXAAC4B2UbAADOB2WdAACiB2YjAACUB2anAAEKB2cpAAFuAABaB2fXAAC4B2ljB2iLAAACB2klAAG0AABwAABUAABsB27JB2qZAADmB2sTAAASB22fB2vlAACOB21XB20bB2zjAAH4AAAyAABYAAAKB26XB25lAAAcAABwAAAKB29ZAADmB3NTB3IfB3BlAADgB3HXB3GbB3FjAABQAAAyAABYAAAKB3MlB3LXAAAcAAAKAABuAABsB3QLAAACB30PB3TRAABCB3lJB3kZB3dfB3YjAACUB3aXAAAEB3clAACOAAAiB3fTAACCB3hXAAAEB3jjAAE8AAICAADoB3zZB3yTB3pjAAE8B3rXAAAEB3vfB3ulAABwAAAiB3xbAACIAAD0AAAQAADoB32RAABCB4SJB4RZB4AfB37lAACOB3_XB3-jAAGOAAAyAAAMB4CTAACCB4QXB4PbB4OjB4NdB4MlB4LnB4KpAABaAADGAAEeAADMAADEAAEaAADiAAAwAADoB4wTB4ffB4eZB4dXB4YjAABUB4cbB4blAABwAAAyAADiAAAwAADoB4vZB4ulB4tbB4sXB4rdB4qjB4pnB4opAABaAADUAAEKAACUAADEAAAwAADiAABuAADoAAAQB7tRB6iPB5xVB42LAACGB5WJB45TAAAWB5LfB48XAAFeB4-bAAFkB5AjAACUB5CZAADmB5EdAACiB5GlAABuB5InAAEKB5KpAADUAABaB5NXAAFeB5PbAAFkB5VjB5SZAADmB5UlAAAyAABwAABQB5YXAAFeB5abAAFkB5wfB5pTB5eZAADmB5gjAAFgB5idAACiB5klAADgB5mnAAGoB5opAADeAABaB5rZAADmB5vjB5ulAAAyAACMAAECAAAmB6RJB6ATB51ZAABsB59lB54XAAAMB56LAACGB58jAAAyAAD4B5_LAACGAAFcB6OfB6DlAABuB6LZB6GLAACGB6IjAAAsB6KXAAAKAAD4B6NLAACGAAFcB6QLAACGAACmB6TLAACGB6dZB6cTB6bfB6YjAABUB6aXAAAKAAD4AAAmAAAQB6hjB6glAAAyAAFcAAFYB7OJB65VB6mTAAAWB6yfB6pLAACGB6rlAABuB6tZAADmB6xXB6wjAAH6AACoAAH8B64XB61ZAADmB63lAAAcAABwAABKB67LAACGB7FTB6-ZAABsB7EjB7DlB7CXAAAaAAAwAAFcAACoB7NfB7MjB7JlAABuB7LZAAAsAAFcAACoAACmB7sfB7jVB7cTB7TlAADgB7VZAADmB7bjB7YLAACGB7aXAAICAAH8AACoB7iXB7fZAADmB7hlAAAcAACMAABWB7lLAACGB7rjB7qTB7pXAAICAAAwAAAQAACoAAAmB9nPB88JB8NLB78TB7zZAAFaB71VAAAQB77jB74fAACUB76lAACgAABqAAGYB8IZB7_VAADmB8BjAACeB8FfB8ElAAGMAABqB8HbAAHCAABQB8MfB8LlAAGMAABqAAByB8rVB8eTB8VfB8SjAACUB8UlAADgAABqB8XZAADmB8ZXAABWB8djB8clAAG2AABqAAGYB8ofB8nlB8iXAAAcB8kZAADmB8mjAACUAAGYAABqB8qZAADmAAByB87ZB8yTB8vjAAC6B8xXAABWAAD4B86fB85lB82jAACUB84XAAEMAAD4AABqAACmAADoB9UZB8_VAADmB9LLB9KfB9DjAACeB9HTB9GlAABwAABqB9JXAACcAAECAAAmB9TfB9STB9PjAABUB9RlAABwAABqAAAQAAAmB9mTB9lfB9eVB9djB9aLAAEaB9clAADgAABqAAGYB9kjB9jLB9ilAACgAABqAADoAAGYAAAmAABsB-zZB-ylB-LfB9sTAABwB9uVAADmB9-JB9xLAAGMB99bB98XB97dB96jB95nB94pAABaAABoAABmAACoAADEAAAwAADiB-KbB-JXB-IdB-HjB-GnB-FpAABaAABoAABmAACoAABgAABWAABkB-fTB-eJB-PLAAFaB-RVAADmB-dbB-cXB-bdB-ajB-ZnB-YpAABaAABoAABmAACoAADEAAAwAADiAAAmB-xJB-iVAADmB-wLB-vbB-uXB-tdB-sjB-rnB-qpAABaAABoAABmAACoAAB0AABKAAB2AACmAAAmAABqB_LTB_KlB-9VB-4fAADgB-8JB-7XAAAcAAAKAAAmB_JLB_IjB_DJB_CXAAHyAAAKB_HfB_GbAABQAABYAAAmAACoAADoAABqB_XJB_WfB_VlB_QLAAGMB_UVB_TXAAAcAAAKAADoAABqAAByAABsCLoPCDtRCBOhB_dNAABCCAZfB_gJAABOB_4TB_jZAAB8B_1VB_mLAADwB_obAAB6B_qXAABIB_sjAAFmB_udAAB4B_wlAABcB_ynAABeB_0pAABiAABaB_3bAAB6AAA4CASVCALLB_8XAAAwB_-ZAADoCAAbAADiCACjAAFmCAEdAADECAGlAABcCAInAABeCAKpAABiAABaCARbCAOZAABYCAQjAAFmAABMAAA8CAYbCAVZAABYCAXjAAFmAABSAAA4CAbjAAFmCBHTCAwJCAfXAABWCAvVCAibAABkCAkLAAAQCAmZAABsCAodAABgCAqlAABcCAsnAABeCAupAABiAABaAAAkCBCVCBBLCA0XAAAwCA2bAADiCA4ZAADoCA6dAADECA8lAABcCA-nAABeCBApAABiAABaAABGCBGZCBFbAABYAAA4AABSCBNVCBMZCBLXAAAKAAICAABUAAEWCBQNAABCCCmJCBlTCBUZAABsCBiVCBXLAAAQCBZbAABkCBhlCBcXAAAMCBefAABuCBgjAAAyAABEAAGECBkXAABWAAAkCCDfCB8VCB5LCBqZAADoCBslAABuCBubAADiCBwXAAAwCBydAADECB0jAACUCB2nAAEKCB4pAADUAABaCB7jAACUAABECB-jAACUCCCXCCBZAAAKAABSAAAkCCbVCCQLCCHZAADoCCJXAAAwCCPjCCMbAADiCCOlAAAyAABwAABUCCabCCZXCCUZAAAKCCYjCCXlAAAMAABwAABEAAE6AAE-CCljCCkbCCjXCCgZAAAKCCilAAAMAABwAAAkAAA4AAEWCDWLCDFVCCqZAADoCDEfCC7TCCuXAAAwCCwbAADiCCyjAAEaCC0dAADECC2lAADMCC4nAAEeCC6pAADGAABaCC9XAAAwCC_bAADiCDDjCDClAAAyAACMAAECAAAmCDVbCDOTCDJZAABYCDNjCDMfAABQAAAmAABSCDUjCDRZAABYCDTlAAAyAACMAAHoAAA4CDsjCDhTCDgfCDbbAABQCDdZAABUCDflAAAyAAGEAAAmCDrVCDqbCDpXCDmZAAAKCDolAAAMAACMAAA6AAA8AAAQAABECGNNCEGZCDxjAAE8CDzXAAAECEFVCD2LAAAqCD-JCD9lCD6fAACOCD8TAACCAAICAAAgCEETCEDlCECfAABwAABGAAAgAAA6AAAkCFKJCEvfCEmVCEdLCEMTAAAQCEOhAAAmCEQlAACOCESbAADiCEUXAAAwCEWdAAFyCEYjAACUCEanAAEKCEcpAAFuAABaCEflAACOCEhhAAAmCElXCEkjAACUAAA2AAAgCEuXCEphAAAmCErlAAAGCEtjAACUAABSAAAkCFBVCE4LCEzTAAAQCE3jCE2lAAG0AABwAABUCE8lCE7XAAAGAAB-CFATCE_XAABWAAAgAABwCFFTCFEXAABWAAAkCFJjCFIlAAG0AABwAABSCF2LCFpVCFoTCFffCFQhAACmCFSXAAAwCFUjAAEaCFWbAADiCFYdAAFyCFalAAGkCFcnAAEeCFepAAF0AABaCFnlCFiXAAAGCFkhAABcCFmjAAG0AAAsAABuAABsCF1TCF0jCFthAACoCFzXCFwfAAICCFylAAAGAABuAAAkAABSAABsCGMTCGLVCGClCF7hAABcCF9jAAG0CGBfCGAXAAAGAAB-AAAsCGKfCGJXCGGhAABKCGIjAAICAAA2AAAgAABuAADoAABsCJBhCIEVCHLJCGwLCGlfCGUTAAAQCGWZAAHmCGYXAAAwCGabAADiCGcdAAGmCGejAACUCGglAABcCGinAAEKCGkpAABiAABaCGnTAAAQCGtjCGqZAADkCGslAABcAABwCGvXAAAwAAICCHAZCG7fCG0TAAB8CG2XAAHACG4jAACUCG6lAABcAAAgCG9jAAFKCG_lAABcAAA2CHClAABcCHKXCHFTAABWCHJfCHIjAACUAAA2AABwAAAgCHtLCHiTCHffCHQjAAEaCHSZAAB8CHUXAAAwCHWbAADiCHYdAAB4CHalAABcCHcnAAEeCHepAABiAABaCHhlAABcAABuCHsZCHljAADkCHnXAAAwCHrfCHqlAABcAAAaAAICAABsCH7TCH4fCHxZAAB8CH3XCH0jAAICCH2lAABcAAA2AAB-CH6lAABcAABuCIDZCH-lAABcCICXCIBjAAFKAAA2AAAaAABsCIgTCIPZCIIfAAB8CIMJCILXAABWAAAkCIOlAABcAABuCIfLCIUJCITXAABWAAAkCIafCIZjCIYXAAICAAAkAABSCIejCIdlAABcAABuAAAsAADoCI2JCIrfCIqXCIlZAAHACIpLCIojAACUAABSAADoAAAkCI1jCIyLCIvZAAFKCIxlAABcAABwCI0ZAAFKAADoAAEWCJALCI_ZCI6jAAFKCI-fCI9lAABcAAG8AAEWAABsAAAQCKrLCJ8JCJXVCJGTAAAQCJQfCJJjAACUCJPlCJMXAAAwCJOZAAGAAAGYAABqCJWZCJTjAADkCJVbAADiAABQAAByCJhTCJejCJbfAACUCJdXAABWAAAkCJgXAABWAAAkCJrfCJkjAACUCJqZCJpXCJolAAEMAABqAAAkAABSCJ7jCJ6ZCJ5dCJ4XCJ3bCJ2lCJ1nCJ0pAABaAABoAADcAABqAAA4AAAkAAB0AAByAAEWCKQTCKPfCKGVCKBjAAEaCKFZCKElAABwAABqAAGYCKKjCKJXAAICAAAkCKOZCKNlAABwAABqAABSAAAmCKqfCKZVCKYZCKVXAAAwCKXjAADkAAECAABsCKpZCKojCKnXCKmdCKlbCKklCKjnCKipAABaAABoAAHMAABqAAA4AABgAAAkAAHoAABsAAAmCK7TCK6jCKzfCKwZAABUCKyXAAICAAB-CK5JCK2ZAAC6CK4XAABWAAB-AAAmAABECLTfCLAJCK_jAACUAABECLSZCLRVCLQXCLPjCLObCLNdCLMlCLLnCLKpAABaAABoAAFAAABqAABgAAA8AABEAAA6AAAQAABsCLnVCLmJCLlZCLkjCLjXCLibCLhdCLglCLfnCLepAABaAABoAAFAAABqAAB0AAE-AAE6AABEAAByAAAmAACmCOMRCM9JCMOhCLtfAABOCL7VCL6LCLxNAABCCLzTAAAQCL1ZAADoCL5jCL4lAABcAABwAABUAAAUCMDTCL-ZAABsCMCXCMBjAAEQAABSAAAkCMNjCMGNAABCCMMLCMJZAAFKCMLlAABcAABwAAAUAAEWCMQNAABCCM8LCMnVCMUTAAAQCMefCMXZAADoCMZlAABuCMdbCMcjAAD0AACoAACKCMmXCMhZAADoCMljCMklAAAiAABwAABUAABKCMxTCMqZAABsCMwlCMvjCMuXAAAaAAAkAABSAAD8CM7fCM0lAABuCM6ZCM5XCM4jAAAsAACoAAAkAAD8AAEAAAAUCNpVCNoLCNBNAABCCNVhCNOTCNFfAADwCNNjCNIXAAEOCNKZAADoCNMlAABcAAEMAACUCNUXCNRZAADoCNTjAAEOAAC6AABWCNnfCNgTCNZlAADMCNfjCNcZAABUCNeXAAICAAH8AACoCNmXCNjZAADoCNllAAAiAACMAABWAAAmAAAUCOLTCOAhCN1fCNuZAAB8CN0jCNxNAABCCNzXAAICAAAkAABSCN_jCN4NAABCCN-XCN7ZAAFKCN9lAABcAAEIAAAkAACUCOCNAABCCOKLCOJfCOIjCOHXAAICAAAkAACoAAAmAAAUAADqCQiVCQhLCPSJCOjNCOSZAAAqCOcfCOVhAAAmCOXlAACOCObbCOajAAD0AAAyAABYCOiXCOfTAAAQCOhlAAH2AABwAAAKCO5hCOsZCOnfAAHmCOpjAAFKCOrlAABcAAAyCO4bCOvlAABcCOxTAAAQCO3fCO2XCO1jAAD0AAAyAAAKAABwAABYCPRjCPAfCO9ZAAF-CO_bAAD0AABYCPCTAAAQCPQZCPPXCPObCPNdCPMlCPLnCPKpAABaAABoAABmAABqAAB0AAB2AABKAAByAACoCQATCP1fCPihCPXZAAB8CPZNAACmCPhbCPgXCPdjAABQCPflAABcAAAyAAAKAABYCPuNCPlZAAAqCPtXCPsbCPpjAABQCPrlAAGkAAAyAABYAAAKCP0jCPxZAABUCPzXAAICAAAKAACoCP_lCP4hAABcCP-NCP7ZAAAqCP9XAAH2AAAKAAAmAABuCQgZCQDNAAAqCQPhCQGlAABcCQOXCQNfCQMbCQLjAAFKAAAyAABkAABuAAAMCQffCQeXCQdbCQcjCQbdCQalCQZnCQYpAABaAABoAABmAABqAABgAACoAABkAABWAAAmAABsAAAUCSYLCSXZCReTCQzhCQofAAB8CQwJCQrlAABcCQvXCQujAAFKAAAyAAAMCQylAABcAABuCRLNCQ6fCQ3jAABUCQ5lAABwAAAyCQ8JAACCCRKlCRJbCRIdCRHXCRGjCRFnCREpAABaAADUAAEKAACUAAAkAAFQAAA4AABuCRdlCROfAABwCRcJCRbbCRadCRZXCRYjCRXnCRWpAABaAABoAABmAACoAAAkAAFQAAA4AAAmAABqCSWJCSBfCRohCRjlAABcCRnXCRmjAAFKAAAyAAAMCRyNCRxbCRslAACOCRwXCRvjAAGOAAAyAAAMAAA4CSAlCR_bCR-dCR9XCR8jCR7nCR6pAABaAABoAABmAACoAAAkAAFQAAA4AABqCSFhCSEjAAFKAAEWCSVNCSUbCSTXCSSdCSRjCSQlCSPnCSOpAABaAAFWAADcAAFSAAEWAAFQAAAkAAA4AAEAAADqAAHuAAAUClVBCZuRCXLPCUgVCSfLAACGCTfTCSiJAAAWCS6fCS3hCSmNAAGqCSoXAAFeCSqbAAFkCSsZAADmCSujAAFgCSwdAACiCSylAADgCS0nAAGoCS2pAADeAABaCS5jAAFgAABACTWhCTNNCS-XAAFeCTAbAAFkCTCjAACoCTEZAADmCTGdAACiCTIlAABqCTKnAABmCTMpAABoAABaCTPXAAFeCTRbAAFkCTVjCTUlAAAyAAGwAAGsCTYXAAFeCTabAAFkCTelCTdjAAAyAABAAAFiCThXAAFeCUThCT2NCTljAACoCT1fCTobAAFkCTqJAAAmCTsZAADmCTudAACiCTwlAABqCTynAABmCT0pAABoAABaAAICCUIfCUHJCT6bAAFkCT8jAACUCT-ZAADmCUAdAACiCUClAABuCUEnAAEKCUGpAADUAABaAAFoCUKbAAFkCUSjCURJCUOZAADmCUQlAAAyAABwAAFoAABQCUffCUYJCUXjAACUAABACUabAAFkCUelCUdjAAAyAABAAAFiAAC-CUiLAACGCV6JCVJTCUmZAABsCVGNCU5hCUqfAAAmCUsXAABWCUubAABkCUwjAACoCUydAABgCU0lAABqCU2nAABmCU4pAABoAABaCVDlCU8XAAAMCU-fAABuCVAbAABkCVCjAAAyAABACVFbAABkAACsCVIXAABWAAHQCVbfCVYhCVNNAAAmCVXXCVQlAAAMCVSZAAAKCVWbCVVjAACUAAFqAAGCAAHQCVajAACUAABACVvhCVkNCVfjAACoCVjZCViXAAAKAAICAABUCVujCVtbCVsXCVpZAAAKCVrlAAAMAABwAAHQAAGCAAIACV5jCV4bCV3XCV0ZAAAKCV2lAAAMAABwAAC-AADAAABACW0NCWVhCV-jAACoCWQfCWPTCWCZAAByCWEXAABKCWGbAAB2CWIdAAB0CWKlAABqCWMnAABmCWOpAABoAABaAAAQCWUZCWTbAABYAAD0AAF-CWpbCWiXCWZZAAAKCWhjCWclAAAMCWgTCWffAABQAAGAAAAQAABACWofCWnjCWmTAABQAAAQAABAAAHWCWzfCWulCWtjAAAyAABACWyXCWxZAAAKAACsAAFiAAHUCXAfCW_XCW4ZAAAKCW-jCW7lAAAMCW9TAAICAAAQAAFqAAHQCXKjCXJhCXIXCXFlAAAMCXHZAAAKAAGAAAHQAAAmAAGsCYXhCYWNCXPLAACGCXxVCXeTCXTJAAAWCXVfAAGqCXdjCXYXAAGuCXaZAADmCXclAABqAAEMAACUCXoJCXhfAAAmCXjZAADmCXnjCXmlAABqAABwAABUCXsjCXrXAAGuAABWCXwfCXvZAADmAAC6AACUCYDJCX0fAAAmCX8TCX3ZAABsCX7XCX6jAAECAADkAAAwCYCjCX_ZAAGYCYBlAABqAABwAAEaCYVTCYMfCYHZAAByCYLjCYKbAABQAADiAADkCYUjCYPlAABqCYTXCYSZAAGYAAGAAAAwAACUAAAQAAAICZJJCYwVCYbTAAAWCYpfCYelAABuCYgZAADmCYoNCYnjCYkLAACGCYmXAAH6AAFiAABAAAAICYvXCYsZAADmCYulAAAcAABwAAC-CYyLAACGCZINCY9TCY2ZAABsCY8lCY7jCY6XAAAaAAAwAABAAAHwCZHfCZAlAABuCZGZCZFXCZEjAAAsAABAAAAwAAHwAAGSAAAICZtfCZiVCZZTCZOlAADgCZYjCZRZAABUCZXNCZULAACGCZWXAAICAAFiAAAIAABACZhNCZcZAADmCZglCZfXAAAcAABWAADyAAAICZkLAACGCZsNCZrTCZqjCZpXAAICAAAwAABAAAAQAAAIAAEuChIPCe1NCcehCa7LCaKZCZ1jAACeCZ9TCZ4JAAFaCZ6fAAHECZ8lAAGKAABuCZ_lAAGKCaHJCaCVAADmCaEfAAAmCaGXAACcAAICCaJXAACcAAAaCa0TCaffCaOVAACmCaQJAAAmCaSjAACoCaUXAABKCaWbAAB2CaYdAACkCaalAAGKCacnAABmCaepAAF4AABaCaxJCaiVAAAQCakXAABWCamjAACoCaobAABkCaqdAAF2CaslAAGKCaunAABmCawpAAF4AABaCazlAAGKAABuCa6JCa3fAAAmCa5jAACoAABUAABsCbpJCbYTCa_fAAAmCbRVCbClAAHiCbEjAACoCbGXAABWCbIZAADmCbKbAABkCbMdAACiCbOnAABmCbQpAAF8AABaCbTXAABWCbXZCbWlAACMAAAiAADoCbafAAAmCbgVCbdjAACoCbfZAADmAABUCbolCbjjAACoCbnZCbmXAAH8AAICAABUAADMCcJVCcGTCb9fCbulAADgCbwjAACoCbyXAABKCb0ZAADmCb2bAAB2Cb4dAACiCb6nAABmCb8pAADeAABaCcFlCcAXAAAcCcCZAADmCcEjAACoAAAsAABuCcIZAADmAABsCcdTCcUfCcNXAABKCcTZCcQjAABUCcSlAABwAAAiAADoCccZCcblCcYbAACKCcajAACoAAD0AABuAADoAAAQCdyJCc7LCcwTCcjVAAAQCclZAAFaCctlCcofAAGMCcqXAABWCcsjAACgAABACcvXAABWAAFiCc0fCczjAACUAABACc6jCc3ZAACeCc5lAACgAABwAABACdVVCdITCdHjCdAfAACUCdCZAAC6CdElAAG2CdGXAABWAAFiAABACdMfCdLjAACUAABACdUXCdPZAADmCdTjCdSlAAAcAABwAABAAAC-CddTCdcjCdZfAACUCdbZAAC6AADoAABACdhfCdgjAACUAABACdxlCdwjCdvXCduZCdtbCdsdCdrnCdqpAABaAADGAACuAADEAADAAADoAAC-AABAAADMCeGVCd1ZAADmCeFTCeAfCd_jCd6LAAEaCd8lAADgCd-XAAICAAFiAABACeElCeDXAAAcAAG4AABuAABsCeaLCeLZCeKjAACeAABACeZTCeUfCeTjCeQlAACgCeSXAAICAAFiAABACeYlCeXjAACgAAAsAABuAABsCeifCehTCegjCefZAABUAADoAABAAAAQCe0TCezZCeyXCexbCewdCevjCeulCetnCespAABaAADUAACuAABuAABAAADEAAHUAAHWAADoAAAQCgVZCfYLCfHJCe6TAAFaCe8jAACeCfGhCe_VAADmCfBXAACcCfFfCfElAAGMAAAOAAICAABACfVfCfKjAACeCfMVAADmCfUhCfPXAACcCfTlCfSTAABwAAFoAAAOAABACfXjAACeAAGsCfaVAADmCfsfCfrXCfiTCffjAABUCfhlAABwAAG-CfqJCfljAACUCfphCfolAAEMAAG-AABAAAAQAAHQCgCTCfxJCfwXAABWAAHQCgBhCgAlCf_bCf-XCf9dCf8jCf7nCf6pAABaAADUAAFGAAGsAADEAAHQAAGCAABuAAAmCgUhCgTJCgSXCgRjCgQbCgPdCgOlCgNnCgMpAABaAADGAAHSAADMAADEAAGCAAIAAAHQAAAQAACmCgrJCgqjCgZfAACUCgdTCgcXAABWAAFsCgphCgkVCgjXCgilAAAcAABwAAFsCgoLCgnlAACgAABwAADoAAByAAGUCg5fCg4TCgzVCgyjCgxXAAICAAFsAAGUCg3jCg2XAAICAAFsAAGUAABsChHhChGjChFXChAVCg_lAAAcAABuChELChDlAACgAABuAADoAAFsAAAsAAAmCjkhCjjNCiSJChhLChYTChPVAAAQChRZAAFaChTlAAGKChXXChWjAAECAAAyAAAKChalAAGKCheZChdjAAHgAAAyChgfAAAmAABwCh1VChqlChlTAAHiChnZAADmChpXAAAcAAAKChsZAADmCh0XChxTChwjAAECAAAyChzfAAAmAABwAAAKCiRZCh4fAAAmCiCTCiBXCiAbCh9jAAECCh_lAACMAAAyAADiAAAwCiQXCiPbCiOjCiNdCiMlCiLnCiKpAABaAADGAAEeAADMAADEAAEaAADiAAAwAADoCjSTCi5fCiiLCiXZAAHECiZVAACmCihbCigXCidjAABQCiflAAGKAAAyAAAKAABYCiuVCilZAADmCitXCisbCipjAABQCirlAAAcAAAyAABYAAAKCi4ZCi3XCiyjAABUCi2bCi1lAABwAAAyAADiAAAwAADoCjRlCi8LAAGKCjCVCi_ZAADmCjBXAAAcAAAKCjQZCjPbCjOXCjNdCjMjCjLnCjKpAABaAADUAAEKAACUAADEAAAwAADiAADoAABuCjiZCjVVAADmCjhLCjYlAAGKCjgXCjffCjebCjdjAAHgAAAyAABkAABuAAAMAAAQAABsAAAIClUNClTlCkgfCjzTCjqVAADgCjsZAABwCjyLCjxbCjwjAABQAABAAABYAADoCkNJCj8VCj3ZAADmCj7bCj6XAAAcAAAKAABYCj-LAAGMCkMZCkLbCkKXCkJdCkIjCkHnCkGpAABaAAFUAACuAABAAADEAAAwAADiAADoCkfZCkQVAADmCkebCkdLCkcXCkbdCkajCkZnCkYpAABaAAFUAACuAABAAABgAABWAAAQAABkAABsClSJCk9TCkoLCklZAAFaCknXAAHyAAAKCkuVCkrZAADmCktXAAAcAAAKCk8ZCk7bCk6XCk5dCk4jCk3nCk2pAABaAAFUAACuAABAAADEAAAwAADiAADoClBVClAZAADmAAH0ClRLClQbClPXClOZClNdClMjClLnClKpAABaAAFUAACuAABAAAFMAAH0AAC-AADAAAGSAAEuAAFOAAAICvbVCr4LColRCnUPClbZAADoCmnfCl0TClfJAAAQClxhCliNAACmClkXAAAwClmbAADiClojAAEaClqdAADEClslAADMClunAAEeClwpAADGAABaClzjAAEaAABACmClCl3XAAAMCl5JAABuCmBNCl8hAABqCl-bAADiCmAjAAAyAABAAAFoCmkhCmTNCmGJAAAmCmIbAADiCmKXAAAwCmMdAADECmOjAACoCmQnAABmCmSpAABoAABaCmVbAADiCmhJCmYXAAAwCmadAADECmcjAACUCmenAAEKCmgpAADUAABaCmjXAAAwAAFoCmmbAADiAACsCmpXAAAwCnJhCm6NCmtjAACoCm5TCmwbAADiCmydAADECm0lAABqCm2nAABmCm4pAABoAABaAABUCnETCm9JAAAQCm_bAADiCnDjCnClAAAyAAGwAAGsCnIjCnHlAAAyAABwAABUCnTTCnMJAAAQCnObAADiCnSlCnRjAAAyAABAAACsAAC-Cn6JCnXTAAAQCnjhCniNCnbZAADoCndfAAAmCnhjCnglAABqAABwAABUAAAICnvfCnmlAABuCnujCnpZAAAsCntNCnsbAAD0AACsAAAIAABACn5NCn4XCnzZAADoCn3jCn2lAAAiAABwAABAAAC-AAAICoOhCoNNCn-ZAADoCoITCoBfAACmCoDlAABqCoHjCoGXAAD4AAEMAACUCoMjCoLXAAD4AABWAAC6AAAICokfCobTCoSlAADMCoajCoVZAABUCoZNCoYXAAICAAFiAAAIAABACojNCoeZAADoCoilCohXAAAiAABWAADyAAAIAAEuCqTPCpOJCpFhCoyNCorfAAAmCotjAACoCovTAAAQCoxXAAAwAAICCo6jCo1fAACUCo3ZAADkCo5XAAAwAAFsCo8TAAAQCpEZCo_XAAAwCpDfCpClAAGAAAAOAAICAAGUCpNjCpIfAACUCpKTAAAQCpMXAAAwAAC-AABACp6NCpjhCpaTCpTfAACmCpVjAACoCpZlCpYZAAFcAAAsAABuCpiZCpdjAACoCpflAAFcCphXAAAwAAAaAABsCpvfCpoTCpnjAAEaAABACpqXAAAwCpuZCptjAADkAABAAAAYCpxXAAAwCp5TCp4lCp3ZCp2jAADkAABAAAG4AAAoAAC-CqIfCqFTCp-jAAEaCqEhCqDZCqClAABwAAG-AAGUAABACqHXAAAwAAFoCqShCqLXAAAwCqRZCqQlCqPjAADkAAGsAAAOAAFsAAAmCq9hCqmJCqlNCqcZCqZjAAFYCqblAAFcAAAyCqeTAAAQCqgfAAAmCqkjCqjXAAD4AAAKAABUAAAICq8NCqzTCqqfAACmCqyjCqtXAAD4CqxlCqwZAAFYAAAKAAAMAACUCq7ZCq2lAAFcCq6XCq5jAAD4AAAyAAAMAABsAAAICr3NCraJCrZlCrCTAAAQCrKfCrFZAAGACrJbCrIjAAD0AABAAABYCrYbCrXXCrWZCrVdCrUjCrTnCrSpAABaAAFUAACuAABAAAFMAAH0AAC-AADAAAFOCr2fCrlTCrklCrfZAABwCrjbCrijAABQAABAAABYAAFOCr1ZCr0lCrzbCryXCrxdCrwjCrvnCrupAABaAAFUAACuAABAAABgAABWAABkAAFOAABsAAEuAAAICtihCthNCsyRCsxPCsYJCr_fAAAmCsRTCsCZAABsCsEXAABWCsGbAABkCsIjAACoCsKdAABgCsMlAABqCsOnAABmCsQpAABoAABaCsTjAACoCsXZCsWXAAAKAAICAABUCsajAACoCssTCsrfCseZAAByCsgXAABKCsibAAB2CskdAAB0CsmlAABqCsonAABmCsqpAABoAABaAABGCswXCsvZAAAKAABMAAA6AAAUCtgPCtHJCs2fAAAmCs4jAACoCtATCs_lCs8XAABWCs-ZAACMAAB-AAA2CtGZCtFlCtEXAAH8AAICAAA2AABUCtVTCtSfCtLXAABKCtRZCtOjAABUCtQlAABwAAAgAAB-CtUjAACoAABGCtfZCtalCtZXAAH8AAA6CteXCtdjAACoAAA2AAAaAABsAAAUAAACCueRCudPCuAJCtxTCtoZAABsCtulCtrXAAAMCttjAAAyAABACtwbAABkAACsCt1fCt0jAACUAABACt_bCt-XCt5ZAAAKCt9jCt8lAAAMAABwAABAAAC-AADACucNCubjCuSbCuNXCuGZAAAKCuIlAAAMCuMTCuLfAABQAAA-AAGICuRTCuQfAABQAAA-AAA6CuaTCuVlAAAyCuZXCuYZAAAKAACsAAFiAAA8AABAAAACAAAUCvaNCvZPCu8JCu7jCukfAACUCusTCunXAABWCurlCuqZAAC6AAB-AAAgCu6ZCu5XCu4bCu3dCu2lCu1nCu0pAABaAAE4AACuAAEcAAE2AADAAAC-AAG6AABACvGTCvFfCvEjCvBZAABUCvDXAAICAAB-AABAAAA-CvYfCvXZCvWXCvVjCvUbCvTdCvSlCvRnCvQpAABaAAE4AACuAAEcAABgAAA8AABAAAA6AABsAAA-AAAUAAACCz1hCyENCwdPCv0RCvhjAACoCvrTCvmJCvlXAABWAAAkCvqZCvpbAABYAAA4AABSCvzfCvuJAAAmCvyXCvxZAAAKAABSAAAkAAEWCv-JCv3fAAAmCv7TCv6XAABWAAAkCv9jAACoAAEWCwQTCwDfCwCXAABKAAAkCwNLCwGjAACoCwMZCwLlCwKXAAH8AAAkAABuAAAsCwPjAACoAABGCwcLCwTjAACoCwbfCwaZCwZlCwYXAAH8AAAkAAG8AABSAAEWAAAQCxFRCwyJCwhfAAAmCwpTCwkZAABsCwoXCwnjAAECAABSAAAkCwxjCwwLCwtZAAGYCwvlAABqAABwAAAUAAEWCxETCw7fCw2ZAAByCw6jCw5bAABQAAA4AABSCxDjCxCXCw_ZAAGYCxBlAABqAAEIAAAkAACUAADqCyDLCxmJCxlZCxKfAAAmCxWTCxVXCxUbCxTdCxQjAAECCxSlAACMAAAyAAFQAAA4AAAkCxkbCxjXCxidCxhjCxglCxfnCxepAABaAAFWAADcAAFSAAEWAAFQAAAkAAA4AAHuCyCTCxxfCxwZCxvbCxsjAABQCxulAABwAAAyAAA4AAHuCyBZCyAlCx_bCx-dCx9XCx8jCx7nCx6pAABaAADUAAEKAACUAAAkAAFQAAA4AABuAAHuAADqAAAUCy2RCy1PCyiJCyLTCyKXAABWAAAkCyXfCyWXCyPlAAAMCyVbCySZAAAKCyUjAACUAABSAAA4AAAkCyhjCygbCyfXCycZAAAKCyelAAAMAABwAAAkAAA4AAEWCy0LCyzXCyybCynZAAAKCytfCysjCyrTAABQAAASAABSCyxjCywlAAAMAAGGAABSAAA4AAAkAAACAAAICz0PCzzLCzYJCzXZCy-TCy9XAABWAAAkCzIfCzHXCzGdCzDjAACUCzFlAAEMAAG-AAFCAAAkCzWXCzVjCzUdCzTbCzSlCzRnCzQpAABaAAFEAADcAAFIAAA4AAFCAAEWAAAkAAEwCzyTCzxZCzifCzhXCzejAABUCzglAABwAAG-AAAkCzwXCzvdCzujCztbCzslCzrnCzqpAABaAADUAAFGAABuAAA4AAGsAAFCAAAkAAEwAAASAAACAAAIC2PNC1EPC1DjC0URC0FfCz8JAACUC0EbC0DXC0AZAAAKC0ClAAAMAAD2AAAkAAA4C0TTC0KJC0JXAABWAAAkC0SbC0RXC0OZAAAKC0QlAAAMAAD2AAAkAAA4AAD-C0sfC0XJAACUC0bTC0aXAAICAAAkC0rLC0qlC0pXC0odC0nZC0mbC0lnC0kpAABaAAHOAACuAAA4AABsAABgAAAkAAHeAAAQC1CTC0xJC0wXAABWAAAkC1BLC1AlC0_XC0-dC09ZC08bC07nC06pAABaAADUAACuAAA4AAHYAAE0AAAkAABuAAA-AAD-AABAC2OLC1hRC1YJC1XjC1QTC1LZAABsC1PlC1OXAAAaAAAkAAD2C1WfC1TlAABuC1VZAAAsAAD2AAD-AABAC1gTC1ffC1ejC1dXAAICAAAkAABAAAEuAADqC2FJC2EZC2DjC10TC1zXC1ofAABUC1ybC1xdC1wlC1vnC1upAABaAAFUAACuAAFOAAFQAAA4AAAkC2CfC2BXC2AbC1_dC1-lC19nC18pAABaAAFUAACuAAFOAAFQAAA4AAAkAAD-AABAAAHuC2NTC2MfC2LjC2KZAABUAAHuAABAAAEuAADqAAAUC25LC24PC2lRC2cJC2bjC2WfAACUC2aTC2ZXAABWAAAkAAD-AABAC2kjC2jTC2ifC2hbAABQAAA4AAAmAAASAABAC2vJC2ujC2pfAACUC2tTC2sXAABWAAAkAAD-AABAC23TC22ZC21fC20jAABUAABAAAAmAAEwAAASAAAIAAACDNWRDE7ZC8GPC5LhC3ENC3BlAABqC3DjAACoAAA0C38JC3HTAABsC3ZVC3KLAADoC3QfC3NlAABuC3PjAAAsAAA0C3SbAABYC3YjC3VXAAAKC3XlAAAyAAAuAABQC3jfC3clAABuC3ebAABYC3iBC3hjAAAsAAA0AAA4C35BC3mbAABYC3wDC3vjC3qLAACaC3sXAAAKC3ulAAAyAAAuAABQC34LC3zXAAAKC33jC32lAAAyAAAuAABQAAGCC37bAABYAAA4C4cVC3_LAADoC4BbAABYC4ZlC4OBC4FDAAD2C4HXAAAKC4LfC4KTAABwAAFoC4NjAAAyAAGsC4YTC4RfAABwC4XDC4UXAAAKC4WjAAAyAABGAAACAAA8C4bXAAAKAAAuC5IBC4zDC4kLC4hlAAEcC4jjAACaAAA0C4mbAABYC4wlC4vTC4qXAAAKC4sfAABwC4ujAAAyAAD0AAAQC4yXAAAKAAAuC41bAABYC4_fC44XAAAKC4-LC49lC48TAABwAAFoAAAuAAGCC5HLC5GlC5DXAAAKC5FjAAAyAAGsAACOAAGCC5KXAAAKAAAkC6BJC5OTAABsC5UfC5RlAABuC5TjAAAsAAA0C5uVC5XbAABYC5tDC5aLAADoC5kBC5dXAAAKC5jjC5gNAADSC5ilAAAyAAAuAABQC5sNC5nXAAAKC5rjC5qlAAAyAAAuAABQAAE-AADAC58BC55DC5ybAABYC50XAAAKC54jC53lAAAyAAAuAABQC57bAABYAADAC6ADC5_bAABYAAA4AAD-C7BVC6ELAADoC6qDC6XBC6INAAEwC6KbAABYC6MXAAAKC6QjC6PlAAAyAAAuC6WTC6VlC6UfAABwAAAmAAAuAAECC6ZbAABYC6pTC6klC6dfAABwC6jNC6gXAAAKC6ijAAAyAABGAAAmC6oNC6nXAAAKAAAuAAGKAAA8C7AlC63fC6ubAABYC6wTAABwC62BC6zXAAAKC61jAAAyAABAAAA8C6_NC66bAABYC6-TC69jAAAyAABAAADAAAAmAABcC73BC7cDC7FbAABYC7HXAAAKC7LjC7KlAAAyAAAuC7VTC7UlC7PfAABwC7TLC7SNAAACAAAmAAD0AAAuC7bfC7aLC7ZNAAACAAECAAAQAABQC7mfC7llC7gbAABYC7iXAAAKC7kjAAAyAABAAABcC72NC7pbAABYC7rXAAAKC71TC70lC7zLC7ypC7xjAAAyAABAAABiAAHUAAAuAAC-AAAmC77DC76bAABYAAA4C7_fC7-XAAAKAAAkC8FTC8ELC8DXAAAKAAAkAAA-AAD-DAQhC97JC8iVC8TNC8MTAABsC8OLAADoC8QjAAGYC8SlAABqAAA0C8VLAADoC8hDC8gBC8ZTAABsC8bjAADaC8dfAAHYC8flAAD2AAA0AAAUAAAIC8kTAABsC9AfC8nNAAAmC81BC80DC8rLAAA-C8zbC8ulAABuC8yXC8xjAAAsAAA0AAAuAADiAAAIC8_LC84lAABuC8-XC89bC88jAAAsAAA0AAA4AAAcAAAUC9kBC9PLC9INC9FjAAGYC9HlAABqAAA0C9ODC9LjAAEkC9NlAAEcAAA0AAAIC9TNC9SjAAGYAAEaC9jDC9ibC9hXC9gnC9fjC9edC9dlC9cpAABaAAEmAAEiAAEgAAEaAAEeAAAwAADiAAAIC96LC9pNC9ojAAGYAAEWC95DC94XC93bC92nC91jC90dC9zlC9ypAABaAADeAADgAACiAAEWAADcAAA4AAAkAAAIAAAUC-zVC-UNC9_LAADoC-TBC-QfC-DTAAByC-FDAAEwC-PbC-OXC-NdC-KjAAEGC-MlAABqAAA0AAF6AABWAABkC-SjAAGYAACUAAAUC-qfC-dTC-YLAADoC-ajAABUC-clAABwAAA0C-fLAADoC-pBC-oDC-nbC-kjAADYC-mlAAD2AAA0AABkAAAIAAAUC-yDC-tLAADoC-xBC-wjAADaAACUAAAUAAAIC_3TC_MfC-3NAAByC_DBC_CDC-7LAAG6C_BbC--jAABQC_AlAABwAAA0AADiAAAIC_LXC_KbC_HjAABQC_JlAABwAAA0AAA4AAAkC_QNC_PlAABqAAESC_2DC_lBC_WLC_VlAAEcAAESC_kbC_jlC_inC_hXC_gdC_fjC_epAABaAAEUAACUAAEgAAAwAAEKAAESAADiC_1LC_0lC_zdC_ypC_xXC_wbC_vjC_unAABaAAEKAACUAAA4AAAkAAEUAACiAAESAAAUAAAIDAPBDAOLDABNC_8jAAGYDAAfC__lAABqAAA0AACUDANDDAElAAEcDAMfDALXDAKbDAJjAAEkAAA0AABkAAAuAAESAAAIAAAQAADqDCsJDATTAABsDAxfDAWlAABuDAwNDAvDDAeVDAbLAADoDAdBAAEwAAAUDAoBDAhLAAACDAnXDAmbDAljAAAsAAA0AADiAAAuDAuXDAtdDAsjAAAsAAA0AACiAAAcAABcAAEqDCDNDBMVDA5DDA2BAAEwDA4LAADoAAAUDA7LAADoDBLBDBKXDBJbDBInDBHjDBGdDBFlDBEpAABaAABiAABcAAB4AABAAACuAADAAAC-AAAUDBwBDBfDDBQLAAACDBebDBdXDBcnDBbjDBadDBZlDBYpAABaAAEmAAEiAAEgAAEaAAEeAAAwAADiDBvLDBuXDBtbDBsnDBrjDBqdDBplDBopAABaAABiAABcAAB4AABAAACuAADAAAC-AAGSDCCDDCBLDCAXDB_bDB-nDB9jDB8dDB7lDB6pAABaAADeAADgAACiAAEWAADcAAA4AAAkAAAUAAD-DCrDDCYVDCHLAADoDCXBDCWXDCVbDCUnDCTjDCSdDCRlDCQpAABaAAEsAAEqAAEoAACoAABmAAB2AABKAAAUDCqBDCpLDCoXDCnbDCmnDCljDCkdDCjlDCipAABaAAEsAAEqAAEoAACoAABmAAB2AABKAACmAAEAAAAIDEKfDDDTDCwlAABwDDCNDDBDDC4VDC1BAAEwDC3LAADoAAAUDC8BDC7jAABUAAA0DDAXDC_jAABUAAA0AAAcAABcAAEqDEFBDDoNDDLDDDIVAAEwDDKLAAACAAAQDDnlDDmdDDbLDDQVAADEDDapDDZXDDYbDDXjDDWnAABaAACuAABAAABkAABWAABiDDlbDDkXDDjnDDijDDhpAABaAABiAABAAACuAABWAABkAAF6AABcDEEDDEDXDECdDEBpDD4LDDvVAADEDD3jDD2bDD1lDD0nAABaAABmAAEqAABkAACoDEAbDD_jDD-lDD9nAABaAABmAAEqAACoAABkAAEsAAF6AABWAAAIDEJVDEILAADoAAAUAADqDE6DDE5NDESVDEPBAAEwDERLAADoAAAUDEmBDEVLAAACDElTDEkbDEjlDEinDEhXDEgdDEfjDEepAABaAAEUAACUAAEgAAAwAAEKAAESAADiAAAQDE4TDE3LDE2lDE1dDE0pDEzXDEybDExjDEwnAABaAAEKAACUAAA4AAAkAAEUAACiAAESAAAUAADqAAAmAAEuDITPDG6hDFvVDFuXDFFNDFClAAAMDFEjAACoAAA0DFHLAAAwDFZJDFKTAABWDFSfDFNlAAAMDFRbDFQjAACUAAA0AACYDFYjDFXbDFWlAAAMAABwAACYAABUDFtjDFsbDFlDDFeBAAC2DFkTDFhfAABQDFjlAAAMAAGMAAFaDFrTDFofAABQDFqlAAAMAACOAACCAACYAAGQAAAADG5BDF2NDFzlAABqDF1jAACoAAA0DGWDDGDlDF6LAAEcDGCbDF_JDF-XAAAMAAAADGBjAAAyAAGQAACYDGVbDGUjDGHLAACaDGNJDGKTAABkDGMfAACUAABwDGTTDGSXDGRfAABQAAGAAAAAAAAQAAA0AACYDGqJDGpbDGoXDGbTAABWDGhfDGelAAAMDGgjAACUAAA0DGnLDGmjDGllAAAMAABwAABUAAAqAAAAAACYDG4LDG3jDG2bDG1XDGyfDGxTAABQAACCDG0lAAAMAACOAAAAAACYAAGQAAAqAADmDIODDHvVDHubDG_LAADiDHZBDHCNAADODHOJDHHlDHGXAAAMAAAADHJTAABkDHNfDHMjAACUAAA0AABwDHYjDHRlAAAyDHXTDHWXDHVfAABQAAAmAAAAAACMAAGQDHlJDHkjDHdfAACUDHfTAABkDHjNDHilAAAyAABwAAHEAAGQDHtjDHsTDHplAAAyDHrfAABQAAGMAAFaAAGQAACYDINBDIMbDILjDH6JDH1fAACUDH3TAABkDH5lAAAyAABwDH8lAAAyDIGTDIFXDIAfAABQDIELDIDNAAACAAAmAAGAAAAADIKLDIJNAAACAACMAAAQAAGQAACYAADmDISjDIRlAAAyAABcAABADLtVDJ2hDJJJDIqNDIZfAAAmDIpjDIoXDIdLAAD4DInBDIgDAAC2DIiTAAECDImbDIllAABqAABwAACYAAAUAAAAAAGQDJIDDJBLDIuTAAAQDI2fDIxlAABuDI1jDI0bAAD0AACYAAA0DJAjDI_XDI6BAAC2DI-bDI9lAAAiAABwAACYAAAAAABUDJHBDJGjDJFbAADYAACYAAGQAAAUAAAIDJ1TDJifDJVNDJOLAACmDJUBDJTjDJSbAABQAACYAAGQAAAUDJhDDJeLDJdjDJaBAAD-DJcXAAICAAAAAAGQDJgBAAD-AAAUAAAIDJ0jDJnNDJmlAABqAAESDJzDDJyXDJrBAAC2DJxLDJwbDJvlAAAiAAESAACYAAAUAAAAAAAIAACUAAD6DLUDDK1NDKYJDKJBDJ8TAAASDKIjDKHXDKAfAAH4DKCdAAFCDKGbDKFlAAHGAABwAACAAAAAAAGQDKXLDKMTAAAQDKWjDKVbDKQfAAD0DKUXDKTlAAAiAABwAAAAAACYAAGQAAAUDK0TDKpfDKiBDKdlAAFIDKhjDKgXAAICAAAAAAA0DKoLDKnXDKmjAAICAAGQAAAAAAAUDKzlDKuBDKtXAAHGAAAADKyLDKxXAAAiAAAAAAAUAAESAAD6DLNTDLMlDK9LDK6JAAAQDK8fAADMAAAmDLLBDLEJDLDjDLCXAAAaAAAAAACoDLKfDLJjDLIbAABQAACYAACoAAAmAAAUAAEqDLTfDLSJDLRlAABuAAEqAAD6AAHKDLsNDLjJDLijDLhlDLafAABuDLgTDLdLAAAQDLfXAAAaAAAAAAB8AABcAABADLrTDLqjDLpfDLoXAAICAAAAAAEuAABAAAD6AAAIDNVBDNULDMfDDMIJDL9hDL0fAAA-DL2lAAEcDL8jDL7XDL6TAAHsAABwAAAAAAA0DL_NAAACDMHlDMCfAABuDMGTDMFXAAAaAAAAAAHKAAEqDMeTDMThDMQfDMPbDMOjAABQAAGQAACYDMSlAAEcAAESDMVNAAACDMdlDMcfDMbjDMabAABQAACYAACoAAAmAAEqAAD6DM7hDM6NDMvJDMklAABqDMujDMtXDMoTAAECDMsbDMrfAAAmAABwAACYAAAAAAA0DM5TDM2fDM1bDM0jAABQAAGQAACYDM4lAABqAAESAAD6AAAIDNTNDNSjDNHfDNGXDNBTAAICDNFJDNEpAADUAABiAAD6AAAADNRJDNQTDNPXDNObDNNlAAAaAABcAACYAAAAAAB8AAEuAABAAAAIAAHIAADmDbWPDUBhDQEVDOnJDN2jDNpLDNefAACUDNgNAACoDNoDDNjBAACaDNlbAADiDNnZAADkAACYAABCDNrNAACoDN1BDN0DDNvTAAHaDNxbAADYDNzZAADaAACYAABCAACGDOCNDN5fAAAmDOBZDOAlDN9TAACMDN_bAACKAABQAAA0AAGQDOmDDOTLDOGTAAAQDOOfDOJXAAAwDONZDOMlAAGAAAAuAAAADOSZDORbAADiAABQAABUDOlBDOcfDOXXAAGaDObZDOalAAD2AAAuAAAADOkZDOhTDOglAAD2AAA0DOjlAAD2AAA0AAGQAACGAABCDPdTDPIfDOzjDOsLAAEaDOuNAACoDOwZAABUDOyXAAICAAAADO7NDO2LAACmDO6lDO5ZAABwAAGQAAA0DPHDDPELDO_bAADiDPDZDPClAABwAAA0AACYDPGBAAD-AACGAABCDPcjDPLNAACoDPbDDPUBDPPLAACaDPRZAADaDPTbAADYAACYDPaLDPXbAADiDPZZAADkAACYAACGAABCAAEyDQDZDPsLDPlNDPijAACoDPklAAFcAAA0DPrDDPojAADkDPqXAAAwAACwAABCDQCBDPzDDPwjAADaDPylAAD2AAA0DQBNDP4lDP3bAACKAACyDQAXDP_fDP-bDP9jAACoAAA0AACyAABuAAAaAABCAACGAABsDS2BDRfLDQoJDQVNDQKjAACoDQMfAAAmDQUZDQTlDQQTAACMDQSbAACKAABQAAA0AAGQDQnDDQYjAACaDQafAAA-DQmZDQfTDQelAAGIAAA0DQlXDQkbDQjlAAH-AAA0AABQAAICAAGQAABCDRCNDQ3TDQ0fDQtjAACoDQvXAABKDQzZDQylAABwAAAuAAAADQ2jAACoAAEyDRBXDQ6jAACoDRAfDQ_ZDQ-lAAH8AAA0AABsAAEyAACwDReDDRRTDROfDRHjAACaDRJXAAGeDRNZDRMlAABwAAAuAAAADRQjAACaAAEyDRdXDRUjAACaDRcfDRbZDRabDRZlAAH-AAA0AACyAABsAAEyAACwAABCDSJJDRqNDRpXDRkTAABWDRmfAAAmDRojAACoAAHqAADQDSIDDSHXDRuTAABWDR4fDR3bDRyjAACUDR2ZDR1lAAEMAAA0AADoAADKDSGZDSFbDSEnDSDjDSCdDSBlDSApAABaAADGAADMAADEAAHqAADIAADKAADoAADQAABCDS1TDScfDSPNDSOXAABKAADQDSbZDSaXDSTjAABUDSZDDSYbDSXlAABwAAA0AADKAABCAADQAADoDS0ZDSjNDSilDShbAACKAADKAABuDSzDDSybDSxlDSwnDSvXDSudDStjDSspAABaAADUAAEyAADEAADQAADWAABuAADKAABCAADoAAAQDUALDTbJDTaZDS9TDS8XAABWAAAkDTJfDTANAAAmDTIXDTHdDTEjAACUDTGlAAEMAAA0AACiAAAkDTZlDTYbDTNNAACKDTXdDTWpDTVXDTUjDTTnAABaAADcAAEWAAAkAADeAACiAAA4AADgAADmDT_TDTqfDTpZDTiNDThXAABKAAAkDTklAABwDToXDTnjAABUAAA0AAAcAADmDT-jDTtNAACoDT9DDT8XDT7bDT6nDT5ZDT4dDT3lDT2pAABaAADUAABuAACiAADmAADWAAA4AAAkAABCAAEyAAAWAACGDZdDDXaNDVZVDUqJDUXLDUITAAAQDUOjDULZAADkDUNbAADiAACYDUQbAADiDUWZDUVfDUUlAAGAAAA0AABQAACYDUpBDUaTAAASDUgjDUdXAAC4DUfZAADSAAAADUoZDUjbAADODUnfDUmlAAGGAAA0AABQAAGQAACGDVQTDVBfDUyjDUvBAAHcDUxLAAEaAACGDU6BDU1bAADODU5ZDU4lAABwAAA0AACYDVALDU_ZDU-lAABwAAA0AAGQAACGDVPjDVIBDVFbAADODVHZAADSAACYDVOLDVLbAADiDVNZAADkAACYAACGAAEyDVYXDVXbDVUBAAC4DVWLAAAwAACGAACyAACwDWZBDVcLAAACDV6JDV5XDVgTAABWDVqfDVpbDVkjAACUDVoZDVnlAAEMAAA0AADoAADKDV4ZDV3bDV2nDV1jDV0dDVzlDVypAABaAADGAADMAADEAAHqAADIAADKAADoAADQDWYTDWHfDWGZDWFXDWAjAABUDWEbDWDlAABwAAA0AADKAADQAADoDWXZDWWbDWVlDWUnDWTXDWSdDWRjDWQpAABaAADUAAEyAADEAADQAADWAABuAADKAADoAAAQDXZLDW8JDW7ZDWgTDWfXAABWAAAkDWsfDWrXDWqdDWpbDWmjAACUDWolAAEMAAA0AAA4AACiAAAkDW6XDW5bDW4nDW3jDW2dDW1lDW0pAABaAADeAADgAACiAAEWAADcAAA4AAAkAADmDXYTDXXZDXIfDXHXDXCjAABUDXGdDXFlAABwAAA0AACiAAAkDXWXDXVdDXUpDXTjDXSbDXRlDXQnAABaAADWAABuAAA4AAEyAADUAACiAAAkAADmAAAWAACGDYiLDX9JDX8jDXffAACUDXnTDXiVAAAQDXkXAABWDXmZAAC6AAAADXrVDXqZAADkAAByDX7BDX6ZDX5bDX4nDX3XDX2dDX1lDX0pAABaAABoAABqAAB0AAC8AAC0AADCAAByAAGqAAGyDYJTDYIjDYHfDYCVAAEaDYEZAABUDYGXAAICAAAAAAAmAAGyDYhfDYgZDYPVDYOXAAAwAACwDYfBDYeXDYdbDYcnDYbjDYadDYZlDYYpAABaAABoAABqAABgAAGyAAC0AACyAACwAAAWAABsAAAmDZcBDY_JDY-jDYnfAACUDYtTDYqXAABWDYsZAAC6AAAADY9VDY8ZDY7bDY6nDY5XDY4dDY3lDY2pAABaAABoAABqAAB0AAC8AAC0AADCAAByAACmAAGyDZbfDZUZDZFTDZEjAABUAAGyDZTXDZSbDZRdDZQjDZPnDZOlDZNpAABaAABoAABqAAC0AAGyAABgAACyAACwDZajDZZTDZYXAAICAAAAAABsAAGQAAAmAACGDbVNDamJDZ_VDZ-jDZjfAACUDZtTDZmLAAAQDZoXAABWDZslDZrZAAC6AAAAAAAuDZ9ZDZwLAADkDZ8lDZ7dDZ6pDZ5XDZ4bDZ3nAABaAACuAADAAAC-AABiAAB4AABcAAB8AABADabBDaajDaDfAACUDaJTDaGXAABWDaIZAAC6AAAADaZLDaYZDaXXDaWbDaVnDaUdDaTlDaSpAABaAABiAABcAAB4AACuAADAAAC-AAB8AADwAABADalZDakXDafTAABWDajfDainAAEKAACuAAD-AAAkAADmDbUfDavTDaujDarZAABUDatXAAICAAAAAABADbTXDbOBDbNbDbMjDbBLDa2VAAAwDbAnDa_ZDa-dDa9lDa8pAABaAABiAABcAABgAABsAACuDbLdDbKZDbJnDbIlDbHpAABaAABiAABcAACuAABsAABgAABAAACyDbSVDbRLAAAwAACGAAAWAACwAABOAABCAAAe"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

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

#print axioms checked_033

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03217
