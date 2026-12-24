module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel03087MaskWindow013

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1408, 1920, 2016, 2016, 1536, 1792, 0, 0, 0, 0]

def facets : List Nat := [130, 132, 136, 144, 257, 258, 260, 328, 336, 513, 516, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 80, 272, 528, 544, 1040, 1056], [130], [257], [132], [260], [258], [516], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6156, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨266252, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨6346, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨266442, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨458, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨266409, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1616, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1946, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8848, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨198, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨3264, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨425, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9408, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨7178, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98352, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨327685, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨167056, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨173200, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨100869, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨196611, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨205984, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨327840, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393222, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨396288, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨2646, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨165376, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨98387, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨163920, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨99843, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨295056, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9222, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨166592, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨297472, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨393408, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨3078, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨266896, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨803472, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨394896, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨336195, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨2704, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨17040, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨352265, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592067, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨275216, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨327875, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4880, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨303376, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨17600, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨559248, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨275776, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨104601, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98713, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5440, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328073, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1048844, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨331785, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1064972, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5130, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17418, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145740, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨558602, ⟨[(2,7), (4,7), (0,9), (2,9), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2131466, ⟨[(2,7), (4,7), (0,9), (2,9), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082886, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3962880, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296454, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨294998, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨1083904, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨559616, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨107273, ⟨[(3,6), (4,6), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104969, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101257, ⟨[(3,6), (4,6), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655680, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1686, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨267270, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨402432, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨398336, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨203353, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6746, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179840, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨202953, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨303616, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨299520, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨203785, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917514, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591877, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨199685, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨101461, ⟨[(1,7), (3,7), (0,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨165, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196704, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨99936, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨592992, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (3,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨393379, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨7273, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3173, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨397322, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558697, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2131561, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082981, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (2,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨9317, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨17513, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨561664, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨5225, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2129977, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081397, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557113, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162697, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114117, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨107605, ⟨[(1,7), (3,7), (0,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨115801, ⟨[(1,7), (4,7), (0,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589833, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨562256, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨103513, ⟨[(1,7), (4,7), (0,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107013, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨115209, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102921, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130010, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081430, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨557146, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198192, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨2228234, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1179654, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨655370, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨204064, ⟨[(3,5), (4,5), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨169232, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨16953, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2229817, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (2,9), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1181237, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨8757, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656953, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (2,9), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1587, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨163891, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨173109, ⟨[(1,7), (3,7), (0,8), (1,8), (2,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨181305, ⟨[(1,7), (4,7), (0,8), (1,8), (2,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨205829, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨214025, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201737, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨169017, ⟨[(1,7), (4,7), (0,8), (1,8), (2,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4665, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6437, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨7459, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨166965, ⟨[(1,7), (3,7), (0,8), (1,8), (2,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨2613, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨2097292, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081488, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557212, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1083072, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨558796, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1083146, ⟨[(3,6), (4,6), (2,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9482, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589996, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591418, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (2,9), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2162848, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨1114272, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨590240, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨3466, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17542, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨100006, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨105747, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (4,8), (2,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨103699, ⟨[(1,7), (2,7), (0,8), (4,8), (2,9), (4,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655564, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16524, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨172736, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨115360, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨107168, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨101024, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨199840, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1182720, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9379, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨1181328, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨98453, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨163990, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨181392, ⟨[(3,6), (4,6), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2130064, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨6470, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨786758, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12300, ⟨[(3,7), (4,7), (3,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5324, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨660480, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨169116, ⟨[(3,7), (4,7), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨559157, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨170138, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917609, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557456, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨803941, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨393317, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨164250, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨795658, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨852074, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨803846, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨327782, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨104725, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8460, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170262, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨5510, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨196774, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨657414, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨298064, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨299065, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294965, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨202922, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819472, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1179811, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨657571, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨98585, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196805, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨299098, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081616, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨526629, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨394805, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨852256, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨105248, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1120544, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1186083, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1185802, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨203322, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8976, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨199222, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨330288, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨527651, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨330755, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1050390, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨329270, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨8485, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107296, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨166406, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨296549, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (2,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨6313, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201274, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨168458, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166794, ⟨[(3,6), (4,6), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114377, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592899, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨170601, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨105066, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179749, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨203077, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨17571, ⟨[(3,6), (4,6), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨5539, ⟨[(3,6), (4,6), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨1123331, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨594947, ⟨[(1,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨200073, ⟨[(3,6), (4,6), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657600, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨172864, ⟨[(3,6), (4,6), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨655750, ⟨[(3,6), (4,6), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨660118, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨658432, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨657296, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (2,9), (2,10), (4,10)], [257]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4764, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166501, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨2228329, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨180841, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨172645, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨168553, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655465, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨180746, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨172550, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨16986, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8790, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨4698, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526348, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨213593, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199253, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨205397, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [130]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201305, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103084, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397417, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395856, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨198293, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨526938, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨527465, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592432, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100966, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨168768, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Bg8HAn5FAMMPACDDABEVAAjjAAINAAAWAAKZAAB6AASfAANJAAFeAAPTAAA2AARRAAAOAABgAAUnAAD6AAiTAAXJAACYAAZRAAAOAAfhAAcBAAAqAAelAAAwAAGaAAhlAAAwAAGaAADQAAlNAAAWAAnRAAAOAA7TAA4fAArJAACYAAzhAAuBAAA8AAwZAAB6AAynAACAAACWAA1ZAAB6AA3nAACAAACWAA6JAACYAAA6AA9ZAAB6ABDfABCJABBnAAEoAACWAABgAAIqABwjABHNAAAWABffABKJAAFeABeTABVhABOBAAAqABQLAAGOABSZAAHSABURAAAOAABuABXXAAHKABZlAAAwABbRAAAOABdZAAHSAABuAAAQABhlAAAwABjRAAAOABrTABoJABnZAAH4AABuABqnAAD6AAGaABvZABuXAAAAAABEAABuAByNAAAWAB0RAAAOACCZAB9JAB4TAAH4AB8fAB7nAAEoAACWAAA2AB_lAAACACBXAAAAAAAyAABuAGZBACGLAAC2AD4hAC7fACKJAAFcACoTACNXAAAoACPlAAAiACZjACSNAAGiACURAAAOACWZAADsACYVAAA2AABuACnVACcpAADcACebAADoACgdAADqACiZAADsACkrAADaACmnAADiAACGAAAyACqRAAAOAC6ZACtlAAACACzjACwVAAEWACyNAAGiAAAQAC1XAAAAAC5VAC4NAAFqAAIeAAAyAABgAC9lAAAiADdjADIXADBVAACyADDNAAGiADFRAAAOADHZAAAAAABuADcTADTJADMNAAGiADORAAAOADQVAAIgADSZAAH4AABuADVRAAAOADXNAAGiADbVADapAADcAAGmAAGSAABEADzTADqJADhRAAAOADnVADkNAAAQADmnAADiAACWADpXAABSAAAyADsRAAAOADwVADvnAADiAAGaADynAADiAAGaAD3XAD2ZAAAAAACqAABEAFSJAEhfAEKTAD9lAAA-AEFjAEAVAAA2AECRAAAOAEEnAAEoAAGsAEHnAAEoAEJRAAAOAAGsAEMnAAEoAEORAAAOAEWjAETVAESlAAA-AAGsAEVlAAA-AAGsAEcVAEbNAEalAAA-AAGsAACWAEgZAEflAAACAAGsAAFsAE9TAEkZAAH4AEmRAAAOAE0NAEpVAAAQAExjAEsnAAFIAEudAABUAEwlAABGAAGsAEzXAABSAAD8AE8VAE7jAE4XAABSAE6pAAFaAAGwAAC4AABuAFLXAFAZAAAAAFEjAFDnAAIQAADQAFGRAAAOAFKNAFJVAAAYAAA2AAC4AFNRAAAOAFRZAFQlAAACAABEAAGuAFURAAAOAF8NAF7fAFwTAFfXAFanAACOAFcVAAAYAFelAABEAAGsAFlVAFiZAAFqAFkpAAEqAAGwAFrjAFolAABGAFqnAAFIAAGsAFvZAFulAAACAAAyAAD8AF6ZAFzVAAFqAF5jAF2lAAACAF4XAAAAAAG8AAD0AABgAAAgAGYfAGRTAGEZAGBlAAACAGDnAADQAAGsAGMXAGHnAACOAGLjAGKVAAA2AABuAACWAGQVAGPjAAA2AAC4AABuAGXZAGUXAAAAAGWlAAACAAG8AABgAAAgAJJJAH6fAG3TAGelAAA-AGqVAGhjAAA2AGjNAAAQAGlRAAAOAGphAGoLAAAgAAAEAAAqAGsXAABSAGuRAAAOAG2jAG1hAGyLAAAgAG0NAAA6AAAEAAHAAAAyAG5nAAEoAHlVAHQjAG9NAAA6AG_pAAEmAHBlAAA-AHDZAAFuAHPLAHGhAAAgAHIbAAAmAHKdAAFKAHMrAAEkAHORAAAOAABQAAAEAHiNAHTRAAAOAHVrAAEkAHXZAAFqAHZdAABkAHhhAHcLAAAgAHeXAAAYAHgpAAEmAAGyAAAqAHkRAAAOAACWAHnpAAEmAH1jAHuhAHrLAAAgAHtNAAA6AAAEAHwlAAA-AH0XAHzZAAAAAAHoAAHAAH5XAH4ZAAAAAAFsAAFWAIwTAH9ZAAH4AIbVAIQjAIBNAAAQAIDXAABSAIFRAAAOAIPLAIIhAAD0AIKdAABUAIMlAABOAIObAAAUAABQAAAEAISNAAAQAIURAAAOAIaLAIZhAIYnAAE0AACWAAAqAAAEAIdRAAAOAIfXAABSAIrjAIqLAIlhAIkNAAC4AABuAIpnAIoNAAFIAABuAAHYAAEeAIvnAIulAABYAAAyAAFsAJEXAI_VAI0NAAAYAI6jAI3lAAAyAI5ZAAAAAACqAI8RAAAOAI-ZAAAAAAIqAJBZAAAAAJDnAAIQAADQAJIlAJHnAABYAACOAABEAKzNAJ2VAJdjAJOXAAAYAJQRAAAOAJSlAABGAJYfAJVTAAA2AJXZAAFqAABgAJcTAJbpAACkAAGmAABEAJfRAAAOAJhZAAFqAJ1TAJsfAJlXAAAYAJrhAJoLAAC6AJqpAAEqAAGyAAAqAJ0LAJzhAJwnAAE0AJypAAE6AAGmAAAqAAEMAABgAKOjAJ5RAAAOAJ7nAAFIAKHhAJ-LAAC4AKGTAKDfAKCXAABCAAG-AKFlAABGAAGaAAEKAKNZAKKlAAACAKMXAAAAAAHAAAHoAKyhAKhLAKSlAAAuAKURAAAOAKcfAKbXAKYTAAFSAKaZAAAAAABgAAAyAKgZAKfXAAAAAAAyAACeAKjRAAAOAKpZAKmXAAAAAKolAAACAAAyAKxfAKwXAKvTAKulAABEAACeAABgAAEeAAD-AAAqAK1RAAAOALvfALcTALFZAK6lAAACAK-hAK9LAAIaAAAEALAXAAAAALEVALDjAAA2AAAqAAHAALbLALWhALJXAAFSALVVALMdAAFKALOrAAEkALQbAAFQALSnAAE0ALUjAAA2AACWAABuALaVALZjAAA2AAAqAABuAAAEALuZALtLALohALhlAAACALjXAAAAALnjALmbAAFoAAG4AAIeALqlAAACALsbAAFoAABQAAAEAABgAMLhAL-ZALzlAAACAL1XAAAAAL9TAL8jAL7LAL6pAAE6AAGmAAAEAAA6AABEAMKTAMJLAMIVAMHjAMElAAAuAMGpAAE6AAGmAAA6AABuAAAEAABgAAA4AaMVAQJDAN8jAMRlAAAwANVTAMUfAAA2ANUJAMbBAMYLAAEKAMahAAAqAAAuAMdXAABIAM3RAMgbAABAAMipAAByAMkNAAAQAMmZAABgAMuLAMpnAAD6AMrdAAB8AMtrAAD2AACGAM2hAMxdAAB8AMznAAD6AM1rAAD2AACGAAAuAM5ZAAB6ANHLAM8NAAAQAM-pAAD4ANAnAAD6ANCbAABAANEdAAB8ANGrAAD2AACGANThANKdAAB8ANMbAABAANOpAAD4ANQnAAD6ANSrAAD2AACGAAAuAAA-ANXXAABIAN7fAN6JANfBANcLAAEMANehAAAqAAAuANhNAAA6ANjpAAD4ANlZAAB6ANvLANobAABAANqdAAB8ANsnAAD6ANurAAD2AACGAN5hANybAABAAN0dAAB8AN2nAAD6AN4rAAD2AACGAAAuAABSAABEAPmNAOxJAOATAAAQAOqfAOJBAOEhAAA4AOGLAAAEAOIlAACKAAAuAOLlAACKAONRAAB0AOPZAAB6AORpAADwAOdLAOUXAABIAOWbAABAAOYdAAB8AOanAADyAOcrAADuAACGAOphAOgXAABIAOibAABAAOkdAAB8AOmnAADyAOorAADuAACGAAAuAOsZAAB6AOwlAOvnAABYAADQAACqAOzRAAB0APffAPcTAO9BAO4hAAA8AO6LAAAEAO8lAACIAAAuAO_lAACIAPBXAABIAPDpAACEAPPLAPGZAAB6APIbAABAAPKdAAB8APMnAACAAPOrAACCAACGAPbhAPSZAAB6APUbAABAAPWdAAB8APYnAACAAParAACCAACGAAAuAPeZAAB6AABgAPllAPiZAAACAPknAABYAAF2AAA-AP4fAPrTAPqlAACIAABGAP3lAPuZAAACAPwnAABYAP2RAPzbAABAAP1pAAByAACkAACWAABGAP6XAABIAQITAQHJAQCRAP_bAABAAQBpAAByAACkAQGlAQFnAABYAACWAABGAAA6AABCAWpBASyhARPjAQiLAQPNAAC4AQZJAQSfAAAgAQUTAAD0AQWXAACyAQYlAAAiAABEAQbXAACyAQdlAAAiAQhfAQgTAAA2AABSAAA-AQkZAAEWAQmXAACyAQ6TAQpfAAA2AQ3JAQsbAAESAQupAADcAQwnAADiAQydAAEUAQ0lAAAiAQ2rAADaAACGAQ5pAADcAAEmAROJARLfAQ-RAAGgARAbAAESARCdAAEUARElAAAiARGpAADcARInAADiARKrAADaAACGARNlAAAiAABEAABSASbfARwTARbLARUJAAAgARWNAAC6ARYXAAAoARalAAAiAABGARdZAADsARfpAADcARhXAAAoARjbAADoARvNARmJAAAQARolAAAiARqdAADqARsnAADiARurAADaAACGAACkASIJARzLAAAgASFNAR2ZAADmAR4pAADcAR6lAAAiAR8XAAC0AR-bAADeASAdAADgASCnAADiASErAADaAACGASHpAADcAACkASKlAAAiASURASNpAAByASTNASQLAAEyASSZAABuAABKAABGASaNASZZASYXAAAAAABSAABKAABGASdlAAAiASxJASoTASjLASiNAAAQAABGASlpAADcASnNAAAQAABGASwXASvNASsLAADCASuZAAAAAACqAABGAABEAAA-AVsLAUDNATeJAS_jAS4fAAA6AS6TAAAQAS8XAADCAS-lAAF6AABEATBZAADSATVfATETAAAQATGnAADYATIRAAEyATKpAADWATMXAADCATObAADMATQdAADOATSlAAGWATUrAADUAACGATXTAAAQATZXAADCATdlATcnAABYAACOAABEATgZAADSAUATATzfATkjAAA2ATmXAADCATobAADMATqpAADKATslAAHMATudAADOATwnAADGATyrAADIAACGAT9nAT2jAAIEAT4RAAEyAT6XAADCAT8lAABYAAA-AT_RAAEyAAF2AUCRAAEyAABgAVNJAU6jAUbfAUITAAA2AUKZAAEYAUMXAAEgAUORAAEyAUQlAAGWAUSpAADWAUUbAAEOAUWdAAEQAUYnAADYAUarAADUAACGAUtTAUeZAAEaAUgXAAEiAUibAAEGAUkpAAEEAUmlAAGqAUodAAEAAUqnAAEIAUsrAAECAACGAUzXAUwZAAAAAUynAAH0AADQAU5lAU2ZAAACAU4nAABYAACOAABEAU8RAAEyAVAfAU_nAADYAACWAVITAVDXAAEiAVHnAVGlAABYAABGAACWAVMXAVLZAAAAAAIqAABCAVPRAAEyAVhfAVYTAVTjAAA2AVXlAVWnAABYAACWAABGAVgZAVdjAVcXAAAAAABSAVfXAAAAAABSAABgAVrlAVqjAVlXAAAyAVpTAVonAABYAABmAABSAAA6AAA-AWolAWLfAVwZAAACAWKpAV7TAV0XAABEAV2RAAByAV4jAAA2AV6nAABYAAE8AWHJAV-RAAByAWEjAWBXAAAyAWDnAABYAAE8AWGnAABYAAE8AWJRAAByAABgAAE6AWnJAWeTAWPZAAACAWdpAWYjAWTXAAAyAWVRAAByAWXnAABYAAE8AWaRAAByAWcnAABYAAE8AAE6AWmXAWhjAAAyAWjZAAAAAWlnAABYAADQAAFSAAAgAAAuAYVjAXilAWtZAAACAWvXAAAyAXDTAWyfAAA2AW-JAW1NAAAQAW9LAW4bAACcAW6hAAD0AW8nAABYAABaAAAEAXCpAXBnAABYAABmAAEmAXhJAXefAXTRAXIpAAByAXKbAABiAXMnAABYAXONAAA6AXSLAXRhAAAgAABaAAAEAXbLAXWNAAA6AXYhAAAgAXanAABYAABaAXdNAAA6AAAEAXgnAABYAACOAABSAX-fAXlTAAA2AX5JAXoNAAA6AX4hAXxpAXsRAAByAXuXAAFWAXwLAAAgAAAEAX1ZAX0LAAAgAAAEAX3LAAAgAAAEAABeAX9XAX8ZAAAAAABKAABSAYUJAYPTAYCNAAAQAYOhAYLXAYGnAAH0AYIpAAFWAYKLAAD0AAAEAYNLAAD0AAAEAABeAYTXAYSZAAAAAACqAABEAAA-AZzNAZEJAYxLAYmZAYbRAABuAYdXAAAAAYfTAAAQAYjfAYihAAAgAAAqAYllAAACAABEAYoTAAAQAYsfAYrhAAAgAAAqAYwnAYvlAABYAACqAADQAZDlAY0ZAAACAZCpAY3RAAByAY5nAABYAY7TAAAQAZBhAZAXAY_fAAGSAADQAAGeAAAqAAGcAAC-AZqfAZZTAZUlAZJZAAACAZLXAABEAZPLAZOhAAC6AAAqAZTpAZSnAABYAAGeAAGcAZYLAZXhAAC6AAAqAAC-AZdZAZcbAAFoAAAUAZpRAZolAZhpAAByAZnLAZknAABYAZmbAAGIAAAUAAGcAABKAABgAZylAZxpAZunAABYAZwRAAByAAF2AAEmAAA-AaLlAZ8fAZ3nAABYAZ7pAZ6RAAByAACWAACkAaKJAZ_nAABYAaJXAaCZAAAAAaILAaHRAaGpAAByAACkAACWAAAEAAHsAAA6AABGAkkjAdBDAb2NAbFJAaSfAAA6Aa8TAabBAaWLAAAEAaYhAAAqAaalAAAwAAAuAadXAAA0AafRAAB0AahlAAAwAajpAAD4AavLAamZAAIOAaobAAIMAaqdAAIKAasnAAD6AaurAAD2AACGAa7hAayZAAIOAa0bAAIMAa2dAAIKAa4nAAD6Aa6rAAD2AACGAAAuAa-lAAAwAbEXAbBnAAD6AbDZAAAAAACqAABEAbHlAAAwAb1fAbuTAbPBAbMLAAAEAbOhAAAqAAAuAbRXAAHKAbTRAAB0AbVpAAD4AbhLAbYZAAHSAbabAAIIAbcdAAIGAbenAAD6AbgrAAD2AACGAbthAbkZAAHSAbmbAAIIAbodAAIGAbqnAAD6AbsrAAD2AACGAAAuAbwRAAB0Ab0ZAbzXAAAAAABSAABKAAA-Ab4lAAAwAcefAb9TAb8XAAHKAAAYAcdJAcApAAD4AcOLAcDBAAEMAcNXAcGnAAD6AcIZAAAAAcMRAcLbAAGIAAAcAABuAAAYAcchAcbXAcSnAAD6AcUZAAAAAcaRAcXBAAAqAcZbAAGIAAAcAABuAAAYAAAuAAAQAdAJAc7TAc6XActLAckBAAEiAcmZAAAAAconAAD6AcsRAcrbAAGIAAAcAABuAc5hAcwnAAD6AcypAAD4Ac0ZAAAAAc4RAc3bAAGIAAAcAABuAAAuAAAYAc_XAc-pAAD4AAEqAAAYAAA-AhdBAe4hAedNAdGLAAC4Ad-TAdpfAdKZAADsAdMXAAAoAdcRAdPbAACQAdRpAAByAdTnAACWAdVJAAA6AdXdAADqAdZlAAAiAdbrAADaAACGAdebAADoAdgdAADqAdilAAAiAdkpAADcAdmnAADiAdorAADaAACGAd7JAdsZAAIYAdunAADiAdwpAADcAdybAAIWAd0XAAIUAd2dAAISAd4lAAAiAd6rAADaAACGAd9pAADcAAEmAeKJAeBlAAAiAeDfAAA6AeJXAeGnAACwAeIZAAAAAACqAABEAeMlAAAiAecfAeXRAeQpAAByAeSnAACWAeWZAeVXAAAAAABSAABKAebZAeaXAAAAAABSAABKAAA-AevJAeoRAehfAAGgAejpAAByAenTAembAAGIAAAcAAEqAeuZAerlAAACAetXAAAAAAAYAABuAe3TAe0fAezXAAAoAAAYAe2lAAAiAAA-AAAQAgYLAf5NAfaJAe9fAAA6AfRTAfARAAEyAfClAAF6AfEXAAEiAfGpAAHeAfIZAAEaAfKbAAEGAfMdAAEAAfOnAAIEAfQrAAH8AACGAfTlAAF6AfZXAfWRAAEyAfYZAAAAAACqAABEAfcRAAEyAf2fAfvTAfgZAAICAfiXAAH6AfklAAF6AfmpAAHeAfobAAIAAfqdAAH-AfsnAAIEAfurAAH8AACGAfxlAAF6Af1ZAf0bAAFoAAAUAABKAf4lAAF6AAA-AgJJAf8RAAEyAgIZAgDfAgAlAAACAgCXAAAAAAAYAgFTAAEaAgHXAAAAAAAYAABuAgLRAAEyAgXTAgSfAgRZAgQXAAAAAAAYAABuAgWlAgVZAAACAABuAAA-AAAQAhAfAg_lAgsTAgdZAAACAgjRAggbAACoAgipAAByAAE6AglXAABEAgrNAgqpAgpnAABYAAE8AAE6AAAYAg2JAgxRAgwpAAByAAE6AgzNAAA6Ag1ZAAACAABuAg-XAg5ZAAAAAg9RAg8pAAByAAE6AABgAABSAAAuAhSTAhRJAhIRAhFbAAGIAhHpAAByAAE6AhQlAhLZAAACAhPNAhOnAABYAAE8AABuAAAuAAAgAhcJAhbXAhabAhXZAAAAAhZnAAIQAADQAAFQAAFSAAAgAj5NAi2LAh_JAhifAAA6Ah8TAhrRAhmZAABgAhonAACWAhqhAAC4AAHoAh1XAhulAAIeAhwhAAC4AhyZAAAAAh0nAAIQAAHoAh3hAAC4Ah7lAh6nAABYAAHYAAHAAh-hAAC4AAA8AijfAiYTAiLZAiEXAAAAAiGlAAACAiIRAAIqAiKhAAC4AAHAAiVnAiOXAACOAiQRAACWAiSlAABYAiUhAAC4AAHAAiXhAAC4AAHoAicZAibbAAFoAAAUAiiRAifnAACWAihhAAC4AAHoAABgAitTAioRAinpAAByAAEmAisnAirlAABYAAA-AAF2Ai1lAiwnAABYAi0XAizZAAAAAADQAABSAAA-AjchAjFJAi8RAi7bAAGIAAFYAjEZAi_XAAAAAjBfAAA6AjDbAAFoAAFYAAHkAjbTAjQfAjLZAjKbAAFoAAFYAjPRAjObAAGIAAFYAAHkAjURAjTpAAByAAEmAjanAjZZAjYlAAACAAA-AAHkAAF2AAEKAjqfAjlRAjiTAjhbAAGIAAFYAjkJAAA6AAEKAjpZAjolAAACAAAuAAHkAj4TAjxRAjwJAjvbAAGIAAFYAAAgAj3JAj2nAj1lAABYAAAuAAE8AAAgAAA8AkjLAkMJAkLXAj-ZAAAAAkKRAkDfAkCbAAGIAAAcAkHTAkGbAAGIAAAcAkJnAAIQAADQAABuAAAYAkafAkZTAkYXAkRZAAAAAkTnAACOAkXbAkWRAAGIAABuAAAcAAAYAAAQAkiTAkhlAkenAABYAkgZAAACAADkAAA-AAAQAAAEAm0JAmVNAlsBAk_hAk2fAkrlAAAiAk1XAkuTAAAoAkwRAAGgAkynAACwAk0ZAAAAAACeAAAyAk4lAAAiAk-TAk9XAk8ZAAAAAACeAAAyAAA2AlbLAlOfAlDlAAGWAlNXAlGTAAEiAlIRAAEyAlKnAADYAlMZAAAAAACeAAAyAlaTAlRZAAEaAlTXAAEiAlVRAAEyAlZlAlYnAABYAAFsAAAyAAA2AlrXAlqlAljTAlgZAAAAAlinAABYAAFsAlpfAlmnAABYAloZAAAAAAFsAAA2AAAuAAFUAmADAl3lAlwfAACKAl2TAlzZAAACAl1nAABYAAFsAAA2Al_XAl6TAAA0Al-fAl9ZAAAAAACeAAA2AAAyAmMLAmHXAmEZAAAAAmGnAAIQAAFsAmLlAmKnAABYAAH0AAAyAmUhAmTlAmQZAAACAmSnAABYAAFsAAC-AAAqAmzXAmsBAmlhAmgfAmbTAAAoAmdRAAGgAmfnAACwAACWAmiZAAAAAmknAACwAAFsAmrLAmoRAAEyAmqZAAAAAABuAAC4AmylAmvZAAAAAmxnAABYAAFsAABGAAAYAnufAnRTAnEXAm5lAABEAm_hAm8BAAAoAm-ZAAAAAACeAnDLAnCZAAAAAACeAAAuAnQlAnLhAnIBAAAiAnKnAABYAAH0AnPLAnOnAABYAAH0AAFUAAAyAntlAnsNAnfhAnWBAAAiAncRAnZnAABYAnbpAAByAAFaAnenAABYAAH2AnrLAnoRAnnXAnkZAAAAAnmnAABYAAFsAABSAnqnAABYAAH2AAD0AAAQAABOAn4TAn3XAn2lAnzZAAAAAn1nAABYAAFsAAA-AAAkAAA2BKLDA20BAurVAqejAn_hAAAqAorLAoCNAAAEAoEZAAB6AoOJAoHfAAEMAoJTAAEKAoNlAoMnAACuAADQAACqAoaPAoRRAAAaAoTlAAC-AoZTAoWfAAA2AoYnAAD6AAGaAABgAoiTAodfAAA2AofnAAD6AohRAAEyAAF2AoqlAolnAACuAopfAooRAAEyAABgAADQAABKApxPApOfAo7JAowTAAA2AoyNAAA6Ao0XAAAkAo2lAAA-Ao4RAAF8Ao6nAAD6AAGsAo9TAAA2ApFXApANAAAYApCZAAAeApERAAE-AABgApNlApIZAAB6ApKNAABGApMnAACuAAImAAG8ApYNApRXAAAYApTlAABGApXTApWJAAAQAAAgAABEApilApbZAAB6ApdnAACuAphTApgJAABOAAAgAADQApsTAprJApmRAAASApoXAABSApqnAAD6AAGsAAAgApwXApvZAAAeAACqAABEAqLfAp0TAAA2AqKlAp3ZAAB6AqDJAp6nAACuAqCRAp9NAAA6Ap_bAABiAqBpAAGmAAE6AAE8AqFnAACuAqJRAqIXAAAyAABSAABgAAAuAqdlAqOZAAB6AqQnAACuAqcTAqbJAqaRAqVNAAAQAqXbAACcAqZrAAD2AAE4AAE8AAAgAADQAAAuAscNAqhLAAAEArRhAqyfAqlJAAA4AqnTAAA8AqtPAqqRAAAKAqsZAAB6AABgAqvZAAB6AqxRAAB0AABgArCPAq1RAAAKAq3ZAAB6Aq_TAq6JAAAQAq8lAABeAq-nAADiAAGaArBlAABeAACqArMJArFZAAB6ArHTAAAQArLlArKnAADiAADQAACqArORAAB0ArQnAADiAAF2Ar5PAroJArVTAAAQArhfArYRAAAKAraZAAB6ArcXAAAYAredAABkArgpAAEmAAGwArjRAAAKArlXAAAYArnZAAB6AAGuArqRAAAKAr4fAr1TAruXAAAYArwZAAB6ArydAABkAr0pAAEqAAGwAr3ZAAB6AABgAAAgAsPJAr8TAAAQAsCfAr_RAAB0AsBnAADyAAE8AsERAAB0AsOXAsHZAAAeAsNlAsMbAsLnAAF-AADQAAFQAAAuAAFSAsbfAsWTAsTRAAB0AsVnAACAAAE8AsYRAAB0AsaZAAB6AABgAAAgAtyhAtDfAsgTAAA8As0PAsrRAskLAAAaAsmJAABsAsoXAAE-AsqlAABwAAIeAsxJAsuLAAAgAswnAADiAACWAszZAAB6AABgAs6JAs3RAAGgAs5nAADiAACWAtClAs9nAADiAtBRAtAXAAHAAABSAACWAABGAtbPAtQRAtHLAAAaAtJXAAE-AtNTAtMJAAASAAA6AtPlAABwAABEAtYTAtXJAtULAAEKAtWnAADiAACWAAA6AtaZAAB6AAIqAtxJAtqTAtfnAADiAtpRAtiZAABgAtkbAAEwAtmLAAEKAtopAAHWAACkAACWAtwXAttZAAAeAtvlAAHAAABGAABCAAA6AuqLAuNPAt2RAAAaAuCJAt5TAAEKAt_fAt8ZAAB6At-nAADYAACWAuBZAAB6AAIqAuMfAuJTAuGZAAB6AuInAACAAACWAuLZAAB6AABgAAA6AudJAuQTAAEKAuWfAuTRAAEyAuVnAADYAACWAucXAuZZAAAeAubRAAEyAAIqAABCAupfAukTAuhnAACAAujRAAEyAACWAumRAAEyAuoZAAB6AABgAAA6AAC4AyhjAwANAuvLAAAEAuxhAAAqAvZPAvIJAu1fAAA6Au_TAu4ZAAIOAu6nAAD6Au8RAAAKAu-lAABGAAGsAvBlAABGAvDRAAAKAvHXAvGnAAD6AAGsAABEAvKRAAAKAvMlAABGAvYfAvTTAvQXAABCAvSnAAD6AAGsAvXXAvWZAAAGAABgAAG8AAAgAvvfAvmTAvdJAAA6AvllAvgZAACqAvinAACuAvkRAAB0AAE8AAAuAvoJAAA6AvulAvrnAACuAvtRAAB0AAE8AAAuAv_JAv2TAvzRAAB0Av1nAAD6AAE8Av-lAv5nAACuAv9XAv8RAAB0AAE8AACOAAAuAAAgAxYPAwhLAwEhAAAqAwUJAwHfAAEMAwNTAwKZAAEaAwMRAAAaAABuAwPlAAC-AwTXAwSZAAHOAACqAABEAwWRAAAaAwgZAwZlAAAMAwdfAwcTAAHSAAAQAwfXAAHOAAGSAABuAwjhAAAqAxFfAw4JAwvTAwolAAA-AwqRAAF8AwsXAABSAwuZAAHSAABuAwxnAAD6AwzRAAF8Aw3ZAw2lAAA-AAGsAABuAxETAw7ZAAHSAxBXAw-nAACOAxARAAHUAABuAxDnAAD6AAC8AAAQAxXTAxWJAxPZAxKlAABKAxMRAABgAxOnAAD6AAGsAxRnAAD6AxVRAxUXAABSAAC8AABuAAAgAAC6AxahAAAqAx-LAxtJAxefAAEMAxkTAxhZAAEaAxjRAAEyAABuAxsXAxpZAxopAAG0AAEqAxrnAAD6AADQAAAYAx9TAx4fAxxZAAHSAx3XAx0nAACOAx2RAAEyAABuAAAYAx6nAAD6Ax8RAAEyAAF2AAAQAySfAyHTAyGlAyDZAACqAyFXAABEAAAYAAAuAyRJAyKnAAD6AyQRAyPXAyOpAAGmAAE6AAAYAAE8AAAQAygTAyfJAyWnAAD6AyeRAydXAyaZAABgAycbAAG4AAAcAAAYAAE8AAAgAAC6A0pNAziJAzHfAymhAAA4Ay4PAytTAyqZAAIOAysnAADyAAFsAyvRAAAKAyxlAAA-Ay3XAy0nAABmAy2ZAAAGAACeAAAyAy6LAAAEAzGlAzBTAy-ZAACqAzAXAABEAAFUAzDRAAB0AzFnAADyAAE8AAAuAzhTAzKZAAIOAzMLAAAEAzWPAzPXAABSAzRRAAAKAzVlAzUhAABeAAD8AAAyAzahAzZnAADiAAFsAzgXAzflAzenAAIiAAFsAAAuAAFUAAA2A0APAzlRAAAKAzzlAzohAABeAzqZAAAIAzyTAzxfAzuXAABEAzwLAAAEAAD8AAD-AABgAz5fAz4XAz3ZAAAGAACeAAAyAz_TAz-ZAz9XAAAGAAAyAACeAAA2A0cfA0RTA0KhA0FZAADsA0JlA0InAADiAAFsAACeA0MLAAAEA0QXA0PlAABEAAAuAAFUA0blA0YhA0VRAAB0A0XnAADiAAH2A0aLAAAEAAD0AABOA0oTA0fRAAB0A0nlA0khA0jnAADiAAF2A0mLAAAEAAAgAAA-AAA2A13PA1ifA1DJA04hA0vRAABsA0zTA0yZAADsAABuA01lAAA-A03nAADiAACWA06lAAA-A1CLA09RAAAaA1BZA1AXAAHOAAAyAABuAAC4A1PhA1OTA1HZAADsA1NRA1KLAAAaA1MlAABwAACeAABuAAAQA1hTA1YXA1TlAABEA1XZA1WLAAHOAAC4AACeA1glA1fLA1cZAAAMA1eRAAAaAABuAAC4AAAyAAAQA12TA11JA1qLA1nRAAAaA1pZAAEaAABuA10hA1xlA1uZAABKA1wRAABwAABuA1zXAABSAAAyAAC4AAA6AAA2A2bfA2KhA2DTA2ClA19ZAAB2A2BRA2AbAACQAAAcAABuAABGA2JJA2GRAAGgA2InAADiAACWAAAQA2aLA2TJA2SlA2PRAAEyA2RnAADYAACWAABGA2ZTA2YXA2XlAABEAABGAAAYAAAQAAC4A2zJA2yTA2phA2olA2lRA2iZAABgA2knAADiAAFsA2nnAADiAACWAABGA2xLA2sZAAEaA2wlA2vRAAEyAABuAABGAAC4AAA2AAA6A_ujA5tVA4IfA25TAAA2A3XJA3KPA29NAAA6A2_XAAAkA3BlAAA-A3DRAAF8A3JhA3GLAAAgA3IZAAB6AAEcAAAiA3MZAAB6A3OnAAD6A3WLA3RhAAAgA3VlA3UXAAAyAACwAAAiAAC2A4BPA3gXA3bNAAAYA3dZAAAeA3fRAAE-AABgA3slA3jZAAB6A3rLA3mhAAAuA3oNAABGA3qnAACuAACwAAEiA4ALA3_hA3wNAAC4A3yZAAB6A3-RA31bAAAsA33nAAD6A35rAAD2A37dAAB8A39pAAE6AACGAABgAAAiAAEiA4DZAAB6A4HlA4GXAAAyAABSAABKA4mXA4ZPA4MNAAAYA4OlAAAyA4QZAAAeA4YTA4TJAABSA4XLA4WhAAFUAAAiAAGWAACqA4blAAAyA4lJA4eZAAAeA4kTA4jhA4iLAAD0AAC2AAAiAACqAAA-A5oTA4_JA42PA4rNAAAQA4tlAABOA4vRAAASA41hA4yLAAD0A40ZAAB6AAEcAAAiA44ZAAB6A4-LA47hAAD0A49nAAD6AACwAAC2A5lPA5KlA5DNAABGA5FnAACuA5JLA5IhAAAuAACwAAFwA5eRA5NNAAAKA5dLA5chA5RnAAD6A5TbAAAsA5VrAAD2A5XZAAB6A5ZdAAB8A5bpAAE6AACGAAAiAAGWA5kLA5jhA5ibAAAsAABiAAAiAAGWA5nnAAD6AABmA5slA5rnAACuAACOAABEA8FNA6yPA6NfA5yJAAA6A6ATA51XAABCA53RAAAKA55lAABGA5_hA58LAAC4A5-ZAAHSAAEcAAAiA6CRAAAKA6ILA6FhAAC4A6HlAABGAAAiA6MXA6LZAAAGAABgAAEiA6PlAABGA6jTA6cJA6TRAAAKA6VXAABSA6bhA6YLAAC4A6aZAAIOAAEcAAAiA6eRAAAKA6iLA6hhAAC4AAAiAAGWA6xXA6mRAAAKA6sJA6rhA6qZAAAGAACqAAAiA6wbA6vZAAAGAABgAABiAABEA7YJA61fAAA6A7DTA7CLA65hAAC4A67nAAD6A69ZAAIOA7BXA7AlAAIeAAAiAACwAAC2A7NhA7GnAAD6A7MXA7LZA7KLAAC4AAC2AADQAACOA7XLA7WlA7RnAACuA7VXA7UZAADEAADQAAAoAAAiAAC2A72fA7nTA7cnAAD6A7mLA7fZAAHSA7hhAAC4A7lXA7klAABEAAAiAACwAAC2A71LA7qnAAD6A7shAAC4A70lA7zXA7wRAAB0A7yZAADEAABgAABSAAAiAAC2A8ELA8DlA76nAACuA7-TA79hAAC4AAFcA8CXA8BRAAB0AAF2AABSAAA-AAC2A9rfA9GPA8fJA8STA8LXAABSA8NlAAA-A8RLA8QhAAAgAAAiAADCA8URAAF8A8aLA8XhAAAgA8ZlAAA-AAAiA8eXA8dZAAFyAABuAADCA9FTA8sXA8jZAAHSA8llAABEA8rhA8oLAAFSA8qRAAHUAABuAAAiA9ELA8_hA8wlAAAuA8yZAAHSA8-RA81bAAFQA83dAAFOA85nAAD6A87rAAD2A89pAAE6AACGAABuA9BZAAHSA9DnAAD6AACwAADCAAAQA9YTA9XLA9KZAAHSA9WXA9NlAABEA9VhA9URA9RJAAAgA9TbAAHIAAAcAABuAAAiAAAYAAC2A9qJA9pLA9chAAAgA9olA9fnAACuA9nXA9iZAADEA9mRA9lbAABiAAAcAABuAAAYAAAiAAC2AAAQA-_JA-gTA-PPA-MLA-DhA9yZAAHQA90nAAD6A92rAAD2A94bAAAUA96lAAAuA-CRA99XAABSA9_dAABUA-BpAAE6AACGAABoA-LlA-GZAABKA-InAACuA-KXAABSAACwAAAiA-OXAABSAADCA-fLA-WZA-ThAAHQA-VlAADEAAAiA-YnAAD6A-eXA-dRA-cbAAG4AAAcAABuAAAYAAC2A-0LA-plA-knAACuA-oXA-nZAADEAADQAACOA-zXA-yZA-xhA-uPAAGYA-wpAAG0AAEqAAAiAACqAABEA--hA-9lA-8XA-5ZAADEA-7nAACuAADQAADCAAHMAAC6A_tTA_iPA_ZLA_ShA_FlAAAuA_NRA_InAAD6A_MXA_LZAAGYAADkAAGSA_RZA_QXAAGYAAGSAABuA_YlA_VnAACuA_XZAADEAADkAAAiA_hlA_cnAACuA_gXA_fZAADEAADkAADCAAGWA_sLA_rlA_mnAACuA_qXA_pZAADEAADkAAAYAAA-AAC2AAAQBF6VBCdNBBIPBAPJA_0TAAAQBACfA_3RAAAKA_5XAAAYA_7lAAA-BABhA_-LAAAgBAAZAAB6AAEcAAAiBAEXAAAYBAGRAAAKBAOhBANlBAKLAAAuBAMZAAAIAAEcAABEAAAoBARRAAAKBATXAAAYBA7LBAkhBAdTBAYfAAC6BAalAAAuBAcbAAAcAABiBAflAAAuBAjfBAiZAAB6AABgAABEBA0fBAxTBAwlBApZAAAIBArbAAAcBAtdAABkBAvnAACAAACwAAAiBAzZAAB6AABgBA6TBA5lBA4ZAAAIAAGGAAAiAAAoBBBfBBATBA_ZAAB6AAEcAAEiBBHTBBGlBBFZAAAIAAEcAAGWAAEiBB0JBBLTAAAQBBbfBBORAAB0BBaLBBRhAAAgBBTZAAB6BBZlBBWnAADyBBYXAAGSAACwAAAiAAC2BBlhBBeZAAB6BBklBBjnBBiLAAGAAAC2AADQAACqBBzLBByXBBpZAAAeBBxlBBwbBBtRAAB0BBvnAAF-AADQAADoAAAiAAAoAAC2BCKfBCDTBCCLBB5ZAAB6BB7hAAC6BCBlBB-XAABEBCAnAACAAACwAAAiAAC2BCJLBCGRAAB0BCIZAAB6AABgAAC2BCcLBCNRAAB0BCVTBCUlBCTnBCShAAGAAAFcAAF2AAA-BCblBCaXBCZZAAAeAABgAABSAAA-AAC2BE3PBDuTBDZfBCuJBCjRAAASBCrLBCmhAAAgBCoXAABSBCqlAAA-AAAiBCtlAAA-AAF6BDILBDBhBCyXAAFSBC0nAACABC2bAAFQBC4dAAB8BC6rAACCBC8ZAAB6BC-pAAE6BDAlAAAuAACGBDFXBDElAABEAAAiBDHnAACAAACwBDMXBDLlAABEAAF6BDWRBDVlBDQZAAB6BDSbAACoBDUpAAEuAAHeAAF6BDYnAACAAACWBDtJBDcRAAASBDmLBDhhBDgnAAE2AACWBDjXAABSBDlZAAB6AAHgBDoXAABSBDshBDrZAAB6AAEcAAC4AAA6BEcfBEBJBD4RBDzlAAA-BD3hBD2LAAAgAAF6AAAiBD-LBD7hAAAgBD9lAAA-AAAiBEAlAAA-AAF6BETLBEMhBEJRBEGXAAE-BEIlAAAuAAIeBELZAAB6AABgBESXBEPRAAE-BERZAAAeAABgAAIUBEbXBEWRAAE-BEabBEZZAAAeAABgAAEGAAEiBEuLBEnhBEkRBEhXAAE-BEjlAAAuAABEBEmZAAB6AAIqBEtXBEqRAAE-BEsZAAAeAAIqAAAoBE2XBE1bBEyZAAAeBE0RAAEwAAIqAAIAAAH6BFZfBFITBFHLBE8nAACABFGhBFFRBFEXBFBZAAAeBFDpAACMAACkAAHsAACWAAGiAAC2BFYLBFNJBFMhAAAgAAGiBFXhBFWlBFTRBFSbAAEwAAAUBFVZAAB6AABgAABGAAGiAAC2BF5JBFsTBFrLBFqhBFfnAAE2BFpRBFiZAABgBFkbAAEwBFoXBFnlAAG8AABGAAHsAACWAAGiAAC2BF4LBF3XBFwZAAAeBF2lBF1bBF0RAAEwAAIqAAFMAABGAABCAAC2AAA6BI6NBHHJBGmTBGNXBGAPAABSBGCZAACiBGMlBGFfAABEBGLLBGIhAAG8BGKnAAIiAAFsAAC2AACeBGllBGaPBGRfAAA-BGTZAAAIBGZhBGWLAAAuBGYRAAAKAAEcAACyBGkhBGdRAAB0BGjLBGgfAAAgBGinAAGAAAH0AAC2AACyAAAyBHGfBG1PBGqlAAA-BG0XBGtRAAAKBGzhBGwLAAAgBGyZAAAGAACeAAAiAAAyBG5hBG4LAAAgAAC2BHFLBHElBG9nAADyBHDXBHARAAB0BHCZAAGkAAFsAACwAAAiAAC2AAA2BIJPBHoLBHbhBHMlAAAuBHORAAAKBHWfBHVXBHSTAAFSBHUZAAAGAABgAAAyBHaZBHZXAAAGAAAyAACeBHnXBHeZAAAGBHgRAAAKBHmfBHlTBHklAABEAAAiAABgAAD-AACyBH-XBH3fBHwTBHtlAABEBHvZAAAGAACeBHyRAAAKBH2bBH1ZAAAGAABgAAEGBH5RAAAKBH9bBH8ZAAAGAAD-AAEOBIIfBIHTBIGlBIDRAAAKBIFZAAAIAAEcAAAyAAEiAAEgBIpfBIeTBIVXBIOlAABEBIUhBITZBISLAAHcAAC2AACeAAAiBIdhBIclBIbnBIaLAAGAAAC2AAH0AAAyAACyBIoLBInlBImhBIjRAAB0BIlnAAGAAAH2AAIgAABOAAC2BI5TBI4LBI3XBI2lBIvRAAB0BI1pBI0nBIzhAAGAAAFcAAF2AAEmAAA-AAAkAAC2AAA2BJ0PBJhLBJQhBJHfBJAJAAAgBJGTBJDXAAFSBJFlAAAuAAAyAAAQBJPTBJOJBJLlAAAuBJNXAABSAAAyAAA6AAA2BJgXBJZJBJUTAABSBJYfBJXlAAA-AAAiAAA2BJffBJeTBJdlAABEAAAiAAAQAAA6AACyBJrJBJqXBJlTAABSBJpfBJolAAA-AAF6AAA2AADCBJzfBJyTBJxXBJwlAABEAAF6AADCAAAQAAA6BKKLBKBJBKAXBJ_hBJ8TBJ7lAAG8AABGBJ-fAAAgAAA2AAGiAAAYBKJfBKITBKHXBKGlAABEAABGAAAYAAAQAAA6AAC2BadBBUEVBPNjBMyNBLHLBKShAAC4BKmfBKVJAAA6BKXTAAA2BKdPBKaZAADSBKcRAAAaAABgBKfZAADSBKhnAAIEBKllBKkRAAEyAABgAABKBK0PBKplAABGBKrXAAAYBKzTBKuJAAAQBKwRAAAaBKynAAIEAAGaAABEBK8JBK3TAAAQBK5ZAADSBK7nAAIEAADQBK-nAAIEBLGlBLBZAACeBLFTBLERAAEyAAF2AADQAAA-BMFPBLSJBLLfAAA6BLNTAAAQBLPXAAAYBLRlAABGAABEBL8hBLVXAAAYBLXlAABGBLpfBLaTAAA2BLcZAAEWBLoRBLfdAABkBLhnAACWBLjpAACkBLlbAAAcBLnrAADaAACGAABgBL7TBL4RBLtZAABuBLvdAABkBLxnAACWBLzpAACkBL1bAAAcBL3rAADaAACGBL6nAADiAAGaAABEBL-XAAAYBMCTBMBfAAA2AAAgBMElAABGAAG8BMfhBMIZAAEWBMQJBMLfAAA6BMNTAAAQBMPnAADiAADQBMaTBMTfAAA2BMVnAADiBMZlBMYXAAAyAABmAAA-BMelBMdXAAAyAABSAABKBMpfBMiTAAA2BMkJAAA6BMolBMnXAAAyAABSAAAuBMxJBMsTAAAQBMwXBMvlAAAyAAAuAAFSAAAgBOAhBN_PBNoJBNBfBM4TAAA2BM6LAAAgBM8RAABsBM-XAAAkBNAZAAEWAAFkBNZTBNELAAD0BNGlAABOBNIXAABSBNWRBNLZAABgBNNbAAAUBNPdAABUBNRnAADiBNTpAAFaBNVrAADaAACGBNYZAAEWAAFkBNjlBNcZAAB2BNeLAAAuBNgXAAAyBNinAADiAACOBNnXBNmZAACsAACqAABEBNylBNrZAAB2BNtRAABwBNxTBNwXAAAyAAFkAABgBN-fBN1TAAA2BN7RBN4LAAAaBN6XAAHqAAA0BN9ZAAEWAABgAACKAAAWBOuJBOtPBOQfBOFTAAA2BONLBOIRAAAaBOKXAAAkBOMZAAEYAAFkBOPlAAA-AAGEBOcTBOTlAABOBObLBOWRAAAaBOYXAABSBOaZAAEaAAFkAAGEBOkXBOflAAAyBOjLBOiZAAHOAACqAAGEBOslBOnZAACeBOrLBOqRAAAaAAFkAAIoAABEAAAWBO-fBOxTAAA2BO9PBO8XBO1lAAAyBO5RBO4LAAAaAAGEBO7nAAH0AAFmAAA0AAAWBPMlBPLPBPCXAAAyBPKTBPJLBPGRAAAaBPIZAAAMAAFkAAAgAAA0AAAWAACKBSXNBQuLBQFPBP2fBPhJBPUTAAAQBPWhAAAgBPYZAADSBPaRAAAaBPcXAAAYBPedAABkBPglAAA-AAAwBPphBPkTAAC6BPmRAAAaBPoZAADSAABgBPrZAADSBPzTBPuXAAAYBPwdAABkBPynAADGAAGQBP1RAAAaAABgBP4XAAAYBQETBP7RAAAaBP9JAAAQBQDlBQAhAAAuBQCZAAAMAAGKAAAwAAHKBQZJBQQfBQJTAAAQBQLhAAAgBQNnAADYBQPRAAEyAAHwBQSTAAAQBQYXBQVZAADABQXnAAIkAADQAAHKBQtfBQmTBQdhAAC6BQfnAADGBQhZAADSBQlXBQklAABEAAAwAAGQBQoZAADSBQsnBQrRAAEyAABgAAHyAAFeBRuPBRdfBQ8JBQzTAAAQBQ5hBQ2RAABsBQ4lAAA-AAAwBQ7lAAA-AAAwBRSTBRJhBRAXAAAYBRIlBRDZAAB2BRFbAAAcBRHpAAEqAAD4AAAwBRLXAAAYBRRlBROZAACqBRQpAAEqAAD4AAAwBRahBRXRBRWlAABwAAAwBRZbAAAcAAG4BRcXAAAYAAG6BRrTBRgJAAAQBRqhBRplBRkRAABwBRmXAAAYBRoZAAB2AAGKAAAwAAAgBRtXAAAYAAHKBSWhBSJfBR8TBRzZAADsBR1JAAAQBR3nAADiBR7lBR6XAABEAAGQAAAwBSCJBR_RAAGgBSBnAADiAAHwBSGZBSFlAAB2AAAwBSInAADiAAHyBSVJBSMTAAAQBSUlBSPnAADiBSTXBSSZAAB2AADQAACOAAAwAAFeAAGOBUDPBTafBSpJBSmhBSdRAABsBSjTBSgLAAAgBSilAAA-AAAwBSllAAA-AAAwBSolAAA-AAAwBTFhBS6TBSxLBSuRAAAaBSwlAAAuAAAwBS5lBS0ZAAB2BS2RAABwBS4XAABEAAFkAAAwBTARBS9LAAAaBS_lAABwAAAwBTElBTDZAAB2AABgAAAwBTRTBTQlBTJXAABEBTPLBTMRAAAaBTOZAAAMAAFkAAC4AAAwBTZLBTURAAAaBTYXBTXZAAHOAABgAAA0AAC4BTyTBTxJBToLBTfRAAAaBTnlBTiZAAAMBTkhAAAuBTmXAABSAAFkAAAwBTwhBTvlBTsRAABwBTunAADiAACWAAAwAAC4AAA6BUClBT5hBT2RAABwBT4ZAAB2AAIqBUBXBUALBT9RAAAaBT_ZAAAMAAIqAAC4AAHKAAAwAAAWBYKPBV5lBUufBUJJAAA-BUTTBUQhBUNLAAAuBUPXAABEAABIBUSXAABEAABIBUhhBUWLAAAuBUgNBUZjAABGBUbRAABwBUfXBUeZAAB2AABgAABIAAAQBUtNBUkjAABGBUsXBUrLBUoRAAAaBUqZAAAMAABgAAD0AABIAAAQBViTBVBJBU-LBUzhAAAuBU1ZAAAMBU7jBU4NAABGBU6RAAAaAABuBU9XAABSAABIBVAXAABSAABIBVRhBVELAAAuBVMjBVHNAABGBVJRAABwBVLZAAB2AABuBVORAABwBVQZAAB2AAD-BVbjBVUNAABGBVaLBVXRAAAaBVZZAAAMAABuAAAgBVhLBVeRAAAaBVgZAAAMAAD-AAAgBV4jBVlNAABGBVthBVoRAABwBVsJBVrZAAB2AABuAAAQBV3LBV2JBV1XBVyZAAAMBV0RAAAaAABuAABIAAAQAAC6AAA2BYJjBXWfBWdJBWQhBWFTBWALAAAgBWCRAABsBWEXAABSAABIBWHRAABsBWJNAAA6BWPZBWMLAAAgBWOnAADiAAFmAABuBWSNAAA6BWcLBWVRAAAaBWbZBWYTAAEaBWanAADYAAFmAABuAAGEBW5TBWshBWnLBWiNAAC4BWkRAAAaBWmZAADsAABuBWrXBWqZAACSAACaAABIBWwNBWvXAABCAABIBW4XBW3LBW0RAAAaBW2ZAAHOAABuAAGEAABIBXVNBXELBW9RAAAaBXDZBXAhAAC4BXCXAAHOAABIAABgBXUhBXPRBXInAACWBXKpAACkBXOXBXNZAACmAACaAABIBXTZBXSXAACmAABIAABgAAHEAAAQBYITBXzJBXkLBXbRAAAaBXhNBXehAAC4BXgXAABSAABIBXjZAAEaAABuBXoNBXnXAABSAABIBXsRBXrbAAAUAABABXyZBXxhBXwnAADiAAFmAAGEAABuBYHNBX6LBX3RAAAaBX5nAAIEAAGaBYGhBX9nAADiBYFRBYApAACkBYEXBYDZAACmAACaAABIAAGaAAAgAACKAACIAAAwBZqjBZpNBZSTBYlfBYULBYRZAAICBYTRAAEyAAGMBYchBYXZAADsBYbRBYabAACQAABAAAGMBYklBYhRBYgbAACoAABABYjXAABEAABIAAAuBY_JBYuLBYphAAC4BYrZAAEaBYtRAAEyAAGMBY0hBYxZAAIYBYzdAAISAAFABY6RBY5lBY4bAAG4AABAAAAuBY-lBY9XAAIeAABIAAAuBZFLBZCnAAIEBZERAAEyAAF2BZRhBZQlBZJnAADiBZPRBZOXBZNpAAHWAAEmAABIAAF2AAA-AAAgBZoJBZVfAAA6BZdLBZclBZZnAAF0BZbZAAIcAADQAACIBZnhBZmlBZhnAADiBZlXBZkZAAB2AADQAABIAACIAAFCAACYAAAWBaUJBaTlBZ6fBZzhBZwRAAGgBZyZAAB2AAGMBZ5LBZ2RAAEyBZ4nAADYAAHwAAGOBaSTBaHhBaGXBaDRBaALAAEyBaCbAAG4AABABaFZAAB2AAGMAABIBaRLBaQNBaLRAAEyBaPXBaOZAAEaAAGMAABIAAAWAAGOAAA2AAAwBacTBabfBaalBaZXAABEAABIAAAwAAFeAACYBedVBcqjBbrNBa-PBatJBakfAAA6BamTAAAQBaoXAAAYBashBarlAABGAABEAAAoBavXAAAYBa1LBayhAAC4Ba0lAABGAAAiBa5fBa4TAAA2AAEiBa9TBa8lAABGAAGWAAEiBbUJBbBfAAA6BbDTAAAQBbPhBbKXBbHlAAAyBbJLAAC4AAC2BbOlBbNLAAC4AAC2AABEBbTXBbSlAAAyAAAiAAAoBbgfBbXTAAA2BbfLBbeXBbblAAAyBbdhAAC4AAAiAABSAAC2BbqLBbplBbkXAAAyBboTBbnhAAC4AAFcAABSAAA-AAC2BcPJBcOPBb3fBbwTAAA2BbylAAA-Bb2hBb1LAAAgAAAEAAAiBb_TBb6lAABOBb-hBb9LAAD0AAAEAAAiBcHXBcClAAAyBcGhBcFLAAFUAAAEAAAiBcNhBcMLBcLlAAAuAABEAAAEAAAoAAAWBcdfBcSTAAA2BccXBcVlAAAyBcbPBcaLBcZhAAFUAAAiAAAEAAAWAAA0BcplBcgXAAAyBcoTBcnPBcmLBclhAAAuAAA4AAAEAAAWAAA0AACKBeENBdZPBdMfBczJBcwTAAAQBcylAAA-AAAwBdLhBc-LBc3TAAC6Bc7RBc6lAAAuAAAwBc9bAAAcAAG4BdITBdBXAAAYBdFZBdElAACqAAAwBdHpAAEqAAD4BdKbAAAcAAEGAAAqBdWTBdPJAAAQBdVLBdUhBdTlAAAuAAAwAAAqAAEMBdYXAAAYAAHKBeDLBdsJBdrhBdeTAAAQBdgfAAAgBdqXBdplBdknAAC8BdoRBdnZAABuAADQAAHwAAAwAAHKAAAqBeCfBdxTBdwhAAC6AAAqBeBhBd6RBd1ZAABuBd5lBd4nAAGsAAHyAAAwBeAnBd_bBd-XAAC8AABSAAAUAAHwAAAqAAFeAAC2BecPBebLBeahBeRfBeKJAAAgBeOTBeNlAAAuAAAwBeQlAAAuAAAwBeXTBeWJBeVlAAAuAAAwAAA6BeZlAAAuAAAwAAAqAAAEAAAWBgLjBfYNBfBPBeufBejJAAA6BenTBemXAABCAABIBetLBeqhAAC4BeslAABGAAAiAAEKBe8TBezJBeyXAABSAABIBe5hBe2LAAC4Be4lAABGAAGWBe7lAABGAAAiBfAhBe_lAABGAACIAAA8BfXLBfEhAAC4BfOfBfLTBfKlBfJXAABEAABIAAAiBfNJAAA6AACYBfWTBfVJBfUXBfTlAAIeAAAiAABIAAFcAAA8AAC2BgKPBf1JBf0LBfrhBfefAAAgBfoTBfhlAAAuBflRBfkbAAAUAABABfnXAABSAABIBfqlAAAuAACIBfvfBfulAAA-AAAiBfzTBfyXAABSAABIAAA8AAAEBgJLBgAhBf_TBf8fBf7XAAFSAABIBf-lAAAuAACKAAAQBgIfBgHTBgGlBgFXAABEAABIAAAiAAAQAAA4AAAEAAAWBglPBgkXBgZfBgYlBgRTAABEBgTJAAA-BgXLBgWhAAAuAAAqAAEKAAAwBgjTBgcJAABSBgiLBghhBgglAAAuAAAwAAAqAAEMAAA2AABIBg7LBgyJBgxhBgwlBgvXBgsTAAG8BgufAAAgAAA2AABIAAAwAAAqBg6fBg5TBg4XBg3lAABEAAAwAABIAACYAAFeAAC2CaAFB3vDBneBBjfVBhyjBhZPBhELAAC2BhOJBhHfAAFeBhJTAACYBhLXAABIBhNlAAAwAABEBhQhAAAqBhSlAAAwBhUXAABIBhYTBhXfAAA2AAAgAAG8BhbXAABIBhnfBheTAAA2BhmJBhhLAAEMBhjhAAAqBhllAAAwAAAuAABSBhplAAAwBhxTBhwJBhtLAAEKBhvhAAAqAAAuAAA-AABEBimNBh1PAAAWBiLJBh4LAAAEBiChBh7fAAA4Bh9TAAAQBh_lAAAiBiBXAABIAABEBiETAAAQBiIfBiHlAACKAAAuBiKXAABIAAFSBiNLAAAEBiXhBiUfBiRTAAA8BiTXAABIAABSBiWlAAAiAAA-BilfBicTBiblAACIAAAuBiklBihRBigXAABIAABSBijbAABAAAAUAAAuAAAgBi-PBipLAAC2Bi9hBi0fBitTAAA8BivJAAFcBixXAABIBizlAAAiAAIeBi4TBi3JAACYAAA6Bi6lAAAiBi8XAABIAABEAAC4BjSfBjFTBjChAAA8BjElAACIAABGBjPJBjKhBjJlAAAiAABGBjOLBjNlAAGWAABGAAC4BjRXAABIAABSBjeJBjbTBjWLAAEKBjahBjZlAAAiAABGAAC4BjdXAABIAABCAAA6BlTjBj6NBjjPAAAWBjlLAAAEBjnhAAAqBjxfBjsTBjrlAAAwAAAuBjuJAAA6BjwlAAAwAAAuBj5JBj2TBj1lAAAwAAAuBj4lAAAwAAAuAAAgBkmPBj9LAAC2BkVJBkAfAAFeBkSTBkDhAAAqBkLRBkGnAAHwBkIbAAAUBkKXAABSAAC8BkRZBkOlAAAwBkQnAAHyAAGsAABuBkUhAAAqAAC6BkXhAAAqBklTBkkfBkbXAAHKBkdlAAAwBkjnBkgRAAHwBkiZAADQAABuAAC8AAAgAAAQBk0fBkrTBkqXAAHKAAAYBkzJBkuLAAEMBkwhAAAqBkylAAAwAAAuAAAQBlOJBk3hAAAqBlFLBk8TBk7bAAEGAAAcBlEXBlBZBlApAAD4AAEqBlDlAAAwAACqAAAYBlNTBlKRBlJbAAG4AAAcBlMlAAAwAAAuAAC6BlSTBlRlAAAwAAA-AAAQBmTNBlwJBljfBlYlAACKBliXBlbTAAA0BldPAAAWBlfLAAAEBlhhAAA4AAAuAAAyBlvTBlmXAAA0BlulBlpPAAAWBlrLAAAEBlthAAAiAAFUAAAyAAA2BlyPAAAWBmKfBmDTBl8XBl3hAAAoBl5LAAAEBl7lAABEAAAuBmClBl_hAAAiBmBLAAAEAAFUAAAyBmJlBmGhAAAiBmILAAAEAAD0AABOBmSTBmRlBmOhAAAiBmQLAAAEAAAgAAA-AAA2BnBPBmsJBmhfBmYLAAC2BmalAAA-BmgXBmdTAABSBmfhAAFcAAC4AAAyBmrTBmkLAAC2BmmXAABSBmqlBmphAAAiAAC4AAAyAAA2BnAfBm_TBm0hBmxXAAAoBmzlAAAiAAAyBm6XBm3lAABEBm5LAAC2AAC4Bm-lBm9LAAC2AAC4AAAyAAAQAAA6BnTJBnSXBnNLBnKfBnHTAAEiBnJlAAGWAABGBnMTAAEiAAA2BnRhBnQlAAAiAABGAAC4AAAYBndfBncTBnbXBnYhAAAoBnalAABEAABGAAAYAAAQAAA6Bt4VBpzPBoUjBnrJBnkTAACYBnmfAAFeBnolAAAwBnqXAABIAABEBntlAAAwBoHfBnwTAAA2Bn8hBnzLAAGOBn1NAAAWBn7RBn4XAABIBn6ZAAGMAAEaAAEyBn-XAABIBoCRBoBZAAGMAAB2BoGLBoFbAABAAAG4AAEyBoPhBoKLAAGOBoORBoNnAAHwAADYAAEyBoTRBoSZAAGMAAB2AAGgBoWNAAAWBouTBoZJAACYBotfBomLBodhAAFCBoflAACIBolnBoiXAABIBokZAADQAAB2AADiBoolAACIBosnBorZAADQAAIcAAF0AAA6BpcfBpDJBo-LBozhAAAgBo1lAAA-Bo9nBo4RAAF2Bo6XAABIBo8pAAEmAAHWAADiBpCnBpBRAAF2AAEyAAIEBpVLBpQhBpLRBpIlAAAuBpKXAABIAAIeBpNlAAAuBpPbAABAAAG4BpUZBpTdAAFAAAISAAIYBpbhBpaZBpZRAAGMAAEyAAEaAAC4BpuLBpnhBpglAAAuBpkRBpjXAABIAABEBpmbAABAAACoBptZBpqRAAGMBpsbAABAAACQAADsBpyZBpxRAAGMAAEyAAICBsFlBp2jAAAwBqqfBp5TAACIBqPJBp8NAACKBqKLBp_hAAAgBqJnBqCRAAGaBqIpBqFXAABIBqHZAACaAACmAACkAADiBqORBqNnAAGaAAIEAAAaBqfLBqcNBqZRBqUZAABuBqWhAAGEBqYnAAFmAADiBqbbAABAAAAUBqeXAABIAABSBqpRBqkNBqjZAABuAAEaBqohBqnXAABIAABSAAC4AAAaBrkJBrJTBquNAAAQBrALBqxhAAHEBq3RBq0ZAABgBq2XAABIAACmBq_nBq-pBq7XAABIBq9ZAACaAACmAACkAACWBrIRBrDZAABgBrHhBrGXAABIAAHOAAC4AAAaBrXhBrUNBrNXAABIBrPLAAGEBrTRBrSZAABuAAHOAAAaBrWXAABIAABCBrdLBraXAABIBrcZAACaAACSBrjNBriRBrhZAABuAADsAAAaAAC4BryhBrxNBroLAAGEBrwRBrrZAABuBrvTBrunAAFmAADYAAEaAAAaAAA6Br-TBr9RBr8NBr3ZAABuBr7LBr6nAAFmAADiAAAgAAA6AABsBsELBsDRBsCXAABIAABSAABsAAAgBtRfBseTBsJjAAA2BsdNBsWhBsNLAAC6BsPJAAAQBsRXAABIBsVZBsURAABuAAAaAAAMBscRBsZJAAAQBsbZAABuAAB2AABwAABGBtAJBsxhBsojBsjLAAAgBsnRBsmZAAD-AAAMAAAaBswNBsrLAAAgBsvRBsuZAABuAAAMAAAaAABGBs_LBs4jBs3RBs2ZAAD-AAB2AABwBs-NBs9RBs8ZAABuAAB2AABwAABGAAAuBtELBtDXAABIAABSBtQhBtPZBtKjBtJXAABIAABSBtONBtNRAABuAAAaAABGAAAMAAAuBt3JBtuTBthhBtWNAAAQBtgjBtZXAABIBtbLAAD0BtfRBteZAABgAAAMAAAaAABGBttLBtkNAAAQBtsjBtrRBtoXAABIBtqZAABgAAB2AABwAABGAAAuBtyhBtxXAABIAABEBt2LBt1XAABIAABEAAAuAAA-BywjBvnNBt8PAAAWBumfBuPTBuAlAAAwBuKhBuDXAAHKBuFLAAC4BuJRBuIZAAIqAAAMAAAaBuORBuNZAAIqAAB2AABwBuRJAAA6BubLBuUhAAC4BuWlAAAwBuaRBuZnAACWAADiAABwBulRBuelAAAwBukZBujhBuiXAAFkAABSAAAuAAAMAAAaBvYJBu9hBuyTBurLAAC4BuxRBuuXAAA0BuwZAABgAAHOAAAaBu0lAAAwBu8XBu3LAAC4Bu7RBu6ZAAFkAAAMAAAaAABEBvJTBvERBvBlAAAwBvDZAABgAAB2BvILBvHlAAAwAABwAAAaBvTLBvMlAAAwBvSZBvRRBvQXAAFkAABEAABwAAB2BvXRBvWlAAAwAAAuAAAaBvchBvblAAAwAAA-BvmRBvhTBvglAAAwAAA-BvlLBvklAAAwAAA-AAAgAABsBxRLBwSPBvrhAAGOBv5fBvuJAAFeBv4TBvxlAAAwBv3nBv0XAACOBv2ZAADQAAB2AADiAAAQBwHTBwCJBv_ZBv-nAAHyAADiBwBlAAAwAAB2BwGRBwFnAAHwAADiAAGgBwRZBwQJBwPnBwMlAAAwBwOXAAGQAABEAADiAAAQAADsBwkfBwXTBwWXAAHKAAAYBwjJBwahAAAgBwclAAAwBwiRBwhXBwgZAAGKAAB2AAAYAABwAAAQBxGJBwxTBwqhBwpXAAG6AAAYBwuRBwtbAAG4AAAcBwwlAAAwAABwBw7hBw6XBw1lAAAwBw5ZBw4pAAD4AAEqAACqAAAYBxFXBw-lAAAwBxEZBxDbBxCpAAD4AAEqAAAcAAB2AAAYBxQTBxLhBxKlAAAwAAA-BxPRBxOlAAAwAAA-AABsAAAQBx7PBxoJBxVfAAFeBxdTBxcZBxZnAAHyBxbRAABgAAEyAADSBxnhBxmnBxlZBxiXAAGQBxklAAAwAABEAADSAADGAAC6BxyfBxxTBxsXAAHKBxwZBxvnAADQAAIkAADAAAAQBx6TBx5hBx4nBx3RAAHwAAEyAADYAAAgAAAQByLfByKXBx_TAAHKByJRByIJByDlAAAwByHhByGZAAGKAAAMAAAuAAAQAAAaAAAYByhJByahByZZBySTByRRAABgAAAaByYXByXdByWnAAGQAADGAABkAAAYAADSBygTByfRByeZAABgAADSAAAaAAC6ByvTByuhBytZBysRByrXByqdByplAAAwAAA-AABkAAAYAAAaAADSAAAgAAAQB1MNBz_hBzSJBzDfBy2lAACKBy4PAAAWBzCXBy7TAAA0By9LAAAgBzBRBzAZAAFkAAAMAAAaAAAyBzRTBzGPAAAWBzIXAAA0BzQlBzNRBzMnAAFmAAH0BzPLAAGEAAAaAAAyAAA2BzUPAAAWBzyfBznTBzgXBzZlAABEBzfZBzcLAAIoBzeRAAFkAAAaAACeBzmlBzjLAAGEBzlZAACqAAHOAAAyBzxlBzqLAAGEBzwRBzvXBzuZAAFkAAEaAABSAAAaAABOBz-TBz3LBz2lAAGEAAA-Bz9RBz8XBz7ZAAFkAAEYAAAkAAAaAAA2B0BPAAAWB0ZJB0QlB0FfAACKB0PTB0KRB0JZAABgAAEWB0OLB0NXAAA0AAHqAAAaAAA2B0YZB0XRB0UTAABgB0WXAAFkAAAyAABwAAB2B1BfB0qTB0hlB0eXAABEB0gZAACqAACsB0pZB0oLB0nXB0mnAACOAADiAAAyAAAuAAB2B1ALB0_lB0-XB0xRB0wZAAFkAAEWB09ZB08bB07dB06nB05pB04rAACGAADaAAFaAADiAABUAAAUAABgAABSAABOAAD0B1LTB1KLB1JRB1IXB1HZAAFkAAEWAAAkAABsAAAgAAA2B24LB17PB1ihB1ZfB1SJAAAgB1YTB1VXAAFSB1XlAAAuAAAyAAAQB1hTB1gJB1dlAAAuB1fXAABSAAAyAAA6AAA2B16ZB1zJB1qTB1nlAABKB1pXAABSAAAyB1yfB1xnB1ulAAA-B1wXAABmAAAyAADiAAA2B15fB14TB13nAADQAADiAAAQAAA6AAEWB2vJB2GhB2FXB2CTB2BlAAG8AABGB2EfAAAgAAA2AAAYB2uXB2tlB2cfB2LTAABEB2PRB2OnAAGaAADiB2bZB2adB2ZnB2YpB2XbB2WrAACGAADaAAAcAACkAACWAABkAABuB2sTB2rZB2gRAABgB2qdB2pnB2opB2nbB2mrAACGAADaAAAcAACkAACWAABkAAEWAAA2AABGAAAYB23fB22TB21XB20lAABEAABGAAAYAAAQAAA6B3uhB3bfB3OPB3HJB3GnB2_lAAA-B3FZB3CTAADQB3ERAAF2AAEyAACeAAIEB3NTB3MZB3LnAADQAAIEAADSAAAQB3alB3ZXB3STAABEB3YJB3XRB3WnAAGaAAIEAAAaAAAQAAAYAABGB3tJB3sTB3nPB3mZB3lnB3ilAABKB3kRAABgAAEyAAIEAADSB3rZB3qRAABgAAAaAADSAAA2AAA6AAC4CLHBCCOjB8DVB5ENB4LPB32LAAC2B4AJB35fAAA6B37TAAAQB39XAAAYB3_lAABGAABEB4CXAAAYB4EhAAGiB4ITB4HfAAA2AAAgB4KlAABGAAG8B4fLB4WJB4PfAAA6B4RTAAAQB4TXAADCB4VlAAF6AABEB4YXAADCB4eTB4bfAAA2B4dlAAF6AAA-AABSB4xhB4iXAACyB4qJB4lfAAA6B4nTAAAQB4plAAAiAABEB4wTB4tfAAA2B4vlAAAiAAA-AABSB47fB40TAAA2B42JAAA6B46lB45XAAAyAABSAAAuB5DJB4-TAAAQB5CXB5BlAAAyAAAuAAFSAAAgB64JB53PB5YfB5JTAAA2B5LLAAC2B5NXAAAkB5PlAAA-B5XRB5SpAAEmB5UnAAF2B5WhAAFcAAGAAAB0B5kTB5bLAAC2B5dlAABOB5fhAAIgB5jRB5inAAH2AAGAAAB0B5uXB5nhAACyB5plAAAyB5rnAAH0B5tLAAC2AAGAB52lB5xhAAAiB5zZAACeB51LAAC2AAHcAABEB6ZLB6EXB57fAAEgB59TAAEiB5_lAAAyB6DRB6CZAAEcAAAIAAAKB6MfB6LRB6IbAAEOB6KZAAD-AAAGAAAKB6UTB6TRB6QbAAEGB6SZAABgAAAGAAAKB6YlB6XZAACeAAAGAABEB6nhB6cXAACyB6mZB6lRB6gfAAD-B6iTAABgB6klAAAiAABEAAAKAAAGB63lB62RB6vfB6sZAACeB6uXAAAyAAAGB6xXAAAyB61TB60ZAABgAAAGAAFSAAAKAAAuB7aTB67fAAA2B7NPB7KhB6_LAAC2B7BlAAAiB7JnB7EXAACwB7IRB7HZAAFsAAGkAAB0AADyB7MLAAC2AAAgB7ZlB7QXAAAyB7YRB7ThAAAiB7XLB7WZAACeAAAGAAAgAAAKAAA-B70XB7dlAAAyB7pPB7ghAACyB7oRB7jLAAC2B7nfB7mnAAH0AAGAAAAgAAB0B7zfB7yZB7thAACyB7xLB7wRAAEcAAAKAAAuAAAIAAA-B8CPB8BZB74lAACeB8AfB77LAAC2B7_hB7-nAAFsAAIiAAG8AABEAACiAABSB_hNB9IPB8nfB8IJAAA6B8WTB8LLAAC2B8NXAABCB8VZB8QlAABGB8SbAAFMB8URAAIqAAEwAAAeB8YLAAC2B8ahAAGiB8mnB8dRAACWB8lZB8kbB8hXAAHsB8jlAABGAAG8AAEwAABgAAE2B85TB8qLAAC2B82JB8thAAGiB8vlAABGB8zRB8yZAABgAAB6B81bAAAUAAEwB84hAAGiAAAgB87LAAC2B9HnB8-hAAGiB9ARAACWB9CXAAHsB9GZB9FpAACkAACMAAAeAACAB-STB9lfB9ULB9NXAAH6B9PbAAIAB9TZB9SRAAIqAAEwAAAeB9chB9XXAAAoB9bRB9aZAAIqAAAeAAE-B9gRB9fZAAIqAAB6B9kXB9jlAABEAAAuAAE-B-BJB9wLB9pXAAEiB9vRB9sbAAEGB9uZAABgAAAeAAE-B94hB9zXAAIUB93RB92ZAABgAAAeAAE-B98RB97ZAABgAAB6B-AXB9_lAAIeAAAuAAE-B-LRB-GLB-FlAAF6AAA-B-KhB-JlAAAiAAA-AAAgB-RlB-OhAAAiB-QLAAF6AAAgAAA-B-ofB-VJAAA6B-nRB-eLB-dXB-ahAAC4B-cZAAEcAAB6AABSB-khB-jXB-iZAAHgAAB6AABSB-mnAACWAAE2AAASB_UJB-7LB-4XB-vRB-unAACWAACAB-xlAAF6B-3ZB-2bB-1pAAHeAAEuAACoAAB6B-6lAAF6AABEB_DhB_AXB-_nAACwAACAB_ClAAAiAABEB_TXB_SnB_RbB_QdB_PrB_OZB_NpB_MlAACGAAAuAAE6AAB6AACCAAB8AAFQAACAAAFSB_gRB_ZLB_YlAAF6AAA-B_fhB_eXB_dlAAAiAAA-AABSAAAgAAASCA3PCAMJB_3fB_mLAAC2B_2RB_vTB_qlAAA-B_sXAABSB_uZAABgAAAeB_xlAAA-B_znAAF2B_1hAAFcAAGAAAB0B__TB_6LAAC2B_-RB_9ZAABgAAB6AAB0CABLAAC2CALZCAKhCAFlAAAiCAJXCAInAACwAACAAABEAAC6AAB6CA2TCAnfCAehCARLAAC2CATXAAAoCAdZCAWlAAAiCAYbAADoCAcRCAbnAADQAAF-AAB0AAAeCAmZCAhlAACqCAjnAADQCAlLAAC2AAGAAAB6CA1RCAqLAAC2CA0hCAzZCAulAAAiCAynCAxXAACwAAGSAADyAAB6AAAgAAB0AAAQCBxJCBwRCBvXCBILCBDfCA-TAAEiCBAlAAGWCBCZAAEcAAAICBFTAAEiCBHZAAEcAAB6CBghCBRfCBMTAAAoCBOlAAAiCBQZAAGGAAAICBVTCBUZAABgAAB6CBXlAAAiCBfZCBebCBddCBcnAACwAACAAABkAAAcAAAICBoTCBnlCBkfAABECBmZAABgAAB6AAAuCBufCBtlCBsbAABiAAAcAAAuAAC6AAAYAAAKCCNTCCAfCB_XCB-RCB3hAAAoCB5lAABECB9LCB8ZAAEcAAAIAAAuAAAKAAAYCCMRCCLXCCKlCCFhAAAiCCJLCCIZAAEcAAB6AAAgAAA-AAAYAAAKAAAQCIQVCF5NCEUfCDBJCCUTAAAQCCgPCCXLAAC2CCZlAAA-CCfnCCcXAAAYCCeZAADkAADEAACuCCqLCCjlAAGWCCpnCCmXAADCCCoZAADkAADEAACuCCyhCCtlAAAiCCxnCCwZAADkAADEAACuCDAlCC5RCC2ZAABuCC4XAAGSAAGYCC_nCC8XAAGSCC-ZAADkAAGYAAD6AAAuCDhTCDOLCDFhAAC6CDHlAAHMCDJXAADCCDNZCDMnAADQAACuAADECDalCDRXAABECDTZAACqCDVhAAAiCDZPCDYpAAEqAAG0AAGYCDgnCDdXAACOCDfZAADQAADEAACuCDzPCDkLAAC2CDuZCDtnCDoXAAAYCDqRAABuCDsbAAAcAAG4AAD6CDyhCDxlAAAiAADEAAHQCD3LCD2XAADCAABSCEBhCD6lAAAiCEAZCD_nCD-XAACwAABSAACuAABKCETZCESnCERrCEQbCEPlCEIRAABoCEOXCENdCEMpAACGAAE6AABUAABSAAAuAAAUAAD2AAD6AAHQCE6PCEpTCEYJAAAQCEaLAAC2CEohCEdlAAAiCEnnCEgXAAAYCEmZCEjRAABuCElbAAAcAABiAADEAACuAAAgCErLAAC2CE5ZCEuXAAAYCE4lCExhAAAiCEzRAABuCE3JCE2bAAAcAAHIAAAgAABEAAHSCFiJCE9TAAAQCFXXCFALAADCCFGhCFFZCFEnAACwAAD6AAHSCFWlCFVZCFKRAABuCFUbCFTdCFSnCFRrCFQpAACGAAE6AAD2AAD6AAFOAAFQAAHSAAAuCFhZCFglCFbhAAAiCFfLCFeRAABuAAHUAAFSAABEAAHSCFwTCFvRCFqLCFnXAADCCFpZAABuAAFyCFuhCFtlAAAiAAA-AAAgAAF8CF4XCF3lCF0LAADCCF2hAAAiAAAgAAA-AABSCHNPCGoJCGLfCF-LAAC2CGAlAAA-CGKnCGHTCGEXAABSCGGRAAF2AAB0CGJhAAFcAAC4AACuCGbTCGOLAAC2CGanCGZhCGSlAAAiCGUXAABSCGYRCGXZAABgAADEAAB0AAC4AAD6CGnnCGeLAAC2CGmZCGlhCGiXAACwCGklAAAiAABEAAC4AAHSAAD6CHMfCG_TCG2hCGtLAAC2CGvlAAAiCG1nCGyXAAAoCG0ZAADQAADEAACuCG-nCG5XAACOCG7ZAADQCG9LAAC2AAC4AAD6CHBLAAC2CHLhCHKnCHJZCHGXAACwCHIlAAAiAAIeAAIOAAD6AAC4AAA6CHzfCHylCHfTCHSXAABECHeRCHZJCHWbAABiCHYZAABgAAAGCHbhAAAiCHdZAACqAAAGAAAKCHnJCHmRCHjLAAGWCHlhAAAiAAC4AAAKCHxRCHwXCHrhAAAiCHvLCHuZAAEcAAIOAAC4AABSAAAKAABGCIPJCICTCIBRCH8LCH5XAAEiCH7ZAABgAAAGCIAhCH_lAAAiAABGAAC4AAAKCIOXCINRCIMlCIHhAAAiCILLCIKZAAEcAAHSAAC4AABGAAAKAABCAAA6CJ2fCJZXCIYTCIVlAABECIXnAACOAACuCJCJCIdPCIcnAABmAAD6CI5lCImRCIhLAAGWCIjhAAAiCIlbAABiAAAsCI4NCIpLAAGWCIrhAAAiCI3nCI2bCI1rCI0ZCIzdCIypAACGAAE6AAB8AAB6AAD2AAAsAAD6AAAKCJBNCJAnCI9LAAFwCI_hAACwAAAuAACuAABGCJMPCJLZCJGLAAC2CJKhCJJnAACwAAD6AAD0AAB6CJYNCJXlCJWRCJRhAAAiCJVLCJUZAAEcAAB6AAD0AAASAABOAAAQCJnPCJmlCJdJAAA-CJlZCJgTAACqCJihAAAiCJkLAAC2AAD0AAAeAAAyCJ1NCJ0lCJzZCJsTAACqCJyJCJvLAAGWCJxhAAAiAAFUAABSAAAeAAAyAAAYCLGTCKpJCKAPCJ_ZCJ8lAABKCJ-XAABSAAAyAAB6CKiXCKXlCKELAAEiCKGhAAAiCKWNCKVZCKKRAABgCKUbCKTnCKSrCKRdCKQpAACGAAE6AAB8AAD2AAD6AAAsAAB6AAC4CKhZCKaLAAEiCKghCKfNCKenAACwAACuAABGAAAuAAB6CKoNCKnZCKmRAABgAAE-AAAeAAAYCK3PCK2ZCK1nCKuLAAC2CK0hCKxlAAAiCKzXAACwAAAyAAAgAAD6AAB6CLFNCLEXCLDlCLCRCK9hAAAiCLBLCLAZAAEcAAB6AAAgAAF8AAA-AAAkAAA6AAA2CTRVCPcjCNVNCMIPCLlfCLOJAAA6CLQTAAA2CLahCLTLAAC4CLZZCLWlAABGCLYRAABuAAEyAAEaCLclAABGCLgRCLfnAACWAADiCLkZCLjnAAFsAADiAABgCL3hCLoLAAC4CLwJCLrTAAAQCLtXAAAYCLvlAABGAABECLylAABGCL2RCL1nAACWAADYAAEyCL_TCL6JAAAQCL-RCL9nAACWAADiAAGgCMBlAABGCMHZCMERAABuCMGbAAAcAACQAAB2CMefCMLTAAA2CMNJAAA6CMZLCMQhAAC4CMUlCMTXAAAyAABSCMYZCMXRAABuAABwAABKCMdRCMcZAABuAAEaAAAaCM-JCMzhCMiTAAAQCMsXCMllAAAyCMnLAAC4CMrZCMqRAABuAAAaAAAMCMylCMvZAACeCMxLAAC4AAHOAABECM1TAAAQCM9ZCM4RAABuCM8LCM7lAACeAABwAAAaAADsCNKhCNJlCNCLAAC4CNIRCNFZAABuCNHXAAAyAAHOAAAaAAA-CNURCNRTCNQlCNPnAACWAADiAAA-CNTZAABuAADsAABsCOdJCOAPCNlfCNaTAAA2CNkRCNdlAAA-CNhhCNgLAAAgAAAECNjnAAF2AADiAAB0CNxTCNolAABOCNshCNrLAAD0AAAECNwRCNvnAAH2AADiAAB0CN5hCN4LCN1XAAFUCN3lAAAuAABEAAAECN_ZCN8lAACeCN-nAAFsAADiAADsCOcRCOPlCOKfCOFTAAA2COHZAACeCOJXAAAyAAAGCOMXAAAyCOOZAACeAAAGCObhCOaZCOTTAABgCOVfAAD-COZXCOYLAAD8AAAEAABEAAAIAABeAAAKCO5fCOgTAAA2CO4ZCO3LCOuPCOrhCOmXAAFUCOolAAAuCOqnAAFsAAIiCOtnAAFsAADiCO2XCO1RCOylAAAyCO0hAAD8AABeAAAKAABSAAAEAAIOCPbhCPKPCPJLCO-lAAAuCPETCPDRCPCnAAE8AADyAAB0CPIZCPHXAAFUAABEAACqAAAECPWTCPVRCPUlCPPXAAAyCPTnCPSZAACeAAAGAABmAAA-AAAKCPaZCPZnAAFsAADyAAIOAAA4CR-NCQnPCQmhCQDLCPwfCPjTAAC6CPlJAAAgCPvnCPoRAAE8CPqXAAAYCPuZCPtbAAAcAAG4AABgAAD6CP8TCPzJAAAQCP7nCP2RAAE8CP4XAAAYCP6pAAE6AAGmAAD6CP-lAAAuCQCZCQBXAAAYAABEAACqCQVJCQGTAAAQCQMfCQLnCQKRAAF2AAEyAAD6CQUZCQPXAAAYCQTnCQSRAABuAAEyAACOAAHSCQlfCQgTCQZXAAAYCQdZCQcnAADQAAD6CQfpAAEqAAG0CQkZCQjRAABuAAEyAAEaAAEMAAAqCRfLCRehCQ9fCQsTAAC6CQuJAAAgCQ2ZCQ1nCQyRAABuCQ0XAAC8AABSAAD6CQ8lCQ7RCQ6nAAGsAAD6AABgAABKCRLJCRATAAAQCRKZCRFXCREnAAC8AAD6CRJnCRIRAABuAAHUAACOAAHSCRVTCRUnCRTRCRQZAABuCRSlAAGsAAA-AAF8AAD6CRdlCRcRCRbXCRaZAABuAAHSAABSAAF8AAA-AAAqCR9hCRuJCRtRCRkZAABuCRslCRpfCRoXAAGSAAHOCRrTAAAQAAHSAAAMAAAaCR8fCR3TCR2lCRzXAABECR1ZAACqAAHOAAC-CR7ZCR6RAABuAAAaAAEaAAEMAAAqCTQLCTPhCSoPCSTfCSEJAAAgCSOTCSHlAAAuCSNnCSKXAACOCSMRAAE8AAB0AACuCSSRCSRnAAE8AAD6AAB0CSdTCScJCSXlAAAuCSbnCSaRAAE8AAB0AACuAAA6CSnJCSglAAAuCSmZCSlnCSkRAAE8AAB0AACuAACqAAA6CS6JCS5RCS4lCStfAAAgCSzTCSwXAAG8CSyZAABgAAAGCS3XCS2nAAGsAAD6AABCAABGAAAKCTOfCTFTCTElCTDRCTAXAABECTCnAAGsAAD6AAAKAABGCTNZCTMnCTLRCTKlAAGsAABGAAAKAAD6AAIOAAA6AAAqAAAECXfjCViNCUNhCTWLAAC4CT0PCTlJCTafAAA6CTgTCTfRCTeZAABgAAB6AAEyCTknCTjRAACWAAEyAACACTzTCTufCTpXAABCCTtZCTsRAAIqAAEyAAAeCTyRCTxnAACWAADYAAEyAAEKCUMRCUBJCT4fAAA6CT8TCT7ZAABgAAB6CUAZCT_nAACWAACAAAB6CULTCUGfCUFZAAIqAAB6CUKZCUJnAACWAADYAAB6AAEKAAAaCU9fCUmPCURJAAA6CUZTCUUXAABCCUYZCUXlAABGAAHAAAAeCUlnCUcRAACWCUkZCUjbCUiLCUhpAACkAAHWAAEKAAEwAABgAADiCUyRCUrTCUqZAAIqAAB6CUtJAAA6CUxLCUwnAACWAADiAAEKCU8LCU7XCU4TCU3lAABEAABwCU6JAAA6AAASAAE-AAAaCVhTCVOPCVJJCVClAABGCVInCVFRAACWCVHXAABSAAHAAADiCVNRCVMnAACWAADiAAGgCVYRCVTJCVSZAABgAAB6CVXLCVWnAACWAADiAAAgCVgLCVfJCVeXCVdlAAIeAABwAAE-AABsAAAaAAA8CXeLCWvhCWIPCVzJCVofAAAgCVuTCVtRCVsZAABgAAB6AAB0CVyRCVxnAAE8AACAAAB0CWHTCWCfCWBRCV4XAAFSCWAZCV7lAAAuCV9bAAFQCV_nAADQAAF-AAAeAAB0CWGRCWFnAAE8AADyAAB0AAAQCWaJCWZRCWMfAAAgCWQTCWPZAABgAAB6CWYXCWXZCWWdCWVpAAGwAAEqAABkAAB6AAAYAAAKCWuTCWjfCWiRCWhXCWgZAAGuAAB6AAAYAAAKCWtRCWsZCWrXCWqdCWppAAGwAAEmAABkAAAYAAB6AAAKAAAQCXPfCXAPCW3JCW2RCW1nAAF2AADiAAB0CW_ZCW-TCW7lAACqCW9nAADQAADiAAAQAAB6CXORCXNZCXGTCXFlAACqAABeCXMJCXLlCXKnAAGaAADiAABeAAAQAAB6AAAKCXdJCXcTCXXPCXWZCXVRAABgAAB0AAB6CXbRCXaZAABgAAB6AAAKAAA8AAA4AAAECZ_hCZULCYPPCX2fCXllAAAuCX1ZCX0nCXpTAADQCXrJAAAgCXtRAAE8CXzNCXybCXxrAAE4AAD2AACcAAAQAACuAAB6CYOTCX5lAAAuCYNZCYCJCYBnCX-RAABgCYAXAABSAAAyAACuCYMnCYFRAAE8CYLNCYKbCYJpAAE6AAGmAABiAAA6AACuAAB6AAA2CYzfCYqNCYhlCYYTCYVXAABECYXZAACqAAAeCYaJAAAgCYgRCYfXCYenAAGsAAD6AABSAAASCYpZCYonCYlTAADQCYnJAAAgAABOAACuAAB6CYyXCYxlCYuTAABECYwJAAAgAAAQAABGAAAYCZHJCZGTCY_XCY4lAAG8CY-ZCY9NCY8nAAImAACuAABGAAB6CZFNCZEZCZDRAABgAAE-AAAeAAAYAAA2CZTTCZSNCZRXCZQlCZPRCZOnAAGsAAD6AAF8AAA-AAAkAAA6AAA2CZ-NCZ9ZCZ0JCZpPCZiTCZblAABKCZhnCZefAADQCZgRAABgAAEyAACuCZofCZnnCZmRAAF2AAEyAAD6AAA2CZzRCZylCZtTAABgCZxfCZwnAAGaAAD6AAA2AAC-AAAaCZ8fCZ7TCZ4lAACqCZ6nAADQAACuAAEKAAEMAAB6AAAEAAAqC1uPCnvVCdYjCbJJCaQfCaHTAAA2CaJXAAAkCaLlAAA-CaPZCaOnAAFsAABYAAAACauTCaTlAABOCaVNAAAQCajhCaYLAAD0CacRCabnAAH2AABYCaeXAABSCaiZCahnAAFsAABYAAAACatBCaoRCannAAH2AABYCasnCarpAAFaAAByAABYAAAiCa8XCaxlAAAyCa3hCa0LAAFUCa2nAAH0AABYCa7BCa6nAAH0AABYAAAiCbIlCbDhCbALAAAuCbCZAACeAAAACbHBCbGZAACeAAAAAAAoAABECbpNCbMXAAAYCbUBCbPlAABGCbTZCbSnAAFsAABYAAAACbchCbXLAAC4CbbRCbaZAABuAAAAAAEyCbifCbhZCbgnAAFsAACwAAAACboTCbnRCbmnAACWAACwAAGgAAAoCcTBCcADCb1LCbuhAAAqCbwlAAC-Cb0ZCbznAAFsAABYAAACCb7XCb4lAAAyCb6nAAH0AABYCb_ZCb-nAAFsAAIQAAAACcKlCcDXAAAyCcJTCcGfAAA2CcIZAACeAAAAAAA0CcSfCcNTAAA2CcRZCcQnAAFsAABYAAACAACKCdBhCcmLCcXXAAFUCcZlAAAuCchTCccfAAA2CcgnCcfZAAFsAAAAAABYCclZCcknAAFsAABYAAAACc0fCcpTAAA2CczZCcyXCcxRCculAAAyCcwnAAFsAABYAAEyAAEiAAEaCdAlCc3XAAAyCc_TCc-RCc9nCc8ZAACeAAAAAADYAAEyAAEiAAGWCdLfCdKlCdFTAAA2CdHXAAAyCdJZAACeAAAAAAAiCdXlCdOXAAAyCdWTCdVRCdUnCdTZAACeAAAAAACwAAGgAAAoAAAiCk8DCghBCeGNCddLAAAECd1JCdofCdhTAAAQCdjlAAA-CdnnCdmZAADkAAACAABYCdqTAAAQCdsXAAAYCd0ZCdznCdwbAAAcCdyRAABuAAGIAACOAAAACd3XAAAYCeFZCd6RAABuCeCfCd_TCd-nAADQAAIQCeBbAAAcAAGICeEbAAAcAAGIAAAACfKLCelhCeYfCeLTAAA8CeTRCeOJAAAgCeQnAAE8CeSlAAAuAABYCeVJAAAgCeXbAAFYAAGICeeRCebZAAHkCedlAAAuAAACCeiTCehJAAEKAAA6CekbAAFYAAGICe9JCeoTAAEKCe0fCexRCesnAAF2CeuZAAHkCewlAAA-AAACCezpAAEmAAByCe6ZCe3RAAHkCe5bAAFYAAGICe8bAAFYAAFoCfHRCfAZAAHkCfGXCfFfCfEbAAFYAAFoAAA6AAAACfJbAAFYAAGICgCJCfffCfWTCfPlAAA-CfVnCfSXAABSCfUZAADQAAAAAABYCfcRCfZnAAF2CfblAAA-AABYCfepAAEmAAByCfrTCfoZCfjRAABgCfnnCfmhAAHoAAC4AACWCfqbAAAUAAFoCf5ZCfwnCfvhAAHoAAC4Cf4XCf3RCf2lCf1hAAHAAAC4AABYAACWAACOCgBXCgAlCf_RCf-hAAHAAAC4AAIqAAACAAAACggfCgHTCgGhAAA8AAC4CgZRCgQXCgPhCgMlAAHACgOnAAHYAABYAAC4CgYlCgXhCgWZCgVnAAHoAAIQAAAAAAC4AAIeCgfZCgenCgdhAAHoAAC4AACWAABgAAA6CjHhChoLChBfCgwTCgnJAAAgCgpXAAFSCgrbAAFQCgvZCgunAADQAAIQAAAACgyJAAAgCg8RCg1lAAAuCg7ZCg4NAABuCg6nAAE8AABYAAACChAbCg_pAAE6AAByAAGIChDlAAAuChXTChOJChHXAABSChNZChKRAABgChMpAAE6AAByAAAAChURChTNChSZAABuAAACAAA6ChWpAAE6AAByChnZChiRChhXChcNAAAYChepAAE6ChgnAAE8AABYAABEChmbChlpAAE6AAByAACoAAACCiINCh5JCh4RChtTAAAQChzfChwlAAA-ChyZAABuAAACCh1ZAABuCh3XAAAYAAAAAAEyCiHRCh8ZAABuCiCfCiBTCiAXAAAYAAAAAAEaCiGlCiFXAAAYAAAAAAACAAEyCioJCinRCiOfCiNlAAA-AAF6CiWTCiVlCiSZAABKCiUbAAAUAAFoAAF6CimZCilXCiklCijpCiibCihdCignCifrAACGAAH8AAIEAAH-AAIAAAHeAAF6AAH6AAICAAEyCjGfCizTCiylCitXAABECixRCiwZAACqAAAAAAEyAAF6CjFRCjElCjDXCjCpCjBZCjAbCi_dCi-nCi9rAACGAAH8AAIEAAEAAAEGAAEaAAHeAAEiAAF6AAEyAAA6CjjNCjSJCjLTAAAQCjPfCjOlAAA-AAAiCjRXAAAYAAAoCjaRCjVZAABuCjZlCjYXAAAYAAAAAAACCjifCjhpCjeTAAEqCjgbAAAcAAGIAAByAAGgCk7LCkETCj5JCj4lCjpfAAA-CjvRCjsZAABKCjuXAABSAAAACj3pCj2nCjzZAABKCj1XAABSAAAAAACWAAByAAAiCkDlCkCfCj9XAABECkBnCkAZAACqAAAAAACwAAA6AAAiCkafCkJJCkIpAAEmAADcCkZZCkYnCkXpCkWbCkVXCkUdCkTlCkSrAACGAADaAAAiAAISAAIUAAIWAADcAADiAAIYCk6ZCk5XCkqRCkpbCkodCknlCkmpCklnCkkrAACGAADaAADiAADcAAAiAADqAADoCk4bCk3pCk2nCk1JCk0dCkzlCkyrAACGAADaAAAiAADqAAA6AACWAAByAACQAAAoAADsAAC4CmINCmHlClifClBJAAA-ClHTClEXAAAYClGpAAEqAAD4ClJXAAAYClXLClMhAAAuClWnClVpClUZClRRAABuClTbAAAcAAGIAAAAAAD4AAD6ClhBClgZClfnClcRAABuClebAAAcAAGIAAD6AAAAAAEiCmETCllJAAAQCmDpCl2LClphAAAuClrXAAAYCl1nCl0ZClvRAABuClzBClybAAAcAAGIAAAqAAAAAAD6CmCBCl5XAAAYCmBnCmAZCl9RAABuCl_bAAAcAAGIAAAAAAD6AAEMAAD4CmGXAAAYAAHKAAAwCm6JCm5lCmMfAAA-CmUTCmTRCmQZAABKCmSXAABSAAAAAAB0Cm0BCmzXCmyRCmxpCmmLCmbhAAAuCmlZCmkbCmjdCminCmhrAACGAAD2AAD6AAIGAAIIAAHSCmwZCmvbCmudCmtnCmsrAACGAAD2AAD6AAIGAAIIAAHSAAD4AAB0AAHKCm4LCm3hAAAuAAAqAAAEAAAwCnufCnFTCnElCm_XAABECnDnCnCZAACqAAAAAAD6AAAwCnnBCnmXCnlRCnklCnjpCnYLCnNhAAAuCnXZCnWbCnVdCnUnCnTrAACGAAD2AAD6AAIKAAIMAAIOCniZCnhbCngdCnfnCnerAACGAAD2AAD6AAIKAAIMAAIOAAD4AAAwAAB0AAA0CntLCnshCnrlAAAuAAAwAAAqAAAEAAA6CxzDCrUBCppjCoMNCn1lAABGCoFfCn4JAAA6CoEnCn7XAAHsCoDZCn-LAAAECoARAACWCoCpAACkAAByAAAAAABYCoLnCoIpAACkCoKRAACWAAByAABYCo8JCoXfCoQlAAA-CoSpAAEmCoWnCoVRAAF2AAByAABYCopTComZCobRAABgCodlAABKColpCogLAAGcCoknCojbAAAUAAGIAABYAAByCoobAAAUAAFoCovlCosLAAC-CouhAAAqAAC6Co7ZCo6XCo3LCo0pAAGcCo2nAAGeAABYCo5hAAAqAAC6AABEAAACCpQLCo_lAAC-CpPZCpCpAAGcCpORCpNnCpMTCpHhAAAqCpJXAAGeCpLfAADQAAGSAAAQAABYAAByAAACCpcZCpbTCpYfCpVnAADQCpXlAACqAABYCpahAAAqAAAgAAAQCpoRCpnXCpmTCpjfCpilAABEAAACCplhAAAqAAAgAAAQAAAAAABuCqdlCqCfCptJAAA-CpzTCpwXAABECpyZAACqAAAACqBNCp2hAABeCp6XCp5LAAAEAAD0CqAnCp_pCp-LAAAEAAD0AAFWAAH0AAAQCqcTCqJJCqGXAABSCqIZAABKAAAACqbNCqMhAABeCqUpCqRZCqQLAAAEAAAgCqTLAAAEAAAgCqaRCqZXCqYLAAAEAAAgAAFWAAByAAA6AAA2CrTZCrSXCq_TCqiJAABSCqmfCqlnAACOAABYCqyRCqrLCqqNAAAEAAA6CqxNCqwhCqvnAABaAABYAAAgAAA6Cq-pCq9bCq8nCq7NCq4LAAAECq6hAABaAAAgAAA6AABYAABiAAByCrRfCrGJCrDpAAEmCrFnAABmAABYCrQNCrJLAAAECrPbCrOhCrNnAABaAABYAAD0AACcAAAQAAA2AAAyAAACCvMhCsTLCrYlAAAuCr2fCrbJAAAgCrlTCreXAAFSCrkjCrjZCrinAADQAABYAAAAAAAyCr1ZCropAAE6CrujCrtRCrsnAAE8AABYAAByCr0XCrzRCrynAAE8AABYAAByAAAyAAACCsSZCr5pAAE6CsJTCr-JCr9RAABgAAByCsIRCsDjCsCnAAE8AABYCsHXCsGnAAE8AABYAAAyAAByCsRXCsQRCsPjCsOnAAE8AABYAAA2AAByAABEAAACCt9NCs0JCszRCsifCsZlAAA-CsbjAAA6CshXCseTAABSCsgnAABmAABYAAAyCssTCslZAABgCspjCsoXAABSAAAACsrXAABSAAAACsyjCsvlAABGCsxnAACWAABYAAA2AAEyCtIjCtHRCtEfCs9TCs6XAABCCs8ZAAIqAAAACtDXCtAnAACWCtClAABGAABYAAEiCtGnAACWAADYAAEyCtofCtXTCtSXCtNlAABECtRZCtQnAACOAABYAAACCtWZCtVnAADQAAH0AAAACtnZCtmXCtlbCtkpCtjlCtidCthnCtgrAACGAAECAAEIAAEAAAGqAAEEAAEGAAEiAAEaCt8TCt7ZCt6XCt5RCt4lCt3pCt2bCt1dCt0nCtzrAACGAADUAADYAAEQAAEOAADWAAGWAAEyAAEgAAEYAAA2CujJCuiZCuDTCuCRAABgAAEyCuRfCuInCuHRAAF2AAEyCuQjCuPRCuOXCuNlAAA-AABYAADCAAEyAAIECuhjCugXCufbCuepCudlCucdCubnCuarAACGAADIAADGAADOAAHMAADKAADMAADCAAA2AADSCvDjCvCZCuvfCuuTCutXCuqlAABECusnAACOAABYAADCAAAQCvBTCvAnCu_RCu-pCu9XCu8bCu7dCu6lCu5rAACGAADUAAGWAADOAADMAADCAADWAAEyAADYAAAQAADSCvLfCvKTCvJXCvIlAABEAAF6AADCAAAQAAA6CwwjCvlfCvklCvRJAAA-CvbTCvUXAABECvWNAABGCvaLCvZZAACqAAAAAADCCvhLCvgpCvfNAABGAAAQAADcCvjNAABGAAAQAAAiCwRTCv6JCv5lCvwRCvrNAABGCvtZAABKCvvXAABSAAAACv4pCvzNAABGCv3LCv2ZAABKAABuAAEyAAByAAAiCwQLCv_NCv-pAACkAADcCwPZCwOpCwNlCwMXCwLbCwKdCwJnCwIrAACGAADaAADiAADgAADeAAC0AAAiAADcAADmAAAgCwnLCwmZCwlpCwkXCwjbCwYNAACkCwiJCwhlCwgdCwfnCwerAACGAADaAADiAADqAAAiAAAQAADoAAAoAADcAADsCwvJCwuNCwtXCwslAABGAAAiAAAoAAC6AAAgCxeLCxdZCxcXCxJTCw2JAABSCw6fCw5lAABEAAAiCxIRCxHbCxGdCxFlCxEpCxDnCxCrAACGAADaAADiAADcAAAiAAEUAAESAAGgCxbfCxOJCxNpAAEmAADcCxabCxZpCxYnCxXdCxWlCxVrAACGAADaAAAiAAEUAADiAADcAAESAAA2AACyAAEWCxyNCxpJCxoXCxnlCxkfAAA-CxmTAABSAAA2AAAiAACyCxxfCxwTCxvXCxulAABEAAAiAACyAAD0AAAgAAC4C0BjCyYNCyHfCyGXCx5TAABCCx7JAAA6CyBRCx-lAABGCyAnAACWAABYCyFbCyEpAACkAAByAABAAABICyVTCyKlAABGCyUZCyTnCyORAACWCySbCyRpAACkAAByAABAAABYAAACCyXlAABGAACICzOJCzNRCyifCydlAAA-CyhZCygnAAF2AABYAAACCymTCylZAABgAAB6CzGBCzFlCzEXCzDpCy4LCythAAAuCy3ZCy2bCy1dCy0nCyzrAACGAACCAACAAAB8AABAAAB6CzCZCzBbCzAdCy_nCy-rAACGAACCAACAAAB8AABAAAB6AACEAABIAACICzMhCzLLCzKlAAAuAACIAAAEAAA8AAB0C0ATCzXfCzWZCzTlAACqCzVnAADQAABYAAB6Cz5BCz4lCz3RCz2ZCz1pCzqLCzfhAAAuCzpXCzobCzndCzmnCzlrAACGAADuAADyAAB8AABAAABICz0XCzzbCzydCzxnCzwrAACGAADuAADyAAB8AABAAABIAADwAAB6AAB0AACKCz_hCz-LCz9lAAAuAACKAAAEAAA4AAAQC1tlC0qTC0pXC0GfAABEC0IJAABSC0kBC0jNC0ipC0hZC0YLC0PhAAAuC0XbC0WdC0VnC0UrAACGAAD2AAD6AAB8AABAC0gbC0fdC0enC0drAACGAAD2AAD6AAB8AABAAAB6AAD4AAA6C0oLC0nhAAAuAAAqAAEMAABIC1sfC0tJAAA-C1nBC1mXC1NRC1MZC0_LC00hAAAuC0-dC09bC08pC07nC06rAACGAAD2AAD6AAD4AABAAAB8C1LNC1KpC1JnC1IbC1HdC1GrAACGAAD2AAB8AABAAAD6AAD4AAAQAAB6C1lbC1kpC1jNC1iZC1bLC1UhAAAuC1adC1ZnC1YrAACGAAD2AAD6AAB8C1hnC1gdC1frAACGAAD2AAB8AAD6AABgAAAQAAByAABAAABIC1rLC1qhAAAuAAAqAAEKAAA2AAAwC_4DC7jBC40JC3LNC3KRC2RfC12hAAA4C2EZC15TAABgC17LAAAEC19VAABuC1_jAAA6C2DlC2CpAAGmAAE6AAAuC2QlC2PXC2ITAABEC2KjAAA6C2MLAAAEC2OpAAGmAAE6AAAAAAACC2lTC2UZAABgC2WLAAAEC2chC2blC2abAABQAAFoAAACC2klC2jXC2gjAAIeC2ibAAG4AAFoAAAAAAACC29ZC2oLAAAEC2uhC2rVAABuC2tjAAAqAAA2C28XC2xVAABuC27dC26rC25bC24nC23jAACWAAA2AAE0AAFQAAEkAAFKAAFSC3JlC3GhC3FXC3CVAAHAC3EjAAAqAAA2AAAAC3ILAAAEAAIaAAACAAAOC4JVC3yjC3PhAAAqC3hLC3gRC3bZC3UfAAD-C3WXAAEeC3YTAABgC3alAACeAABEC3fXC3elAAAyAAACAAAAAAAOC3xlC3wRC3pfC3mZAACeC3oXAAAyAAAAC3rXAAAyC3vTC3uZAABgAAAAAAFSAAAOAAAuC4IRC4HnC38hC33ZAAHoC37lC36XAAHAAAAAAAACC4GLC3_TAAEKC4DfC4ClAAGaAABGC4FXAAG-AABCAAC4AAFIAAAOC4jjC4iRC4hZC4OTAABgC4YfC4RLAAEMC4ThAAAqC4XnC4WpAAGmAAE6AAE0C4gXC4bhAAAqC4fLC4epAAGyAAEqAAC6AAAYAAFqAAAOC4zXC4yRC4xlC4sfC4pTAABEC4rpAAGmAACkC4wTC4vZAABgAAFqAAA2AABGAAAOAAAYC6EfC5PTC48XC45lAABEC47nAACOAABYC5CVC5BZC5AnAADQAAIQAAAAC5ONC5JjC5IRC5HZAAIqAAAAAAAOC5NlC5MZAACqAAAAAAAyAAAYC6DZC5mVC5lRC5kXC5ZjC5WnAAFsC5YlAAAyAABYC5bLAAEeC5hhC5enAAHYC5gNAABuAAFIC5jNAABuAAC4AABSAAAOC5yjC5xNC5wRC5rLAAAEC5thAAAqC5vnAACWAAE0AAAOAAAQC6CNC6BXC6ARC53LAAAEC5_hC5-dC59lC58bAABQAAAUAABOAABUAAD0AAAOAABSAAAQAAH4C7ITC7HnC6cVC6bpC6OjC6LXAAFWC6NZAAFsAAAAC6WhC6VlC6SXAAHAC6UZAAHoAAAAAAA-C6aLC6ZNAAAEAAA6AAAgAAEmC6yjC6hNC6gRAACWAAAOC6xRC6wrC6vZC6udC6nhAAAqC6tLC6sXC6rpAAGyAAEmAAAYAAAgAABkAAFqAAEkAAAOC7GNC7FpC7ElC7DZC64LAAAEC7ChC7BbC7AdC6_rC6-RAABQAAAOAAEkAAFKAAAmAAAgAAFuAAA-AAEmAAA6AAEoC7ilC7XVC7WXC7VRC7OjAAAyC7QhAAHAC7ULC7TNAAAEAAA6AAAgAAAOAABSC7hjC7gNC7fRC7chAAAqC7eLAAAEAAAgAAAOAAAQAAA2AAA-C_3LC-GhC8tJC8sRC8FNC7qfAAAgC7yTC7tZAABgC7xXC7wlAAG8AAACAAAAC8AZC75XC72VAABuC74jAAC4AAA2C7_nC78jAACWC7-VAABuAAA2AACOC8ElC8DnAAGsAADQAAACC8HfAAAgC8TTC8KZAABgC8SVC8NjAAD0C8RlC8QXAAG8AAAAAAACAAFqC8lXC8gVC8bjC8YZAAD8C8alAAAyAAACC8flC8enAAGsAAFIAABGC8kZC8jpAAGwAAEqAAFqC8rnC8qVC8plAAGsAABEAAAYAACOAAAOC9ffC9ETC83XC82RC8zZAAGuC81lAABEAAACAAAOC9DZC9AjC8_RC88NAAC4C8-VAAA2AAAYAAAOC9CnAADQAAIQAAAAC9eZC9dRC9QNC9JVAABuC9LjAAC4C9PXC9OpAAGwAAFaAABSC9cVC9VjC9UXAAD8AABSC9bnC9adC9ZlAAGsAABGAABUAAFIAAAQAAAOAAH4C93TC92nC91RC9ujC9pVC9mZAAFsC9olAAGsAAACC9rNAACWC9tlAAGsAAA-C9yVC9xlAAGsAAA-C90lAAGsAAA-AAAOAAEoC-FlC9-jC99nC98RAAGsAAAOAAEoC-EVC-DRC-CnAAGsAAEoAAAOAAA2AAA-C_EfC_DlC-kjC-PTC-MXAABEC-OZAACqAAAAC-ZJC-YRC-VVC-UnAAGaAADiC-XnAAGaAADiAAAOC-jRC-eVC-dXAAAyAABSC-iNC-hnAACWAADiAAAQAAAOC-6XC-nTAABEC-xJC-wRC-vNC-sVAAGSC-upAAGmAADcAAGiAAAOC-5NC-4RC-3VC-2ZAABuAAH4AAIgAAAOAAGiC_CVC_BNC_ARC-_ZAABuAAAAAAAOAAGiAACyAAAiC_2JC_ZTC_YRC_JZAABgC_XlC_SjC_RXC_OVAAAyC_QNAAIeAAFqAAAAC_WVC_VNAAAQAAGiAAEWAAACAAAOC_1XC_0lC_rjC_eVAAAyC_qpC_pbC_odC_nZC_mrC_lnAACGAADiAADaAADsAADqAADoAADcC_zNC_yRC_xZC_wVAABuAAA2AADsAAAOAAGiAAAiAAAoAAFcAAC2DA4VDANjDAMNDALRC_-ZAABuDAEJDADlDACXAAAyAAAAAAACDAKTDAHfAAA2DAJnAACWAAEoAAH4AAAOAAAWDA3NDAgfDAflDAeRDAXTDAUZAABuDAWXAABEAAAADAbJDAanAAGaAAD6DAdZAABuAAH4AAAOAAAwDA2JDAjTAAAQDAthDAsXDArlDAqRDApZAABuAAHSAAAOAAAwAAHKDA1BDA0LDAzZDAyRAABuAAAOAAHSAAGOAAAqAAFeAAAWDBajDBZNDBYRDBFTDBEZDA_fAAIqDBBJAABgDBDnAACWAAEoAAB6DBJfDBIJAAA6AACYDBXJDBQhDBPZDBOnAACWAACAAAB6DBWBDBVZDBUnAACWAACAAAB6AAA8AACYAAAOAAAWDB2NDB1ZDBufDBtnDBgTAADQDBsJDBrRDBmhDBllAAGaAAAwDBqBDBplAAGaAAAwAAAqAAAOAACYAAD6DB0JDBzTDByRAABgAAAOAAA2AAFeAAB6AAAW"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 9), (3, 5, 10), (3, 6, 8), (3, 6, 9), (3, 6, 10), (4, 5, 9), (4, 5, 10), (4, 6, 8), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03087
