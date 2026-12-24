module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel07499MaskWindow010

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1920, 1984, 1760, 1888, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 257, 258, 260, 272, 513, 514, 552, 560, 580, 584, 592, 1025, 1026, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[68, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [129], [40, 80, 528, 544, 1040, 1056], [257], [130], [514], [258], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12300, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532492, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572876, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨51, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨12394, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1052778, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572970, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532586, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543850, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨23564, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨543756, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540864, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨12377, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3225, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨816, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3472, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4009, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1289, ⟨[(0,7), (3,7), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨3242, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3744, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3276, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4614, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12810, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532998, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1055936, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2101440, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7360, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4406, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨2104332, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5132, ⟨[(2,7), (3,7), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102917, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨557061, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨594432, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨98352, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨589920, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨557136, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨4357, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨2689328, ⟨[(2,6), (4,6), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2656512, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨1085445, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1638410, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1118720, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1605690, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨565504, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨598320, ⟨[(2,6), (3,6), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨598528, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1085696, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1593, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1638457, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2106016, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1115648, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨8761, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨153612, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨137228, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102662, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨165424, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1082928, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨589830, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨565808, ⟨[(2,6), (3,6), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2656816, ⟨[(2,6), (4,6), (0,8), (1,8), (1,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1118214, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1605641, ⟨[(2,6), (3,6), (0,7), (3,7), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨771, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨557110, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨165120, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1082624, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨15509, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨275605, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100768, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3566592, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨115104, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327840, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196618, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162848, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297216, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨99594, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨106762, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114122, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98307, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨99072, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨163849, ⟨[(0,7), (3,7), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17056, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨275856, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330240, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨2720, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107017, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99849, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081353, ⟨[(0,7), (3,7), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4432, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨196716, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8812, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98405, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨133273, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12553, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1644, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1052937, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨205312, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1114220, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1706549, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (1,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨4704, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨532569, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572953, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨795840, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201228, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1966272, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1706176, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12602, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1122816, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1052986, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8714, ⟨[(1,7), (3,7), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17094, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162886, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327878, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2758, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115397, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130117, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295109, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101061, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20672, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332480, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨795797, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6336, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨795814, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333920, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨20646, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348166, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [130]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6310, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨315397, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨118949, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104613, ⟨[(0,7), (2,7), (1,8), (4,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨854, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨263372, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24780, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105548, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1372, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393420, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8540, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨594954, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5226, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1546, ⟨[(1,7), (3,7), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1118304, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨413708, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2494476, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨397724, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20880, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2101648, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨561408, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨1966998, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (0,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208992, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨341088, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (2,8), (1,10), (4,10)], [258]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨110697, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1065164, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145932, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081436, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16784, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295056, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133324, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163932, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2448, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130064, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨601248, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨176133, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1573722, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164618, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082122, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105497, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8457, ⟨[(0,7), (3,7), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393369, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145881, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328592, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197385, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2163600, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114889, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨275622, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨275648, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557155, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨565257, ⟨[(2,6), (3,6), (0,7), (3,7), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197468, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114972, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨426147, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166051, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1085539, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (2,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295945, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨101008, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115344, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535718, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨869, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨308304, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (2,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨565306, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨163898, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295994, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4451, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨2621632, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590597, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨16837, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328645, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2501, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2163653, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨568464, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3491, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263587, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107100, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98390, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1574149, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1706245, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨1966246, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨532741, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1085494, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨1085520, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨133385, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393386, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99932, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨329987, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨16803, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2467, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165462, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨659721, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨594179, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨197891, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨297558, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨533088, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨276128, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1053194, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1573737, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081402, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1115395, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨297520, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨198854, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328714, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨263621, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655372, ⟨[(2,7), (3,7), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨606368, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨596128, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨561667, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨3731, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25235, ⟨[(3,6), (4,6), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165379, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨330085, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2707, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17043, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4691, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨297475, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨1115493, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1967013, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (1,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4661, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1053241, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨115142, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100806, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102752, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1089792, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨557830, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨598073, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295840, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130848, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164716, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082220, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨198803, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589907, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1118291, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (2,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨458899, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297573, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨532816, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165477, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2162835, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327827, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨205142, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨295878, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533075, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (2,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨99692, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨106860, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨276115, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (0,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589877, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2130886, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1118261, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨594224, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨562185, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197936, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨1065225, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196665, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114169, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨154122, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨659978, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨330032, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨1338, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8506, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130083, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295075, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330070, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BgmHArlBATGRAELfAAiDAAHhAACgAAJTAACAAAPZAAMpAABgAAObAAC-AADaAAdPAAYLAATJAAAGAAXnAAWpAAB-AABWAABEAAcnAAbpAAB-AABWAABEAAhnAAgpAAB-AABWAABEADGFAAlZAABMAB1NAAonAABCABWPAArJAAAYABBTAAuLAAF4AAwhAACiAAyVAAAkAA0pAACyAA2XAAGMAA4bAAFQAA6jAACkAA8dAAGIAA-lAADsABArAADqAACOABVhABELAAC6ABGVAAAkABIpAACyABKXAAGMABMbAAFQABOjAACkABQdAAGIABSlAADsABUrAADqAACOAABEABmhABZTAACiABbLAAC6ABdVAAAkABlXABgbAAFQABijAACkABklAACYAAG-AAAqAB0TABpLAAF4ABrVAAAkABzXABuJAAAYABwjAACkABylAACYAACSAAHUAABEAB3nAABCACpPACQTAB7hAACiACPLAB-JAAAeACAVAAAkACCXAACsACEbAAFQACGdAACmACIjAACkACKlAAH8ACMpAACyACOrAAH-AACOAABIACohACVJACULAABGAADKACnLACYVAAAkACaXAACMACcpAACyACebAAFQACgdAACQACijAACkACklAACSACmrAACWAACOAADKAABEAC5hACsTAACiAC4LACvVAAAkAC3XACyjAACkAC0lAACYAC2bAAFQAADQAAA4AADKADFLADETAC9VAAAkADDXADAbAAFQADClAACYAADQAAA4AABEAABIADuZADJpAABgADLnAAEoADdPADWJADVhADQTAACiADSLAABGADUbAAC-AAAyAAB2ADchADZTAACiADbbAAC-AAAyAAB2ADthADgTAACiADmNADjLAAH0ADlbAAC-AAAyADsLADpjAACkADrbAAC-AAAyAAAmAAB2ADyhADxTAACiAAAuAD-PAD9TAD6LAD3JAAAeAD5pAACyAAB8AD8pAACyAAB8AAAuAEENAEDnAECpAAB-AAB8AAB2AEKLAEJTAEIpAACyAAB8AAAuAAAmAKrJAHaPAFHZAEQNAAC0AEyDAETLAAAGAEVTAACAAEphAEYFAABMAEajAACUAEcpAACeAEeVAAAkAEgbAAC-AEidAAEkAEkrAAEmAEmXAAFAAEolAAIUAACOAErbAAC-AEtXAAFAAExnAEwpAADCAADaAABIAE0FAABMAFGLAE9hAE4TAAAeAE6nAAIoAE8bAAC-AAAyAE_TAAAeAFBbAAC-AFDXAAFAAFFpAADCAADaAAAmAGphAFkDAFLLAAAGAFNTAACAAFjNAFQFAAAYAFSnAAIGAFUXAAFAAFWVAAAkAFYjAACUAFapAACeAFcbAAFQAFedAAE4AFglAAIUAFirAAISAACOAADKAF-LAFnTAAAeAF9FAFqNAAAYAFsnAAIiAFuXAAFAAFwjAAIwAFypAAIyAF0bAAFQAF2VAAAkAF4dAAE4AF6lAACSAF8rAACWAACOAAAuAGUFAGBNAAAYAGTTAGEbAAFQAGGXAAFAAGIpAAFcAGKjAAFYAGMVAAAkAGOdAAE4AGQlAAFWAGSrAAFaAACOAADKAGoTAGXXAAFAAGZbAAFQAGbpAAFcAGdjAAFYAGnNAGgdAAE4AGirAAFaAGkVAAAkAGmlAAFWAACOAAAmAAAuAHFTAGsLAAAeAG4NAGvFAAAYAGxDAACAAG3nAG0bAADMAG2pAADOAAB8AAB2AG6DAACAAG8XAAFAAHEFAG_bAAFQAHDpAHCnAAAEAABIAAEcAAAmAHPNAHIFAAAYAHOnAHLbAADMAHNpAADOAABWAABEAHZLAHSDAAAGAHYpAHXnAHWFAAAEAAAuAABEAABWAADKAIaZAH1LAHeDAAAGAHgFAABMAHqhAHjTAAAeAHlnAAIoAHnNAAC0AHpbAAC-AAAyAHsNAAC0AHuTAAAeAHwbAAC-AH0nAHzjAAG0AADEAAAyAH3FAABMAIHTAH6DAACAAIEhAH9pAABWAH_bAAC-AIBnAABEAIDNAAC0AAAmAIGNAAC0AAAmAIThAIQDAILnAAG2AINNAAC0AIPbAAC-AAG8AISNAAC0AAAmAIVbAAC-AIZnAIYpAADCAADaAABeAJmNAIvLAImhAIfnAABIAIhTAAAeAIjDAAAGAIlFAAAYAAAuAIoTAAAeAIqbAAFQAIupAItnAADOAABEAABWAJNTAJChAIzDAACAAI1FAAAYAI3bAAFQAI5pAAFcAJBXAI8jAAFYAI-lAACqAJAVAAAkAAFeAAEAAJEFAAAYAJGDAACAAJMnAJJbAADMAJLpAADOAAB8AAB2AJfhAJQFAAAYAJeDAJTVAAAkAJdXAJWbAAFQAJYpAACeAJajAACUAJclAAGsAAG-AAAqAAAuAJlnAJibAADMAJkpAADOAABWAABEAKILAJ7hAJqTAAAeAJsDAAAGAJwnAJvFAAIiAAAuAJ6XAJ5dAJ0jAAGmAJ2pAAIuAJ4lAAI4AADUAAAWAAD2AJ9TAAAeAKHnAKEFAKBbAAACAKDpAAAEAABWAKGDAAAGAAAuAABEAKahAKZTAKMDAACAAKYFAKPnAAGGAKRpAAFcAKXXAKUjAAFYAKWlAACqAADUAAD2AAAmAADKAKqTAKpnAKmFAKfbAAACAKhVAAAkAKlXAKkjAAGmAAEsAAA4AKoDAACAAAAmAABIAADKAM9ZAKuFAABMALUDAKxTAACAALDhAK-LAK1NAAGCAK7PAK4VAAAkAK6nAAG2AABKAK9nAAG2AABKALAVAAAkALCpAACeAAB0ALTLALOPALHNAAGCALJbAAC-ALLVAAAkALNpAADCAABoALQbAAC-ALSpAADCAADaAABGAMghALtTALYpAABWALkPALfLALcNAADKALenAABEAABKALjNALinAABEAACCAAAmALmnAABEALsNALpbAAC-ALrLAADKAACCAABKAMNLAL6NAL1PALynAABIAL0bAAC-AAAyAL3bAAC-AL5nAABIAAAyAMEPAMDnAL-XAAHUAMAbAAC-AMClAACSAAG6AABKAMMnAMLXAMIjAAGmAMKVAAAkAAGyAADmAABKAMXPAMWNAMVnAMSVAAAkAMUjAAG0AAByAACCAAAmAMfnAMeXAMbjAAGmAMdVAAAkAAByAACsAACCAM8NAMxPAMwnAMlbAAC-AMnXAAD2AMtTAMqdAAAWAMsLAADKAABGAMvpAADCAADaAAB2AM7LAM0TAADKAM2bAAC-AM6nAM5pAADCAADaAAAyAABGAAGYAQXPAPQNAODFANeLANDTAAF4ANZhANGDAAAmANInAABIANKVAAAkANMXAAGMANOdAAGIANQrAACWANSjAAC2ANUbAAFQANWlAACSANYpAADGAACOANdnANcpAAAEAABWAABEAOChAN1TANiDAACAANknAAGGANmpAAFcANoXAAGMANqbAAFQANslAAGKANuVAAAkANwdAAGIANyjAAFYAN0rAAGOAACOAN7nAN4pAAAEAN6VAAAkAAB0AN9VAAAkAN_XAAGMAOBbAAFQAAB4AABGAOpDAOgLAOHTAACAAObhAOKnAABIAOMVAAAkAOOXAAGwAOQdAAGuAOSjAACUAOUbAAFQAOWlAACSAOYpAACeAOarAACWAACOAOfnAOepAAAMAABWAABEAOohAOjTAACAAOlVAAAkAOnpAACeAAB0AABGAPPTAPChAO_LAOunAABIAOwXAACsAOybAAFQAO0pAAFcAO2VAAAkAO4dAACmAO6jAAFYAO8lAACSAO-rAACWAACOAPBpAAFcAAGiAPOLAPNnAPGdAAAWAPIXAACsAPKbAAFQAPMpAAHCAAB8AAB2AABGAAAuAQOLAPvDAPUTAACAAPchAPXVAAAkAPbnAPapAABUAAGkAABKAPupAPtnAPgFAAAEAPiXAAGwAPslAPlVAAAkAPndAAGuAPpbAAFQAPrjAAGoAADEAACqAABEAABWAP9TAP0hAPzpAAFcAAGkAP8FAP7nAP4bAAACAP6pAAAEAAGkAABKAAGYAQHhAQGnAQFFAQCbAAACAQEpAAAEAAGkAAAuAABKAQNFAQMnAQLpAAAEAABWAABEAAAuAQWhAQVTAQSDAACAAQUpAAFcAAGkAADKAABGASPhARETAQbDAACAAQ_NAQuFAQfnAAGGAQhLAAF4AQjpAAFcAQljAAFYAQtlAQoVAAAkAQqXAACqAQsbAAFQAAGQAAE6AQwpAAFcAQ-LAQzbAAFQAQ1jAAFYAQ9lAQ4VAAAkAQ6XAACqAQ8nAABIAAGQAAE6AAGiARDnARCpAAFcAAGkAABKAR6NARnLARWDARJnAABIARLVAAAkARNFAAAmARTXARQjAACUARSlAAGsAAE6ARVbAAFQAAGQARmFARZnAABIARbpAADGARdjAAC2ARllARgVAAAkARiXAAHeARkbAAFQAAGQAAE6AAAuARvDARqVAAAkARuXARtjAACUAAByAAAqAR5FARybAAFQAR0VAAAkAR4XAR3jAAGmAAByAAAqAAAuASOnAR_DAR-pAABUAAGkASNFASCVAAAkASMXASFbAAACASLLASKlASJpAAAEAAGkAAE6AADKAAA4AAAuAABKASrTAScNASbLASUFAAF4ASWDAACAASanASZpAAHCAAB8AAB2AABGASqnASnFASgbAAACASiVAAAkASmlASlpAAAEAAGkAAE6ASpDAACAAAGYAABKATFLAS2NAS1nAS0pASxFAAAEASzDAAAMAAAuAABWAABEATEnAS7FAS6pAAAEAABWATDDATCXATBpATAdAAIuAADwAABWAAD2AAAuAABEAABGAhsfAZVJAVILATLDAAAGAUHFATONAAAYATQnAABCATuPATnTATUhAABGATWZAAHsATYVAABiATarAAFCATcXAACsATejAACkATgbAABqATidAACmATklAAE6ATmpAACyAACOATphAABGATtZATsbAAAAAABeAABEAT6ZATxTAAHsATzjAACkAT1pAABSAT3hAABGAT5bAAAAAABeAT8hAABGAUGTAT_VAABiAUFXAUClAAHIAUEbAABqAADQAAA4AABEAUJhAABGAU5TAUiPAUhnAUONAABKAUQVAABiAUSbAABqAUUpAAB-AUWXAACsAUYlAAE6AUadAACmAUgZAUdjAACkAUfrAAFCAACOAAB8AAB2AUmNAUlnAABKAAB2AU4nAU1ZAUqVAABiAUsbAABqAUupAAB-AUyXAUxlAAHIAADkAU0jAACkAAHKAU3pAAB-AAB8AAB2AVHnAU8pAAB-AVGZAU_NAABKAVDPAVCVAAIqAABoAVFVAAIqAABoAAAuAAB2AXWPAWXNAVMFAAAYAVOnAABKAVsDAVlTAVShAACgAVUZAAHkAVWVAAEaAVYXAAHgAVabAADeAVcjAACkAVepAACyAVgdAAHiAVilAAE6AVkrAAFCAACOAVnhAACgAVrZAVqbAAAaAABeAABEAWCZAVvbAAAaAWBTAWAhAVzXAAD2AV1pAABWAV3lAADyAV5dAADwAV7rAAA2AV9VAACwAV_jAACkAACOAAB2AAAyAWWhAWVTAWGVAACwAWIbAACuAWKXAAFyAWMjAACkAWOpAACyAWQdAAF0AWSlAAE6AWUrAAFCAACOAAAuAAB2AW_hAWaDAACgAWyTAWxFAWeZAABAAWgnAABCAWiVAACwAWkbAACuAWmXAAFyAWojAACkAWqpAACyAWsdAAF0AWulAAE6AWwrAAFCAACOAAAmAW-FAW1nAABCAW9ZAW4jAACkAW6VAAA-AW8bAAAAAAG8AADKAAAmAXVnAXCFAABCAXOTAXNDAXGZAAHWAXIbAADeAXKVAAEaAXMlAAE6AAEuAAAmAXQpAAB-AXUZAXTVAAIqAABoAABWAABIAYINAXZFAAAYAXbnAABKAX3hAXwTAXfDAACgAXhbAACuAXjVAACwAXrZAXmpAABWAXqlAXpXAACqAAF2AAD4AXvlAXuXAACqAAEAAAD4AXyDAACgAX2ZAX1bAAAaAAAyAAAuAYDTAYCDAX7ZAAHkAX9VAAEaAYBXAYAlAAHmAACSAAHUAAB2AYHZAYGbAAAaAABeAABEAYwZAYZnAYMFAABCAYQTAYPDAAHWAAAmAYYDAYThAACgAYVpAAB-AYXVAAIqAABoAAAmAYvhAYgTAYdDAACgAYfFAABAAAAmAYsFAYjjAACkAYlpAABSAYnVAAA-AYrXAYqbAAAAAAG8AAAqAYuDAACgAAAmAABIAZEhAZDTAY0DAACgAY6nAY3bAABeAY5FAABCAAAmAY8VAACwAZCXAY_bAACuAZBlAACqAADQAAA4AADKAZUnAZTTAZIFAABCAZSDAZLVAAEaAZRXAZObAADeAZQlAAHmAACSAAA4AAAmAADKAABIAePZAauFAZ_hAZaTAABAAZsPAZfNAZeLAAC6AAAeAZhnAABCAZrLAZkDAACgAZmjAACkAZoVAAA-AZqbAAAAAAIOAAAeAZunAABCAZ-LAZxNAAC6AZzjAACkAZ1pAABSAZ3VAAA-AZ9XAZ8dAZ7lAAECAADUAAAWAAAgAAAeAaBnAABCAabPAaQNAaLLAaGDAAAmAaITAADKAaKbAAAAAABeAaNXAAD2AaPbAAAAAABcAaaLAaXDAaUTAAAuAaWbAAAAAABeAaZbAAAAAAIOAABIAapTAaiLAafNAADKAahbAAAAAAIOAaoXAaljAABuAanVAAA-AAIsAAFAAatLAasbAAAAAABeAAAeAcGDAbRTAayhAACgAbILAbBPAa2NAADKAa4VAAEaAa6bAAAwAa8jAACkAa-pAACyAbAnAAHWAAIOAbDNAADKAbFnAAHWAbHbAAAwAAIOAbKnAAHWAbOPAbNbAAAwAABcAbQbAAAwAABcAbThAACgAcFLAbqPAbbNAbYpAAAKAbaVAAEYAABoAbdjAACkAbpbAbmVAbhlAAFwAbjnAAFkAblXAAAoAACqAbopAACyAABoAADEAbwNAbtpAAAKAbvbAAAIAADaAb2nAbzpAAB-Ab1VAAIqAABoAcEbAcDXAcCdAcBrAcAlAb9VAAFwAb_pAACyAABoAAFWAAFaAAAWAAFAAABeAAAeAdMPAc3NAccnAcPhAcMLAABIAcOTAABEAAAeAcRVAAIqAcTpAAB-AcbTAcWLAADKAcYdAAAWAcajAACkAAIsAABoAc2hAcxTAcgLAADKAcipAABWAckVAACwAcmXAAD2AcobAACuAcqdAADwAcsjAACkAculAADyAcwrAAA2AACOAc1LAc0bAAEwAAAyAAAeAAB2AdLTAdAhAc_LAc8nAABEAc-bAACuAAIOAAAmAdKLAdJnAdEVAAIqAdGbAAFkAdIjAACkAAIWAAB2AAAmAAEIAdshAdjTAdQnAABEAdeNAdTpAABWAdVbAACuAdXVAACwAddXAdaLAADKAdclAACqAAD4AAAgAdgpAABWAdibAACuAAIOAdrNAdqLAdnnAABIAdpbAAEwAAAyAAAeAAEIAeOnAeFTAd4NAdxLAADKAdzVAAIqAd3XAd2jAACkAAIsAAAgAeEXAeDLAd8pAAB-Ad-VAAIqAeAbAAFkAeCjAACkAAIWAAAmAAFAAeNLAeMNAeJpAAB-AeLVAAIqAABoAAEIAAAeAAB2AgFPAgENAfDFAeUnAABCAeshAeXLAAC6AerTAeaDAACgAecVAACwAeebAACuAegXAADuAeipAACyAekjAACkAemdAADoAeolAADsAeqrAADqAACOAAAeAfCTAfBLAewDAAAmAeyVAADAAe0bAAC4Ae2XAACsAe4pAACyAe6jAACkAe8dAACmAe-lAADsAfArAADqAACOAAIoAABEAfnDAfcLAfHnAAFiAfJhAACgAfbTAfMVAAEaAfOjAACkAfQXAACsAfSbAADeAfUdAACmAfWlAAJAAfYpAACyAfarAAI-AACOAABEAfehAACgAfmnAflTAfiVAAEaAfkjAACkAAIsAAAeAAIoAf_hAf-TAf9LAfsnAABIAfuVAACwAfwbAACuAfyXAACsAf0dAACmAf2jAACkAf4lAACSAf6pAACyAf8rAACWAACOAAA6AAAuAgDnAgCpAAB-AAB8AAB2AAC0AgthAgsNAgJDAACgAgnTAgaFAgNnAABCAgPVAACwAgRbAACuAgZXAgULAAC6AgYdAgXlAACqAACoAAEkAAAgAgcbAACuAgeVAACwAgmLAglXAgkdAgjlAACqAACoAAEkAAAgAAA6AgrLAgqFAAC6AAAuAAAeAAC0AhjTAhiNAhTLAg4nAgzFAABCAg1DAAFiAg3pAAB-AAB8AhGDAg7VAAEaAhFXAg-FAAAmAhEdAhBbAADeAhDlAAHmAACoAAEkAAAgAhSFAhJVAADAAhRXAhQdAhNbAAC4AhPlAAIMAACoAAEkAAAgAAB2AhhnAhWFAABCAhgDAhZVAAEaAhfXAhcbAADeAhelAAHmAACSAAAgAAA6AAIoAAC0AhrLAhqNAhpnAhopAAB-AABWAABEAAC0AAAeAnKJAlBhAjCDAhxLAAAGAiFTAh4ZAh1bAAAwAh3pAABWAAH2AiAPAh_nAh8bAABeAh-pAABUAABgAAEoAiEnAiDpAABUAABgAAEoAijPAiSNAiJFAAAYAiLnAAIGAiRZAiOXAAD2AiQrAAA2AABQAAEoAiUjAACUAiWpAACeAiiVAihZAigbAibFAAAAAidlAAHMAifXAAAcAACYAAH2AABgAACEAitnAimpAABUAisZAipFAAB2AirVAAEWAACGAABgAjBZAjAbAixFAAAAAizNAAAaAi_XAi-dAi9rAi4jAACUAi8VAi7lAAHMAAH8AACEAAGEAAAWAACsAABaAAEoAjiLAjJnAjGpAABkAjIbAAH6AAH2AjhZAjQTAjNpAABWAjPbAABqAABaAjgFAjTNAAAYAjZPAjWjAAIwAjYVAAA-AACEAjbpAAImAjdjAAIwAjfVAAA-AACEAAH4AAEoAkUFAkDZAjyPAjnNAAAYAjpbAAAAAjvjAjsXAABuAjunAAHQAABaAjxVAAA-AACEAj4TAj1nAABEAj3bAAAAAABaAj6bAAAAAkCnAkBXAj-VAAA-AkAjAABuAACEAACsAABaAkLPAkKnAkHNAAAYAkJpAAAEAABgAAEoAkTnAkQTAkPpAAAEAABgAkSNAAAYAADKAAEoAkoTAkhpAkanAkZNAADOAAAmAkePAkdZAABWAAEoAkgZAABWAAEoAknbAkmZAklNAAAaAAAmAABgAAH2Ak2PAk1NAk0nAkzZAkuXAAD2AkwbAAAaAkypAADOAAH2AAAuAAH4AAAmAlANAk_nAk-ZAk7bAAAaAk9pAADOAAH2AAAuAAH4AAAmAnJTAlyLAlFDAAAGAlZFAlIZAAHsAlSPAlLNAAAYAlNbAABqAlRpAlQnAAAEAABaAABgAlUNAAAYAlYnAlXpAAAEAABgAAEoAllPAlkZAldNAADKAlfVAABiAlhbAABqAljpAAHuAACGAABwAlpNAloZAADKAABwAlxZAlwnAltVAABiAlvpAAHuAACGAAB2AABwAmgPAmLNAl2FAAAYAmCZAl5DAAHkAmBnAl8XAAD2Al-bAAAaAmApAADOAAH2AAB2AmKDAmJnAmGbAADMAmIpAADOAABgAAEoAABwAmfZAmWDAmPbAAAwAmRXAAHgAmVnAmUpAAHAAAH2AABIAmeFAmZVAAA-AmdjAmcnAAHQAABIAACEAAAmAAH0Am8ZAmrFAmonAmlbAAAAAmnpAAAEAAH2AmqbAAAAAABaAmzDAmubAAAwAmynAmxpAAHAAAH2AABaAm7NAm6nAm3bAAAaAm5pAADOAAH2AAB2AAAmAnINAnHnAnAFAAAYAnGDAnDbAADMAnFpAADOAABgAABwAAEoAAH0AACiApiPAorNAoCLAnrZAneFAnRDAAAmAnTXAAD2AnZhAnWbAAAAAnYpAADGAAH2AnbbAAAAAndTAADKAACiAngTAADKAnqhAnjnAABIAnpDAnmVAAEYAnopAAAKAACGAAH4AACiAoBnAn2FAnvhAABIAn1TAnybAAACAn0pAAAEAABgAACiAn4hAABIAoATAn_DAn8bAAAOAn-pAAAMAABgAABwAACiAAEoAoeZAoRFAoQTAoPhAoIDAAAuAoKXAAD2AoMbAAAAAoOpAABWAAH2AABGAAAeAodTAochAoVnAABEAobDAoYpAABWAoabAAAwAABaAACCAABGAAAeAoqnAojFAoipAAAEAABgAophAoopAonDAABUAAA6AABgAABGAAEoAphZApITAoxhAownAABEAABKAo7FAo6nAo1DAAAuAo3VAAA-Ao5jAAHQAACEAABKApHDApGLAo_bAAAwApFnApCVAAEaApEpAAHAAACGAABKAABGAAGYApghApfnApWFApNDAAB2ApVLApQXAAHUApSbAAAAApUlAACSAACYAAAeApeLApdDApaVAAEWApcpAABUAACGAAEIAAAeAABKAACiAAC0Aq8ZAqXTAp0hApnnAABEApzbApqDAAAwApyNAptFAAAAApvpAABWApxLAADKAACCAABKAABaAqWLAqFDAp4NAADKAqEnAp7FAAAuAp9VAAEaAqDXAqAbAAAwAqCpAAHAAACGAAAgAABKAqTFAqQnAqJVAAA-AqLbAAAAAqPXAqOjAABuAACEAAAgAqSNAADKAABKAqVNAADKAAGYAABGAq7hAq6LAqrNAqgDAqdpAAAKAqfVAAEYAACGAqoFAqnXAqkjAABuAqmVAAA-AACEAAFAAqqnAABIAAH4Aq5nAqyFAqvVAAA-AqxpAAAEAACGAq4DAq1VAAEWAq3pAABUAACGAAEIAABKAAAeAACiArQhArPNArCLArBnAABIAAEoArOTArHDArGpAACeAABgArNFArMnArLpAAAEAABgAAEoAAA6AAAeAAC0ArkLArjNAriTArhnAraFArXbAAACArZpAAAEAABgArgDArdbAAAOArfpAAAMAABgAABwAAEoAACiAAC0AABGBMNFA6oDAv7ZArqTAAAuAt4hAsfLAruNAAAmArwnAAB2AsGPAr3RAr0JAAA6Ar2fAABwAABKAsBfAr6JAABGAr8lAACSAr-XAAEAAsAbAAAAAAIOAsDVAAA-AsFjAACUAACEAsQJAsJRAAA6AsLfAABGAsNpAAB8AsPVAAA-AACGAsefAsTRAABwAsddAscXAsXjAABsAsZVAAASAsbbAAAAAAIOAAFAAAAWAABKAtHPAs0NAsjVAAA-AslpAAB8AsrRAsoJAAC0AsqfAABwAAB0AstjAACUAszfAswrAAA2AsyJAAGYAAAeAACEAs2nAAB2AtERAs5fAABwAtDJAs8dAAEkAs-VAAA-AtAjAACUAtCbAAAAAAG8AABKAtGbAAAAAAG8AtJnAAB2AtbfAtMRAABwAtaJAtPNAAGYAtZdAtYXAtTjAABsAtVVAAASAtXbAAAAAAG8AACsAAAWAAAeAtxJAtqRAtfNAAC0AtpdAtoXAtjjAABsAtlVAAASAtnbAAAAAAG8AACsAAAWAtwXAttVAAA-AtvjAABuAACEAACsAt3XAt0VAAA-At2jAABuAAByAACsAu0LAt7NAAAmAuNJAt-RAAA6AuMfAuBnAACCAuHPAuEVAAA-AuGpAAGiAABoAuJpAAGiAuLbAAAAAABeAACiAuVPAuQbAAAAAuUnAuTjAAHQAADEAABeAurnAugRAuZfAAEoAufXAucjAABuAuebAAAAAADEAAFyAuqXAujjAABuAulVAAA-AupfAuobAAAAAADEAACEAAFAAuzfAuwRAuvbAAAAAABeAuybAAAAAABeAABKAvePAvJNAvAJAu5RAAC0Au_fAu8pAAE2Au-bAAAAAADaAACiAvCXAAD2AvEbAAAAAvInAvHpAAAEAADaAABeAvdnAvWRAvNfAAEoAvVJAvQXAAFAAvSbAAAAAvUjAAHQAADEAABGAvcfAvZbAAAAAvbjAAHQAADEAACiAABIAvuRAvrnAvifAAEoAvqJAvlbAAAAAvpXAvojAABuAADEAACsAABGAvtbAAAAAABeAv6fAv5JAv2nAvzbAAAAAv1jAAHQAADEAv4bAAAAAABeAAAeAACiA1NNAy2hAxlPAwALAAAmAwwTAwZRAwEfAACiAwGJAAEIAwInAAB2AwKVAAEaAwMbAADeAwOXAADmAwQpAACeAwSjAACUAwUdAADgAwWlAADkAwYrAADiAACOAwbnAAB2AwvfAweJAAGYAwgVAAEaAwibAADeAwkXAADmAwmpAACeAwojAACUAwqdAADgAwslAADkAwurAADiAACOAAEoAwynAAB2AxIfAw1JAAGYAxHRAw4VAACaAw6XAAHyAw8bAACcAw-pAACeAxAjAACUAxCdAAHwAxElAADkAxGrAADiAACOAAAeAxkRAxbJAxMXAAFAAxObAAEUAxQlAADkAxSpAACeAxUVAAEQAxWdAAE4AxYjAACUAxarAADiAACOAxdjAACUAxjVAxglAADkAxiXAAAsAAHIAAByAAEoAxnLAAAmAyJTAx4RAxrfAACiAxtJAAEIAxvnAAB2AxxVAAEaAxzbAADeAx3XAx2lAACqAAE6AAGQAx6nAAB2AyIfAx9JAAGYAx_VAAEaAyHXAyCbAADeAyGdAyFlAACqAACoAAEkAAAgAAEoAybJAyMfAAGYAyYRAyPnAAB2AyRVAAEQAyXXAyUbAAEUAyWlAAJCAAG-AAAqAyanAAB2AAEoAy1RAyofAyfnAAB2AyhVAACaAynXAykbAACcAymlAACYAAG-AAAqAyqnAAB2Ay0XAyvVAyulAAHMAAE6AyzbAyyjAACUAAByAAB4AACsAAAeA0uTAy5LAAAmAz9PAzSnAy9bAAACAzLfAzARAAH4AzCJAABKAzEXAADmAzGdAAAWAzIjAAHQAzKVAAEaAAIsAzNpAAAEAzRRAzQJAAEIAABGAABgAzoRAzVJAAEIAznfAzYVAAEaAzabAADeAzcXAADmAzepAAFMAzgjAAFKAzidAADgAzklAAIYAzmrAAIkAACOAABGAz8fAz7JAzsVAAEaAzuXAADmAzwbAADeAzypAAE2Az0jAAE-Az2dAADgAz4lAAE6Az6rAAFCAACOAAIoAAEoA0NRA0KfA0BnAAH4A0DJAAEIA0FVAAEaA0JXA0IlAACYAACSAAHUA0MJAAEIAABGA0fJA0YfA0RnAABKA0TVAAEaA0XXA0WlAAG6AACSAAHUA0enA0bbAAACA0dpAAAEAABgAAEoA0tnA0sfA0jbAAACA0lVAAEaA0rXA0qdA0pjAAHQAAIsAAEkAAAgAABGAAIoA00PA0znA0ypAAAEAABWAABEA02LAAAmA1CJA1BnA06fAABKA1ARA09bAAACA0_pAAAEAABWAACiAABEA1MRA1LfA1KnA1HbAAACA1JpAAAEAABWAABEAABGAAAeA3BnA1QhAAB2A2sTA2BLA1mPA1ZfA1WJAACCA1YRAAH4AAC0A1bbAAACA1jRA1eJAAAeA1gVAAEaA1ipAAAEAAGkA1lpAAAEAABgA1yJA1pfAACCA1rbAAACA1tVAAEaA1vRAAAeA1xpAAAEAABgA2ARA11fAAH4A13bAAACA15VAAEaA1_lA1-XA19pAAAEAAGkAAA4AAE6AAC0A2DbAAACA2VPA2ORA2HfAAH4A2NJA2KVAAEaA2MjAAHQAAEsAABGA2UfA2TJA2SjAAHQAAEsAAC0AAH0A2fRA2YfAAH4A2aVAAEaA2elA2dpAAAEAAEcAACSA2rJA2qfA2jVAAEaA2plA2oXA2njAAHQAAEsAAA4AACSAAH0AAC0A3ALA2xPA2wpAAAEAABWA23JA20fAACCA22pAAAEAABWA2_RA28fA27pAAAEAABWA2-pAAAEAABWAAC0AADKA5NPA4ehA3zfA3cRA3HTAACiA3bLA3KJAABGA3MVAACaA3OlAACSA3QbAACcA3SXAACMA3UdAACQA3WjAACUA3YpAACeA3arAACWAACOAADKA3yJA3fLAABGA3xTA3iVAAEaA3kbAADeA3mXAAFyA3odAAF0A3qjAACUA3slAAE6A3upAACeA3wrAAFCAACOAADKAAC0A4dRA4cJA4JLA34TAAAeA36VAAI6A38lAACSA3-XAAFAA4AbAAI8A4CdAAE4A4EjAACUA4GpAACeA4IrAACWAACOA4bTA4MVAAEaA4ObAADeA4QXAAFAA4SdAAE4A4UjAACUA4WlAAFWA4YpAACeA4arAAFaAACOAADKAABKAAEoA5MTA5LLA42RA4jJAAAeA41fA4mVAAEaA4obAADeA4qlAAH8A4sXAACsA4udAACmA4wjAAFKA4ypAAFMA40rAAH-AACOAABKA5KfA5JJA46VAAEaA48lAAE6A4-bAADeA5AXAACsA5CdAACmA5EjAAF-A5GpAAHEA5IrAAFCAACOAAC0AAEoAABIAABEA6JhA54RA5ffA5STAACiA5eLA5VVAACaA5dXA5YJAABGA5abAACcA5clAACYAADQAAA4AADKA5rTA5qJA5jVAAEaA5pXA5mbAADeA5olAACqAADQAAA4AABKA53LA52JA5vVAAI6A51XA5ylAAI4A50bAAI8AADQAAA4AABKAADKA6IJA6HfA58LAABGA6GTA5_VAAEaA6FXA6CbAADeA6ElAACqAADQAAA4AADKAAEoAAC0A6nLA6mTA6ZJA6ORAAAeA6YfA6RVAAEaA6XXA6UlAAHIA6WbAADeAADQAAA4AAEoA6lRA6kfA6dVAAEaA6jXA6gbAADeA6ilAACYAADQAAA4AABKAAC0AABEAABIBDcPA_hNA7yZA6tXAAD2A7ZhA66LA6xTAADKA65RA60fAAH0A62nAABIA64lAACSAAHmAACAA7YJA69RAAC0A7RfA7QTA7BbAAAAA7DpAABWA7FjAADSA7HnAABEA7JVAAA-A7LdAADwA7NlAADyA7PrAAA2AACOAACAA7XTA7UbAAAAA7WpAABWAAH2AACAAAAGA7nRA7cJAAC0A7ebAAAAA7iTA7hLAADKAAAGA7mfA7lpAABgAADaAACgA7xfA7sJA7rlAAE6AAGsA7wTA7vLAADKAAAGAACAAACgA8wnA8TLA72hAABIA8QTA75bAAACA8PfA78JAABKA7-VAADAA8MRA8BjAAHQA8DpAAAEA8FrAAGEA8HdAAAWA8JXAACsA8LlAAH8AACOA8OjAAHQAAG4AACgA8SpAAAEAABWA8vJA8WfAABKA8sRA8ZbAAACA8bXAAFAA8dpAAAEA8rhA8gjAAHQA8iVAAEQA8qTA8ldAAAWA8nrAAFaA8plAAFWAACOAAHcAACgA8upAAAEAABgAAAGA-yRA-HTA9eLA9JfA82JAAAeA84hAACiA86VAADAA88bAAC4A8-XAACsA9ApAAICA9CjAAIAA9EdAACmA9GlAAH8A9IrAAH-AACOA9dhA9MJAAAeA9ObAAC4A9QVAADAA9SXAACsA9UpAADGA9WjAAC2A9YdAACmA9alAACSA9crAACWAACOAACgA-GJA9zfA9ihAACiA9kVAAEQA9mbAAEUA9oXAAFAA9qpAAE2A9sjAAE-A9udAAE4A9wlAAE6A9yrAAFCAACOA-FhA92VAAEQA94bAAEUA96XAAFAA98pAAFoA9-jAAFmA-AdAAE4A-ClAAFWA-ErAAFaAACOAACgAAAGA-xhA-wfA-dJA-MLAABGA-OVAAEQA-QbAAEUA-SXAAFAA-UpAAE2A-WjAAE-A-YdAAE4A-alAAE6A-crAAFCAACOA-vLA-gVAAIcA-ibAAIeA-kXAACMA-mpAADGA-ojAAC2A-qdAACQA-slAACSA-urAACWAACOAAAGAAHWAABEA_gfA_fhA_KLA_JTA-4JAABGA-6bAAC4A-8VAADAA--XAACsA_ApAADGA_CjAAC2A_EdAACmA_GlAACSA_IrAACWAACOAACAA_eJA_dTA_ObAAGWA_QVAAGqA_SXAAFyA_UpAAE2A_WjAAE-A_YdAAF0A_alAAE6A_crAAFCAACOAACAAAAGAAG2AAEoBBvZBBEhBAVTA_6LA_tRA_oJAAAeA_qfAACiA_snAABEAABKA_vnAABEA_xXAACsA_3fA_0JAABGA_2bAAAAAAIOA_5bAAAAAABaA_8nAABEBAUJBABRBAAfAACiAAFiBATfBAEXAAFyBAGbAAAABAIVAAA-BAKjAADSBAMdAAF0BAOlAAE6BAQpAABWBASrAAFCAACOAAFiAAAGBBDRBAwJBAhfBAaLAABGBAcnAAEoBAeVAAA-BAgbAAAAAAG8BAjXAAFABArnBAmLAAIoBAojAAHQBAqVAAA-AAHcBAvlBAuLAACSAAFiAAHmBA6nBAzfAAEoBA5LBA2XAAHUBA4lAACSAAHmAAAGBBCfBBBLBA-XAACMBBAbAAAAAAIaAAAGAABKAACABBWRBBVfBBSJBBJXAAFABBLnAAEoBBPTBBOLAAAeAABIBBRbAAAAAABeBBUnAAEoAAIGAACgBBufBBtTBBmLBBbVAAA-BBljBBeXAABuBBgnAAHQBBkJBBjlAAE6AAGsAAIGAAG4BBsnBBpVAAA-BBrjAAHQAAG4AABIAACAAACgBDBLBCoTBCHhBB-RBB1fAACiBB3JAAAeBB9nBB6bAAACBB8pAAAEAAGkAABKBCCfBCBJAABGAAC0BCGnBCFpAAAEAABgAAEoBCVRBCUfBCLJAAAeBCTnBCObAAACBCQXAACsBCSpAAAEAAIIAAIGAACgBCnfBCmJBClnBCaXAACsBCcbAAACBCiVBCfjAAByBChlAAE6AAGsBCkjAAHQAAG4AAG2AAC0AACgBC8hBC7JBC6RBCtfAABGBC5nBCwXAAFABCybAAACBC0dAAE4BC2jAAHQBC4lAACSAAHmAAHWAACAAAHkBDAnBC_pAAAEAABWAABEBDbJBDaRBDPfBDIhBDHTAACiAADKBDOnBDLbAAACBDNpAAAEAAEcAABIBDZhBDYTBDXnBDUbAAACBDWpAAAEAAFuAAFiAADKAACgAAGCAAAGBJELBF_JBEGNBDzhBDqTBDjfAABGBDlRAAAeBDnZAADKBDpnAABIAAEoBDyRBDtfAABGBDvZAAC0BDxnAABIAAHWAACABD9TBD8fBD3RAAAeBD5nAABKBD7ZAADKAAG2AACgBEFRBEEfBEBZAAC0BEDnAABKAABEAACgAACABFGZBEXnBEOhBELTAABEBENRAAIoAACABEWfBERRAAEoBETVAAA-BEVjAAHQAAG4AACgBEzTBEkhBEbjAADSBEdpAABWBEfRAAAeBEhfAABGBEjVAAA-AACEBEmVAAA-BEoRAAAeBEyfBExjBEsXAABuBEwlBEvdAAEeAAAWAAGsAAG4AACgBFDhBFCRBE3VAAA-BE5fAABGBFBjBE8XAABuBFAlBE_dAAEeAAAWAAHmAAHcAACABFFbAAAAAABeBFynBFfTBFafBFLbAAACBFZXBFORAAAeBFUVBFRpAAAEBFTdAAAUAADwBFWhAABGBFYjAAHQAAG4AAD2BFcRAAAeBFepAAAEAABgBFvhBFuRBFtXBFkfAABGBFmbAAACBFqVBFpdAAAUAADwBFsjAAHQAAHcAAD2AACABFxpAAAEAABWBF6TBF1RAAAeBF5fBF4hAABGAAG2AAEoBF-hBF9fAABGAAHWAABEBHRZBG4hBGTTBGENAADKBGGnAABEBGSfBGJRAACiBGRXBGMjAABuBGOVAAA-BGQbAAAAAAIOAAFAAABKBG3XBGeNBGXjAABuBGdRBGafAAH0BGcVAAA-AAHcAACABGqnBGpdBGijAABsBGkVAAASBGofBGnRAAEoAACAAAHcAAHiBG2dBGtjAABsBG1fBG0RBGxVAAASBGzbAAAAAAIaAACAAABKAAAWAAHgBHGTBG7NAADKBHFnBG-jAAHQBHCRBHBfAAEoAACgBHEVAAA-AAG4AAIGBHQXBHPRBHOfBHLnAAEoBHNbAAAAAABeAACgAACAAAHgBIpNBIEhBHxTBHiRBHXfAACiBHZnAABIBHbbAAC4BHdVAADABHhXBHglAACqAAE6AAGQBHknAABIBHwfBHnVAADABHvXBHqbAAC4BHudBHtlAACqAACoAAEkAAAgAAEoBIDRBIAfBH1nAABIBH3VAAIcBH_XBH6bAAIeBH-dBH9lAACYAAIgAAHaAAHYBICnAABIAAHWAACABIeTBIRRBIQfBIJbAAC4BILjAAIABIPlBIOXAACYAAIEAAIKAACgBIdfBIcnBIVbAAACBIXVAADABIbXBIajAAHQAAG4AAAgAAG2AACgBIoRBInfBImnBIjbAAACBIlpAAAEAABWAABEAACgAACABJDRBI8nBI7TBI0hBIvfAACiBIxbAAACBIzpAAAEAAGkBI6fBI5XBI4pAAAEAAIIAAD2AACgAAHkBJCTBJBhBJAfAACiAABKAAIGAAHkAAC0BMMJBLBfBKINBJhRBJKZAAC0BJMnAABKBJYhBJPTAACiBJRVAAEQBJXXBJUbAAEUBJWlAACYAAG-AAAqBJgTBJbVAAEQBJfXBJelAACYAACSAAHUAABEBKHTBJ8hBJxZBJmpAABWBJojAADSBJqVAAA-BJsbAAAABJwXBJvlAACqAAGUAAGSBJznAABKBJ1VAAGqBJ7XBJ4bAAGWBJ6lAACqAAGUAAGSBJ-nAABKBKGZBKBVAAA-BKFXBKEjAABuAAG4AAGSAAG2AACABKuZBKXnBKMRAAEoBKWTBKPhAABEBKRVAAA-BKVXBKUjAABuAAG4AAGSAACABKthBKkTBKbRAACiBKjXBKejAABuBKgVAAA-BKilAACqAAGUAAGwBKsXBKrdBKoVAAASBKqbAAAAAAG8AAAWAACsAABIBK0hBKzTBKyRAACiAAGCAADKBLAnBK_RBK-TBK9XBK6bAAACBK8lAACYAACSAAD2AADKAAGCAABIBL5RBLeNBLdhBLQTBLHZAAC0BLJbAAEUBLLjAAFmBLPlBLOXAACqAAFsAAFqBLSZAAC0BLcnBLVbAAACBLXVAAEQBLbXBLajAAHQAAHcAAAqAAHWAACgBLsZBLrnBLijAAHQBLmTBLlhAABEAACgBLqXBLpVAAA-AAHcAACsAAFiBL4nBL3TBL2hBLxbAAACBL1XBL0lAACqAAJAAAD2AACgAADKAAFiBMLhBMKTBMFZBL-nAABEBMEXBMBjAABuBMDVAAA-AACEAAGwBMJnBMIpAAAEAABgAAEoAACAAACgAAAGBavDBSWhBNVTBM0ZBMTpAABWBMVnAABEBMnRBMkPBMdLBMaJAAAeBMcNAADKAAAYBMhJBMgfAACiAABCBMjfAACiAABCBMmfAACiAABCBMrPBMqbAAAwAAGgBMvNBMubAAAwAAGgBMzfBMybAAAwAAGgAABCBNURBM3fAACiBNDPBNALBM7JAAAeBM_nBM-NAABIAAAYAABCBNCpAACeAABSBNJNBNGbAADeBNIpAACeAABSBNTJBNMbAADeBNOVAAEaBNSlBNRXAACqAAA4AADsAAAYAABMBPJLBOkRBN5fBNaJAABGBN4NBNdZAAH0BNfnAABIBNhVAACaBNxPBNklAACSBNmbAACcBNoXAACMBNqdAACQBNsjAACUBNupAACeBNwrAACWAACOBNzbAACcBN3lBN2XAACYAACIAACKAAAYBOXJBOEZBN9NAAC0BOBPBOAnAAIoAABCBODnAAIoAABCBOOPBONnBOINAABIBOKVAAI6BOMpAABUAABSAABCBOSNBORnAABIAABCBOWnBOVpAABUAABSAABCBOjNBOgZBOdPBOcnAABIAABCBOfnAABIAABCBOinAABIAABCAAAYBOuNBOnnAABIBOtZBOqpAAAKBOsVAAEYAAGaAABMBO8PBOzfBOyJAABGAAAYBO7nBO6ZBO3VAAEWBO5pAABUAACGAABMAABCBPAfBO_JAABGAAAYBPIZBPHnBPEVAAEWBPGpAABUAACGAABCAABMBRdRBQgfBQDPBP0JBPdZBPQNAAC0BPSVAACaBPUpAABgBPWrAAEmBPYbAACcBPadAAEkBPcnAAEoAAG8BPfVAACaBPjnBPiNAABKAADKBPlbAACcBPzNBPoXAAFABPqdAAE4BPsjAACUBPulAAE6BPwpAACeBPyrAAFCAACOAADKBQCZBQBNBP4nAAEoBP6VAACaBP8pAABgBP-XAAD2BQAjAACUAADIAAAYAAHsBQFVAACaBQXZBQInAAEoBQUNBQLpAABgBQTXBQObAACcBQQJAAC0BQSlAACYAAD0AAAqBQWbAACcAAG8BQfNBQabAACcBQeXBQdlAACYAAG-AAAqAADKBRGJBQ1PBQuZBQlNAAC0BQtnBQoVAAEWBQqdAAEkBQsjAACUAAIQAABCBQ0NBQznBQypAABUAABSAABCAADKBQ7NBQ4ZAAC0BQ6pAACeAABSBRFZBREnBQ_VAAEWBRDXBRCjAACUAAIQAAAqAABCAADKBRcNBRRPBRQZBRPnBRMVAAEWBROpAABUAAB0AABCAAHsBRXVBRWnBRVZAAEWAAHsAABCBRbXBRapAACeAAB0AAAqAAAYBR7PBR6NBR5ZBRqnBRjVAAEWBRlpAABUBRpfBRoJAABKAAAeAACGBR4fBR3JBRupAACeBR2VBRxlAAE6BRzXAAA4BR1jAACUAAGcAAGaAAAeAABCAABMAAF4BSVNBSKfBSJJBSAnAABKBSCpAACeBSIVBSFjAACUBSHlAAHMAAHqAAGaAAAeBSUJBSNpAACeBSTZBSSnBSRVAAEWAACGAABCAABMAAAeAAF4BX0TBUvLBTeZBSbNAADKBSfRBSeJAAAeAAAYBS9PBSibAAAwBS2fBS1JBSmVAAEaBSopAAHABS0nBSrjAAF-BStXAACsBSvdAACmBSxlAAE6BSzrAAFCAACOAAGaAAAYBS8nBS5VAAEaBS7pAAHAAACGAABCBTTfBTSJBTNnBTCbAAAwBTEpAABYBTGjAAF-BTIVAAEaBTMXBTLlAAHIAAHOAAGMBTPVAAEaBTRpAAHAAAGaAAAYBTdnBTcJBTXVAAEaBTZbAAAwBTbpAAHAAACGAAAYAABCBUOfBUNRBTiJAAAeBUCPBTlVAAEaBTnbAADeBTplAAH8BUBNBT2nBTtrAAGEBTvpAAAMBTxdAAAWBTzXAACsBT1jAAFKAACOBT4XAACsBT6dAACmBT8jAAFKBT-pAAFMBUArAAH-AACOAAAYBUMNBUFbAADeBUHVAAEaBULlBUKXAACYAACIAACKAAAYAABMBUuRBUdPBUSJAAAeBUcNBUbnBUWbAAAOBUYdAAAWBUapAAAMAABSAABCAAAYBUrNBUgJAAAeBUibAADeBUkVAAEaBUqlBUpnBUopAAAMAABSAABCAACKBUtJAAAeAAAYAABMBWbZBVePBVJNBU6RBU1JAAC0BU5fBU4nAAEoAAIiAABGBVGnBU9VAAEaBVDfBVAJAABKBVCjAAI2AAIsBVFjAAI2AACEBVIbAAAwAAGgBVdJBVSRBVRfBVOpAABgBVQnAAEoAABIAAC6BVcfBVVbAAAwBVbnBVYVAAEaBVapAAHAAAHoAABIAAC6AAAYBWKfBVtRBVinAAEoBVkpAABgBVsNBVnbAAAwBVpVAAEaBVrJAAC0AAIiAABIBWDnBV6JBVxNAABKBVzVAAEaBV5lBV2bAAAwBV4pAAHAAAHoAACSBWCXBV9VAAEaBWBNBWAjAAI2AAIsAAAYAAFABWJNBWIJBWHbAAAwAAGgAAIiAABIBWanBWRRBWQJBWPNAAC0AAC6AABGBWZJBWYNBWVbAAAwBWXpAAHAAAH2AAC6AABGAABCBXbfBXaRBW5PBW2JBWzNBWinAABKBWkVAAEaBWmXAAFABWobAADeBWqdAAE4BWsjAAFKBWulAAE6BWwpAAFMBWyrAAFCAACOBW1pAAFMAAEcBW4pAAFMAAImBXPNBXGnBW9bAABaBW_VAAEaBXBJAABKBXFlBXEXAACYAACIAACKBXIVAAEaBXKbAADeBXOXBXNlAACYAACSAAFEBXZnBXSbAABaBXUVAAEaBXYXBXXlAACYAACSAAA4AABIAABMBXzRBXyNBXpPBXoJBXnnBXibAADeBXkdAAAWBXmpAAFIAABSAABCAABGBXxJBXwnBXtbAADeBXvpAAFIAABSAABCAABGAAC6AABMBZcLBYxRBYMfBX9JBX6pAAHEBX8bAAI8AADaBYFpBYENBYBZAAAKBYDnAAAMAABEAAAYBYLZBYKNBYJbAAAIAADaAAAYAABWBYwZBYfNBYQJAAC0BYYPBYXnBYUpAAAKBYWbAAAIAADaAABCBYabAAAIBYenBYdpAAAKAADaAABCBYvJBYoPBYjbAADYBYlVAAI6BYnpAADcAABoBYqbAADYBYunBYtpAADcAADaAABCAAAYAABABZbfBZEJBZDnBY2NAABKBY8PBY5pAABYBY7bAAF8AADaBZCZBY_pAABYBZBbAAF8AADaAABMAAGGBZQPBZPNBZOZBZNnBZKpAAAKBZMbAAAIAADaAAGGAABMAAAYBZaNBZZZBZUbAAAIBZYnBZXpAAAKAADaAABeAABMAAAYAACiBaCPBZ3ZBZuNBZnJBZiRAAC0BZmnBZlfAABKAACiAAGGBZtnBZsfBZrRAAEoAAAeAABGAAIiBZ2RBZ1fBZ0JBZznAAEoAABIAAAYAAC6AAF4BaBfBaARBZ_JBZ-nBZ9NAABKAADKAABEAAHsAABMAABABamfBafRBaSZBaHnAAEoBaRNBaKpAABgBaQbBaPXBaOJAAC0AAIiAACsAABeAABIBaeNBadnBaWbAABaBacpBabXBaarAABQAABmAACsAABWAABEAADKBalNBakJBajnAABKAAGGAAAeAAF4BauRBatNBasJBarZAAC0AABAAABGAAC6AACiBeFhBc8TBbjLBbKPBa_RBa2fAACiBa4JAAAeBa-NBa7ZAADKBa9nAABIAABCAAAYBbJZBbCNAADKBbEnAABEBbIfBbHJAABGAAAYAABCAABMBbUNBbNZAADKBbTRBbQfAACiBbSnAABIAABCAABMBbaRBbXfAACiBbZJAAAeAAAYBbiZBbdnAABEBbhfBbgJAABGAAAYAABCAABMBcTPBcSJBb3RBbofAACiBbsZBbrNAAC0AAAmBb2NBb1nBbwbAABeBbydAAAWBb0lAAFWAAECAABCAAAmBcNfBcMNBcLZBb8nAABEBb-pAABWBcAXAAD2BcClAADyBcEdAADwBcGrAAA2BcKbBcJjAADEAAGcAAGgAABMAAAmBcRZBcQnAABEAABCAABMAAAGBcjRBcWfAACiBciNBcbZBcaJAAC0AAAGBchlBcgJBcfXAACqAAEAAAAGAAJAAAAmBc7ZBc4fBc3NBc2JBcpnAABEBcrpAABWBc1VBc0XBczbBcwlAACqBcyjAADEAAGeAAGgAAGwAAGaAAAGAAAmBc6nAABEAABCAABMBdqLBdpRBdMfBdBJAABGBdHPBdGNBdFZAAH0AAAuAAAYBdLNBdKZAAH0AAAuAAAYBdYPBdXZBdSNBdRnAABIAABCBdWJBdVnAAIoAABCAAAYAAAuBdiNBddJBdcZAAC0AAAuBdhZBdgnAABIAABCAAAuBdoJBdnZBdmnAAIoAABCAAAuAAAYAACABd0PBdzNBdyZBdxJBdwRAAC0AACAAAAGAAAuAAAmBeERBd9fBd8NBd7JBd6ZAAC0AAAuAAAGAAAmBeDNBeCJBeBZAAC0AAAuAAAGAAAmAACABfTPBe2ZBebNBeQRBeLJAAC0BePfBeOnAAEoAAB2AACgBeanBeZTBeULAADKBeYfBeXJAABKAAAGAACgAACAAAB2Be1JBeiRBehfBegnAAEoAAB2AACgBe0fBezTBeyLBerVBeoXAAAqBeqlAAE6AAGsBexnBeuXAACsBewlAAE6AAGsAAB2AAAmAACAAACgAAAYBfSRBfRfBfQTBfJLBe8JAAAeBfInBfHNBfAbAABaBfCXAACsBfEdAAAWBfGlAAH8AAD-AAAYAAB2BfPJBfONBfNnAABKAAB2AAAmAAAGAAAuAACgAABMBgNNBgALBfzTBfeJBfdfBfaRAAAeBfcnAABKAAB2AACgBfwRBfvfBfiZAADKBfulBftnBfmbAABaBfoXAACYBfsVBfrjAACEAAIEAACIAAB2AAIUAACgBfyZAADKAABMBf_RBf-fBf5JBf4ZAAC0AAAuBf9ZBf8nAAEoAAB2AAAuAACgAACABgMJBgLfBgIRBgFZAAC0BgHnAABKAAB2BgKnAABKAAB2AACgAAAGBglLBgcTBgbJBgSRAAAeBgafBgZnBgYXBgXlAAHIAADkAAGMAAB2AACgAAAYBgkRBgjfBgiZBghnAAEoAAB2AAAuAACgAACAAAAmCVoBB1BFBmgDBjLhBh-PBhFNBguLAAAmBg4TBgxRAACABgzfAACgBg1ZAAAuBg3nAAB2AAEoBg6JAAAYBhERBg9fAACgBg_nAAB2BhBXAAGMBhDlAADkAAHIAAAeBhTLBhIJAAAGBhKfAACgBhORBhNnAAB2AABKBhSZBhRnAAB2AABKAAC0BhhTBhWRAACABhYfAACgBheJBhbZAAAuBhdnAAB2AAEoBhgZAAAuAAC0Bh3JBhmRBhlZAABMAADKBhofAACgBh2ZBhrlAAIUBhtnAAB2Bh1bBh0XBhxVAACIBhzjAAIEAACEAACYAABaAADKBh5fAACgBh9RBh8nAAB2AABKAAAeBicZBiBRAABMBiDfAACgBiFTAAAuBiNLBiIJAAAGBiKNAAAmBiMnAAB2AABKBibJBiQnAAB2BiSNAAAYBiabBiZXBiYdBiXlAAD-AAH8AAAWAACsAABaAAAeBi4NBifJAAAYBizRBiifAACgBikTAACABimLAAAmBiuVBipnAAB2BitXBislAAGsAAE6AACsBiyXBixlAAGsAAE6AAAqBi1fAACgBi3nAAB2AAEoBjERBi7nAAB2Bi9TAACABjDLBjAfAACgBjCJAAAGAABKAADKBjKJBjHfAACgBjJnAAB2AAEoAAC0BkVTBjoLBjfPBjQRAACABjYfBjTNAAAmBjVJAAAGBjXZAAAuAAC0BjaNAAAmBjcJAAAGBjeZAAAuAAC0BjhNAAAmBjjZAAAuBjlJAAAGBjnRAACAAAC0BjqRAACABkIfBj9PBj0NBjvJAAAYBjxZAAAuBjznAABCAAIoBj6JBj3ZAAAuBj5nAABCAABIBj8ZAAAuAAC0Bj_ZAAAuBkFNBkCJAAAYBkEnAABCAAIoBkHnAABCAABIBkUJBkPPBkMNAAAYBkOZAAAuAAH0BkRNAAAYBkTZAAAuAAH0AABGBlvLBlAPBkxRBkaZAABMBkefBkdnAABCAABEBkgNAAAmBkiJAAAGBkwnBkvpBkmVAAGaBkoXAAGwBkqbAAGgBkulBktjAAGeAADEAACqAABWAABEBk_fBk0NAAAmBk8ZBk3lAAJABk5JAAAGBk7XAAEAAACqBk-JAAAGAAC0AACiBlCJAAAGBleRBlJfBlGZAABMBlInAABCAABEBlLNAAAmBlNZAABMBldnBlcpBlbXBlalBlZdBlYrBlVbAAGgBlXjAAGcAADEAAA2AADwAADyAAD2AABWAABEBlufBlrZBliNAAAmBlknAABCBlqbBlpdBlolAAECAAFWAAAWAABeBltNAAAmAAC0AACiBmJPBmANBl7RBl0ZAABMBl6nBl3fAABCBl5JAAAYAABGAABEBl_fBl-JAAAYAAAeAACiBmIZBmDRAABMBmHfBmGnAABCAABIAACiAADKBmVRBmMZAABMBmUNBmTnBmQfAABCBmSJAAAYAABGAABEAADKBmffBmeJBmZNAAAYBmdZBmcnAABCAABIAADKAAAeAACiBu6hBpdTBn2LBnRPBmufBmnRAACiBmpNAAC6BmrJAABGBmtZAABAAAC0Bm2RBmxNAAF4BmzJAAAeBm1nAAGGAABKBnEZBm5NAADKBm7nAABEBnDbBm-pAABWBnAXAACsBnCrAABmAABQAABaBnQnBnHNAABIBnPpBnKbAABeBnMXAACsBnOJAAIiAAC0AABgAAEoBndZBnUfAABABnWRAABMBnYJAAHsBnanAABEBncNAADKAABKBnnNBngRAAF4BnifAAC6BnkJAAAYBnmnAABIAAEoBnvJBnqnAAIiBnsfAABGBnuRAAAeAAEoBn1RBnynAAGGBn0fAACiAABKAAC0BoiRBn5fAACiBoRJBoGPBn9NAAAYBn_ZAABMBoFbBoCnAABeBoEpAADaAAAKAAAIBoINAAAYBoKZAABMBoMnAAGGBoQpBoPbAADaAAAIAAAKBoTnAAGGBohNBocPBoXZAABMBobpBoabAADaAAF8AABYBogpBofbAADaAAF8AABYAABKBpIfBolZAABABo3NBooJAAAYBowPBovbBosnAABCBoupAADaAADcAADYBo2bBo1VBo0pAABoAADcAAI6AADYBpHJBpAPBo_bBo8nAABCBo-pAADaAAAKAAAIBpCnAABCBpGpBpFbAADaAAAIAAAKAAC0BpYJBpRpBpMZAABWBpONAAAYBpQbAADaAAAIBpTNAAAYBpXZBpWnAABEAAAMAAAKBpcpBpbbAADaAAI8AAHEBsjLBq4ZBp5fBpiRAABMBpkNAAC6BpuPBpnJAABGBppnAABCBptbBpspAABSAAFIAADeBpwJAABGBpynAABCBp4bBp3dBp2pAABSAAFIAAAWAADeBp7RAABMBqdPBqINBp_nAABIBqHbBqGVBqDXAAA4BqFlAACSAACYAAEaAABaBqSnBqRVBqQbBqNXAAFEBqPlAACSAACYAADeAAEaBqcbBqbVBqaJBqXlAACKBqZXAACIAACYAABKAAEaAABaBqhJBqgpAAImAAFMBqlNBqkpAAEcAAFMBq3nBq2VBq1XBq0bBqzdBqyjBqxlBqwpBqvrAACOAAFCAAFMAAE6AAFKAAE4AADeAAFAAAEaAABKBr2PBrLfBq8nAABCBrGRBq_JAABGBrBNAAC6BrFbBrEpAAH2AAHAAAAwBrIJAABGBrKNAAC6AAC0BrpRBrUnBrPNAABIBrRJAAIiBrTbAAGgAAAwBreJBrXXAAFABrdVBraNAAAYBrcjAAIsAAI2AAEaBroNBrnVBrilAACSBrmbBrlpAAHoAAHAAAAwAAEaAABKBr1nBr0pBrtNAABIBrzbBryVBrxJAAIiAAC0AAEaAAAwAABgAAEoBsMNBr5JAAAYBsFRBr8fAAC6BsEbBr_nAABIBsDVBsCpAAHoAAHAAAEaAAAwBsHfAAC6BsLpBsKnAABIAAEoAABgBscRBsRnBsQbAAGgAAAwBsbVBsWfBsVjAACEAAI2BsaJBsZjAAIsAAI2AABKAAEaBsiJBsffAABGBshnAAIiAAEoAAC0Bt1ZBtGfBsnRAABMBs5PBssNBsrJAAAYAAAeBs4JBs3bBs2VBsxlAACKBsznAABCBs1pAABSAAAMAAEaAADeAAAeBtFJBs8NAAAYBs-nAABCBtEbBtDdBtCpAABSAAAMAAAWAAAOAAAeBtIRAABMBt0JBtVPBtMNAAAYBtUbBtTVBtQlAACKBtSXAACIAACYAAEaAADeBtzVBtybBtxlBtaNAAAYBtmnBtlXBtkdBtjjBtipBthrAACOAAH-AAFMAAFKAACmAACsBtwrBtvpBtudBttXBtsjAACOAAFKAACsAAAWAAAMAAGEAAH8AADeAAEaAAAeBu5NBu2RBuZPBuEfBt7nAABCBt9JAAAYBuDVBuCbBuBpAACGAAHAAAAwAAEaBuGJAAAYBuMnBuLVBuKpAAGaAAHAAAEaBuYbBuXpBuWjBuVVBuSXAAGMBuUlAAHOAAHIAAEaAAF-AABYAAAwBu1bBuifBudnAABCBuhVBugpAACGAAHAAAEaBukJAAAYBu0VBuzpBuonAAGaBuyjBuxXBuwdBuvlBuurAACOAAFCAAE6AACmAACsAAF-AAHAAAEaAAAwBu4JAAAYAAAeAADKBz8TByJLBv2RBvZPBvANAAF4BvMfBvDJAAAeBvLpBvGZAABMBvInAABCBvKVAACGAAEWAACeBvOJAAAeBvYnBvXpBvSVAAGaBvWjBvVlAAHqAAHMAACUAACeAABKBvbNAAF4BvdZAABMBvtnBvgfAABCBviJAAAeBvspBvlVAAGaBvrlBvqXBvpjAAGcAACUAAA4AAE6AACeBv1VBv0pBvxfAACGBvzJAAAeAABKAABUAAEWBw0fBwPJBv6NAAAYBwGPBwBVBv-XAAAqBwApAAB0AACeBwDnAABCBwFZAAHsAAEWBwIZAAHsBwKnAABCBwOVBwNpAAB0AABUAAEWBwhPBwcNBwTZAADKBwVnAABCBwbVBwYXAAAqBwajAAIQAACUAAEWBwgZBwfpAABSAACeAAC0BwpZBwkNAADKBwmnAABCBwopAABSAABUBwzNBwsnAABCBwyVBwxdBwwjAAIQAACUAAEkAAEWAAC0BxSPBxRVBxAZBw5NAADKBw_bBw8XAAAqBw-lAAG-AACYAACcBxQnBxFNBxEbAAG8AACcBxPpBxIXAAAqBxObBxNJBxMlAAD0AACYAAC0AACcAABgAAEoAACaBxiJBxVZAAHsBxXNAAAYBxhnBxgVBxfpBxeXBxdjAADIAACUAAD2AABgAACaAAEoBx6ZBx5VBx2nBx1bBxoNAADKBx0XBxzdBxyjBxxlBxwpBxvrAACOAAFCAACeAAE6AACUAAE4AAFAAACcBx4NAADKAABKAACaByINByHVByGpByFrByEbByDdByCnAAG8AAEoAAEkAACcAAEmAABgAACaAAC0ByvRBymNByZPByWfByPZAABMByRnAABCByVVByUpAACGAABUAAEWByYJAAAYAABGByjfBycnAABCByeZAABMByiVByhpAACGAABUAAEWBylJAAAYAABGByunBypZAABMBytpBysVAAGaAAEYAAAKAABIBzbfBy-JByzNAAAYBy3ZBy2nAABCAABIBy7PBy6nAABCAABIBy9nAABCAABIBzSZBzJPBzGNBzDnAABCBzFpAABSAABUBzInAABCAABIBzLnAABCBzRNBzQVBzPpAABSAABUAAI6AABIBzaNBzXPBzWnAABCAAIoBzZnAABCAAIoAAC0Bz7JBzeNAAAYBz6ZBz5nBz4VBzpPBzobBzllAACKBznXAACIAACYAACcBz3lBz2bBz1XBz0dBzzjBzypBzxrAACOAACWAACeAACUAACQAACMAACcAACSAACaAABIAAH0AABGB0eZBz_RAABMB0dfB0SPB0NNB0EJAAAYB0MbB0LVB0IlAADsB0KXAAA4AACqAAEaAADeB0RbB0QpAABSAACeAADeB0WLB0VpAABSAACeB0cJB0ZnAABCB0bNAAAYAABIAAAeAACiB1ApB0_nB0uRB0rPB0oNB0lfAABCB0nbAAGgAAAwB0qbAAGgAAAwB0tbAAGgAAAwB0yPB0xfAABCAACiB06LB03JB02fAABCAACiB05fAABCAACiB0-JB09NAAAYAADKAAAeAABEAABWCGnDB90PB4NLB1GJAAAGB2SfB1bRB1KhAACgB1MTAACAB1SZB1PnAAEoB1RpAABgAAAEB1anB1VXAAGwB1ZjB1YVAACEAAA-AABuAABEB13NB1qZB1fnAAFiB1hTAADKB1jhAACgB1pbB1mXAAD2B1olAAJAAACqAAACB1snAAFiB12jB1zTB1wXAACsB1yVAAHcAAA-B11hAACgAABEAAHQB15hAACgB2HTB2GZB19nAAHWB2FbB2EVB2BXAAAqB2DjAAHcAAHQAAEQAAACAAC0B2RZB2QbB2PjB2MlAAFqB2OXAAFsAACqAAFmAAEUAAC0B3MNB2nZB2ihB2XnAABIB2ZRAAGCB2bTAADKB2dXAAD2B2hbB2glAACSAACYAAACB2kTAADKB2mRAAGCAACiB2_nB2qhAABIB20TB2tXAACsB2vdAAAWB2zVB2ybAAG8AAAAAAASB2-RB23XAAGwB29jB28VB27lAAGUAACqAAA-AABuAACiB3LRB3CTAACAB3KhB3JVB3GXAAGSB3IjAAG4AABuAAA-AABEAAEoB30RB3PTAACAB3bhB3anB3TZAAG2B3ZVB3WXAAGSB3YjAAG4AABuAAA-AABKB3nZB3mnB3lVB3gXAAGSB3kbB3jlAAGUAACqAAGWAAGqAABKB3zpB3yjB3xVB3wbB3tXAAGSB3vlAAGUAACqAAAAAAA-AADSAABWB4MZB4LnB4AhB35TAABEB3_VB38XAAHUB3-lAACSAACYAAEQB4KTB4JVB4EXAAAqB4IbB4HlAAG-AACYAAEUAAEQAACiAABKAAC0B7TJB6CZB4rNB4SRAAC0B4anB4VTAAHkB4XhAAIGB4ZfAABKAACiB4cTAAHkB4khB4ffAACgB4hXAAD2B4jpAAIIAAAEB4qfB4pbB4opAAGkAAAEAAACAACiB5RhB44TB4vRAACAB4xfAACgB4znAABEB43bB42pAABWAAAEAAACB5GRB47fAACgB49nAAG2B5FbB5EVB5BXAAAgB5DjAAG4AAHQAADAAAACB5IfAACgB5QbB5PjB5MlAAIKB5OXAAIEAACYAAIAAAC4B5lTB5URAACAB5YfB5XnAAHWAABIB5knB5jVB5cXAAHYB5ibB5fdAAHaB5hlAAIgAACYAAIeAAIcAABIB51RB50nB5pfAAEoB5zVB5sXAAAgB5ybB5vdAAEkB5xlAACoAACqAAC4AADAAABIB6BfB6AnB5_bB5-VB57XAAGQB59lAAE6AACqAADAAAC4AABIAACiB6chB6PTB6GXAAHgB6IRAACAB6KfAACgB6OnB6NbAABeAAAAAAEoB6bNB6SnAAIGB6ajB6XRB6WVAAG4AAA-B6ZfAACgAAEoAAHQAADKB7CTB6fXAAHgB65NB6unB6jdAAAWB6tjB6mfAABKB6oRAACAB6sVB6rbAAIaAAAAAAASAABsB6wdAAHiB64jB63VB60fAAHcB62RAACAAAEoAAASAABsB7BjB68RAACAB7AfB6_VAAHcAAA-AAH0AABuB7SNB7RnB7GfAABKB7QRB7JXAAFAB7PjB7OVB7NbAAIOAAAAAAA-AABuAACiAABEAADKB9NNB8OZB7jnB7cTB7ZhAABEB7bfAAHWAABGB7iRB7ffAAEoB7hhAAG2AABGAAAeB73TB7ohB7npAABWAAAEB7qRAACAB7sXAAD2B72fB71bB7yVB7xjAAHcAAHQB70dAADwAAAUAAACAABGB79fB78RB77pAABgAAAEAAAeB8NbB8AXAAD2B8MRB8HVB8GhB8FjAAG4AAHQAABGB8LpB8KdAADwAAAUAAAEAAAeAAACB8-nB8jTB8UhB8TbAABeAAAAB8WRAACAB8iVB8hfB8ajAAHcB8gXB8dlAAHmB8fdAAAWAAEeAABuAABGAAA-B8zhB8yVB8xRB8ofAACgB8qjAAG4B8wXB8tlAAGsB8vdAAAWAAEeAABuAAAeAAA-B89jB88pB87RB86fB85VAACEAAA-AABGAAAeAABWAADSB9IhB9BfAACgB9HRB9GVB9FjAAG4AAHQAAA-AAEoB9MTB9LRAACAAAIoAABEB9hhB9YTB9RRAACAB9TfAACgB9XZB9WnAABEAABKAAC0B9afAACgB9gRB9fnB9eZAAG2AADKAABKAAAeB9rTB9kRAACAB9qfB9pZB9onAAHWAABIAAC0AABGB9zfB9yRB9xZB9wnAAEoAABIAADKAAAeAABGCBwNB_jZB-SLB95JAAAGB97RAAGCB-HfB9-hAACgB-ATAADKB-CnAAFiB-GbB-FpAAFuAAAEAAACB-PhB-KnAABIB-ObB-NpAAEcAAAEAAACB-RTAADKAACiB-sTB-ZhB-WnAABEB-YpAABWAAAEB-bJAAHkB-dRAACAB-rfB-gnAAHWB-qXB-pbB-odB-njB-mlAAHmAACSAAHQAAE4AAACAAFAAABGB_OhB_BRB-wfAACgB-yJAAC0B-0nAAG2B_AXB-_bB-6VB-5jAAG4AAHQB--jB-9lAAGsAAE6AAByAAACAACsB_DfAACgB_NJB_GnAAIGB_MbB_LXB_KpAAIIAAAEAACsAAACAAAeB_YRB_VfB_SnAAEoB_UpAABgAAAEB_XJAAC0AABGB_ifB_hJB_cnAABKB_gbB_fpAAGkAAAEAAACAAAeAACiCAPhB_-RB_nfAACgB_pTAACAB_xLB_snAABIB_wVB_vjAAG4AAHQAAA-B_9VB_0jAAG4B_8XB_7nB_4JAAIGB_6lAAGsAAE6AAHQAABuAAA-CAAfAACgCAEJCADnAAIGAAEoCAOXCANnCAKTCAJbAABeAAAACAMLAABIAAAeAAEoAAFACA_TCASRAACACAmJCAdnCAWfAABKCAYLAAAGCAcXCAbbAAIaAAAAAACMCAlfCAgLAAAGCAkXCAjlAAHmAACSAAHUAAEoCA2fCA1XCAunCArlAAHmCAtLAAFiAACSCA0LCAzjCAyVAAHcAAA-AAHQAAIoAAFACA-LCA9nCA8VCA7bAAG8AAAAAAA-AAEoAABGCBbLCBanCBDJAAAGCBXRCBGfAAFiCBWXCBVbCBUVCBTjCBSdCBRlCBQpCBPrAACOAAFCAABWAAE6AAF0AADSAAA-AAAAAAFyCBZfAAFiAACiAABECBpRCBonCBnXCBifCBhbAABaAAAACBmJCBlbAAIOAAAAAABGAACsAABECBvJCBufCBtnAABKAABEAACiAAAeCFgZCEjnCCiRCB1fAAEoCB3hAAG2CCNLCB6JAAAGCB8TAACACCMbCCLVCCKXCCJpCCIjCCHdCCGlCCFrAACOAAFCAAE6AAF0AAE-AAE2AAFyAAGqAAGWCCPTAACACChJCCgbCCfVCCeXCCdpCCcjCCbdCCalCCZrAACOAACWAACSAACmAAC2AADGAACsAADAAAC4AABGCDOTCClhAABECCnfAAHWCC7JCCqLAAAGCC6VCC5bCC4XCC3pCC2jCC1dCC0lCCzrAACOAACWAACSAACQAAC2AADGAACMAAIeAAIcCDNLCDMVCDLbCDKXCDJpCDIjCDHdCDGlCDFrAACOAAFCAAE6AAE4AAE-AAE2AAFAAAEUAAEQAABGCD4LCDRJAAAGCDlfCDUhAACgCDkVCDjbCDiXCDhpCDgjCDfdCDelCDdrAACOAAFaAAFWAAE4AAFmAAFoAAFAAAEUAAEQCD3hCD2VCD1bCD0XCDzpCDyjCDxdCDwlCDvrAACOAAFCAAE6AAE4AAE-AAE2AAFAAAEUAAEQAACiCEOfCD7hAACgCENJCEMbCELVCEKXCEJpCEIjCEHdCEGlCEFrAACOAACWAACSAACmAAC2AADGAACsAADAAAC4AAAeCEiJCEhhCEgVCEfbCEeXCEdpCEcjCEbdCEalCEZrAACOAAH-AAH8AACmAAIAAAICAACsAAC4AADAAACiAAAeCFBLCEmJAAAGCFAfCErRCEqpAABgAAAECE_bCE-XCE9pCEwhAACgCE8jCE7VCE0TAAHcCE6dCE5rCE4lAACOAAFWAAFaAAAWAAEQAAHQAAAEAAFAAAACAABKCFfhCFGTCFFpAABWAAAECFebCFJfAACgCFdJCFcVCFPRCFOjAAG4AAHQCFbjCFapCFZrCFYdCFXXCFWlAACOAAH8AACsAAAWAAGEAAAEAAHQAADAAABKAAACAABICGmXCF7hCFuRCFlfAACgCFrJCFoTAACACFqLAAAGAADKCFtlAAGsAAE6CF6JCF5bCF2TCFzfAACgCF1pAADaAABgCF4LAAAGAADKAAAAAAC0CGbLCF-JAAAGCGaRCGHfCGCTAACACGGbCGFpAAH2AABWAAAACGJTAACACGZbCGYpCGXjCGWnCGVVCGUdCGTlCGSrAACOAAA2AADyAADwAAA-AABEAADSAABWAAAAAAC0CGlTCGeRAACACGkfCGjnCGilAAHmAACSAABIAAH0AADKAAD2CRVZCMENCKRnCIGPCHLhCGuLAABICGwTAABECG-JCGzRAAC0CG1fAABKCG9VCG4XAAA4CG8bCG7lAADQAACYAADeAAEaCHKRCHBfAAEoCHJVCHEXAAA4CHIlCHHbAADQAADeAAHIAAEaAAAeCHdRCHOJAAC0CHQfAAEoCHcLCHTTAADKCHbVCHWXAAA4CHabCHZlAADQAACqAADeAAEaAABGCH3fCHsTCHhLAADKCHjJAABKCHrVCHmXAAA4CHqlCHpbAADQAAI8AAI4AAI6CHuJAABKCH2VCHxXAAA4CH1bCH0lAADQAACqAADeAAEaCIFTCH6LAADKCIEVCH9XAAA4CIDJCICbCIBlAADQAACYAACcAABGAACaAACiCI2hCIJTAABECILLAABICIhRCIOfAAEoCIQJAAC0CIgVCIflCIebCIdXCIcdCIbjCIapCIZrAACOAAFCAAHEAAF-AACmAACsAADeAAE6AAEaCI1JCIkfAABKCI0VCIzbCIylCIxXCIwdCIvjCIupCItrAACOAAH-AAFMAAFKAACmAACsAAH8AADeAAEaAAAeCJifCI5RAAEoCI7JAABKCJPLCI-TAADKCJOVCJNbCJMXCJLdCJKjCJJlCJIpCJHrAACOAAFaAACeAAFWAACUAAE4AAFAAADeAAEaCJhTCJgVCJflCJeXCJdbCJcdCJbjCJapCJZrAACOAACWAACeAACUAAE4AAI8AAFAAACSAAI6AAAeCJ6RCJlJAAC0CJ5LCJoTAADKCJ4VCJ3bCJ2XCJ1dCJ0jCJzlCJypCJxrAACOAAFCAACeAAE6AACUAAF0AAFyAADeAAEaAABGCKQTCJ9LAADKCKPJCKOVCKNlCKMbCKLXCKKdCKJjCKIpCKHrAACOAACWAACeAACUAACQAACMAACcAACSAACaAABGAACiCMDhCKoTCKVLAADKCKlPCKgJCKZRAAC0CKdfCKcpAABWAAAECKfpAABWAAAECKkfCKjpAABWAAAEAACCCKnpAABWAAAECLULCLTbCLCPCK5RCKuJAAC0CKwfAAH0CK4VCKzlAACSCK1XAAA4CK3jAAEsAAHQAAEaCLBfCLAVCK9lAACSCK_pAAEcAAAEAAEaAAH4CLKRCLFfAAH0CLHJAAC0CLJjAAEsAAHQCLSfCLNJAABGCLRVCLQjAAEsAAHQAAEaAAH4AAACCLwPCLlJCLYRAAC0CLkfCLjbCLiVCLdlAAE6CLfXAAA4CLhpAAGkAAAEAAEaAAACAAH4CLvfCLubCLtVCLsRCLrpAABgAAAEAAAeAAEaAAACAACCCL-fCL9bCL2RCL1pAABgAAAECL8JCL7VCL6pAAGkAAAEAAEaAAAeAAACCMCJCMBRAAC0AAH4AACCAAB2COchCMlTCMgPCMfLCMUJCMLRAAAeCMNfAABGCMPnAABECMTbCMSpAABWAAAEAAACCMWnAABECMefCMZRAACiCMdbCMcpAABWAAAEAAACAABKAAAmCMinAABECMkpAABWAAAECObLCNYPCNJRCM4JCMrnAAIoCMtfAABGCM3bCM2VCMxXAAAgCMzdAAEkCM1jAAIsAAHQAAEaAAACCNAfCM7nAAEoCM_bCM-pAABgAAAEAAACCNInCNHVCNEXAAHUCNGlAACSAAG6AAEaAABKCNNfCNMJAABGAAEICNXnCNWJCNVVCNSXAAHUCNUlAACSAACYAAEaAAEIAAH4COEnCNvRCNcfAAEoCNeJAAIoCNuVCNtXCNsbCNrpCNqjCNpdCNolCNnrAACOAAFCAAE6AADgAAE-AAE2AADeAADmAAEaCODJCNyfAABGCOCVCOBbCOAXCN_pCN-jCN9dCN8lCN7rAACOAAIkAAIYAADgAAFKAAFMAADmAADeAAEaAAEICOabCONfCOMpCOJRAABgCOLJAABGAAEIAAAECOZRCOYJCOXXCOWdCOVjCOUVAAIsAAEaAAHQAAAWAADmAABKAAH4AAACAAAmCPuPCPtLCPMTCO7JCOiRAAAeCOwfCOvnCOmXAACsCOsVCOpbAAB4COrjAAByAACUCOulAAE6AAHMAAB2CO6nCO5VCO0XAAAqCO4bCO3lAAG-AACYAACcAACaAAB2CPLfCPARCO_nAAEoAAB2CPKnCPJVCPEXAAAqCPIbCPHlAAG-AAJCAAEUAAEQAAB2AAGYCPeRCPdnCPQfAAEoCPcJCPbVCPUXAAAgCPabCPXdAAEkCPZlAACoAACqAADeAAEaAAGYAAB2CPsfCPrJCPqnCPpVCPobCPlXAAGQCPnlAAE6AACqAADeAAEaAAB2AAEIAACiAAAmCRULCQlTCQknCQPfCP0RAAEoCP-JCP9jCP4VAAByCP8lCP7XAAHIAAAsAADkAACUCQOXCQNbCQMlCQLpCQKVCQJdCQIjCQHrAACOAADiAACUAAE4AAEQAACeAADkAAEUAAFACQjJCQSRAAAeCQiVCQhXCQgbCQfpCQejCQddCQclCQbrAACOAADiAADkAAHwAACUAACeAACcAAHyAACaAAGYAAB2CQ9RCQ8nCQpfAAEoCQ7JCQ6VCQ5bCQ4XCQ3pCQ2jCQ1dCQ0lCQzrAACOAADiAADkAADgAACUAACeAADmAADeAAEaAAGYAAB2CRTfCRSJCRRnCRQVCRPbCROXCRNpCRMjCRLdCRKlCRJrAACOAADiAADkAADgAACUAACeAADmAADeAAEaAAB2AAEIAACiAAAmCVnTCTahCSfLCR2PCRnRCRcfAACiCReJAAAeCRinCRhbAABeAAAACRmbCRljAADEAAHQAAAACRrnCRqbAABeAAAACR1fCRuJAABGCR0bCRxXAACsCRzjAADEAABuAAAAAAEoCSMNCR5nAABICSBRCR8fAACiCSAbCR_jAADEAAHQAAAACSLfCSEJAABGCSKXCSJbCSIjAADEAAHQAAAAAAFAAAEoCSWJCSVXCSUbCSRnAABeCSTpAADaAAAEAAAAAAD2CSeRCSZfAACiCSdpCScbAADaAAAAAAE2AAC0CTZNCTIJCTBPCSsnCSlfAABKCSpRCSobAABeAAAACSrbAABeAAAACS4RCSvXAAFACS3jCS2VCSzfAACECS1bAADEAAAAAAA-AABuCTAfCS7XAAFyCS_jCS-bAADEAAAAAABuAAEoCTHbCTEnAABeCTGjAADEAAHQAAAACTYRCTLfAACiCTXnCTSPCTRpCTQbAABeAAAAAAGiCTWVCTVpAABoAAGiAAA-AACCAAA6AAAmCU0LCUNPCUMnCT7fCTmJCThXAACsCTlVCTkjAAByAABuAAA-CTuRCTpXAACsCTtVCTsjAACEAABuAAA-CT6NCTxdAAAWCTzXAACsCT5jCT4VCT3bAAG8AAAAAAASAABsAAC0CULRCT-JAAAeCUKNCUBdAAAWCUDXAACsCUJjCUIVCUHbAAG8AAAAAAASAABsAAGYAABwAAB2CUhNCUgnCUTRCUSbAAG8AAAACUffCUWJAABKCUedCUdVCUcjCUbbAAG8AAAAAACUAAA-AAEkAABwAAB2CUzVCUypCUtRCUsjCUnfAACECUrrCUqJAAAeAAGYAAA2AACUCUxJCUwfAAB0AABwAAC0AAB8AAA-CVmNCVlnCVQPCVHJCU6fAABKCVGRCU9dAAAWCU_XAAFACVFjCVEVCVDbAAIOAAAAAAASAABsAABwCVPRCVOfCVNpCVMVAACGAAA-AAB8AABGAAA6CVgRCVXfCVWVCVVjAACEAACUAAA-CVfJCVelCVdXCVcbAAIOAAAAAAEAAACSAABGCVkJCVjfAABKAABwAAA6AAB2AAAmAAAuCuIRCfjfCaGJCXvPCWWZCWDhCVwLAABGCVyNAAC0CV0TAACiCV2nAAEoCV-FCV5DAABwCV9bCV8pAABgAAAMAAAOCWCbCWBpAABgAAAEAAACCWFNAAC0CWTLCWITAAAeCWQDCWLFAAA6CWNnAAEoCWPpAABgAAAECWSpAABgAACeCWVnAAEoAABICW8TCWZhAACiCWbLAAAeCWrNCWenAABKCWmFCWhDAAEICWlVCWkpAACGAABUAAEWCWqVCWppAACGAAAEAAA-CW3DCWwFCWvnAAH4AABICWyXAAFACW2jCW1VAACEAAA-AABuCW7pCW6VAACGAAEYAAAKCXghCW_LAABGCXRDCXEFCXDNAAGYAADKCXInCXHNAABKAADKCXQVCXPbCXMXAAAgCXOjAACEAABuAAAAAAA-CXfNCXUnAABKCXeFCXdVCXYXAAAgCXcbCXbpAACGAAHAAAAwAAEaAAAuAADKCXunCXjbAABaCXtDCXmNAABKCXsFCXrpCXqLAACCAADKAABWAAAAAAAwAABECYnNCXyZAAC0CYMTCX1hAACiCX3nAABKCYBFCX6LAAAeCX8DAAEICYAVCX_pAACGAABUAAEWCYLDCYELAAAeCYKXCYJbCYIlAACYAACSAAAAAAHUAAB2CYkhCYbFCYQDAAGYCYSLAABGCYabCYVnAABKCYZVCYYpAACGAAHAAAEaAAAwCYdnAABKCYjDCYiVCYhjAACEAAHQAAA-AAAuCYmnAABKAABECZRLCY2ZCYrnAAEoCYzFCYuhAABGCYwpAABgCYyDAAA6AABUCY1pAABgAAAECZEFCY5TAAAeCY7hAABGCZDnCY-DAACCCZCpCZBbAABaAAAwAABWAABECZGTAAAeCZIhAABGCZQDCZPXCZObCZNpAAH2AABWAAAAAAD2AAAuCZpZCZUnAAEoCZgFCZfhCZYTAACiCZaDAABwCZebCZdpAABgAAAMAAAOAABICZohCZjTAACiCZnbCZmpAABgAAAEAAACAABICZ3FCZ2TCZthAACiCZ1nCZwDAAH4CZ0VCZzpAACGAAAKAAEYAABIAADKCaFDCaEXCZ_hCZ-bCZ9TAACiAADKAAAACaDbCaCpAAH2AADGAAAAAAD2AAAmCcQhCaJTAACiCbhLCa0PCaZZCaONAAH0CaQnAAEoCaYFCaTDAABwCaXbCaWpAABgAADOAADMAAAYCarFCakDCadNAAAmCafnAAB2CajbCaipAAH2AADOAAAaCaqbCannAABaCappAAH2AAHAAAAwCavnCaubAABaAAAACazbCaypAAH2AAAEAAAACbKNCa3ZAAH0CbBDCa6FAAAmCbAVCa9jAACECa_nAABIAAHQAAA-CbJbCbIXCbFnAABICbHpAAH2AAHAAAHgAAAwCbgFCbVZCbODAABwCbQnAAEoCbUbCbTpAABgAADOAADMCbfDCbYnAAB2CbeXCbdbCbcpAAH2AADOAAAaAAD2AAHkAAAYCcPDCb8FCbxPCbuNCbnZAABwCbpnAAB2CbtVCbspAACGAAHuAABiCbwZAABwAADKCbzZAABwCb7NCb6VCb5bCb4pAACGAAHuAABqAABiAADKCcOZCcFPCcENCcBnAAEoCcDpAABgAAAEAAAYCcNNCcMbCcJpAABgCcLnAABaAAAEAABqAAAYAAHsAAAGCeQDCdxLCdAFCctTCcgPCcXNAAAmCcZnAAH4CcbZAAAuCcfbCcepAAH2AADOAAAaCciNAAAmCcknAAH4CcmZAAAuCcsXCcrbCcqpAAH2AADOAAAaAAD2Cc1pCcwbAAH2CcyZAABgCc0NAAAmAAAaCc9nCc6PCc5ZAAEoAABWCc8ZAAEoAABWCc_NAAAmAADOCdSZCdLPCdEnAAEoCdITCdHNAADKAAAYCdKpAABgAAAECdNnAAEoCdRNCdQpAABgAAAEAAAYCdkPCdfTCdebCdXnAABaCdZXAACsCddVCdcjAACEAABuAAA-AAAACdjnCdibAABaAAAAAABECdwNCdvbCdqjCdpVAACEAAA-CduXCdtnAABaAAHQAABuAAAAAAAYCeLnCd0ZAAEoCeGTCd3FAAH4CeFNCeAPCd_pCd-jCd9VAACEAAA-AAIwAAImCeEjCeDVAACEAAA-AAIwAAAYCeKpCeJbAABaAABqAABWCePpCeObAAH2AAH6AABkCfiLCfPTCeyPCepnCeWZAAEoCeYbAABaCeoFCenNCecXAACsCeedAAAWCegrAAGECemjCejVAACECellAAH8AAHMAACUAAAaAAAACexpCesZAABgCewFCevVAACGAAEWAAB2AABUCfENCfDjCfCpCe3VAACECe5ZAABgCe7bAAH2CfBFCfAlCe_XAACYAAAcAAHMAAAAAACeAACUCfOFCfNnCfIZAAEoCfMXCfLrAABQAAA2AAD2AAIGAAAYCfdZCfWPCfTnAAEoCfVpAABgAABUCfYnAAEoCfcbCfbpAABgAABUAABeCfhbCfgpAAH2AABWAAAwAAAGCn7JCjCZChNPCgmhCfxTCfqLAAAeCfsNAAC0CfunAABECfwpAABWAAB-CfzNAAC0CgDLCf2nAAIoCgCFCf5DAAA6CgBVCf8XAAAgCgAbCf_lAACSAAHmAADeAAEaAABCCgfnCgSDCgHFAAB2CgRVCgKXAAAgCgMdAAEkCgQbCgPlAACoAAIMAAC4AADACgeVCgVXAAAgCgdFCgYdAAEkCgcbCgblAACoAAHmAADeAAAmAAEaCglFCgkDCgjpAAB8AAB-AAFiAABCCgoNAAC0ChMDCgvTCgsLAAAeCguFAAAuAAC6Cg9FCg8bCg7VCg0LAAA6Cg2XAAAgCg4dAAEkCg6lAACoAACqAACwAACuChLnChKVChJbChCXAAAgChILChFdAAEkChHlAACoAACqAAC6AACuAACwAABCAACgChPNAAC0CiRFChuDChXhChUnAAB2ChWpAAB8AAB-ChZTAAAuChbLAAA6ChtnChsVChrbChqXChpdChojChnlChmpChlrAACOAACWAACyAACSAACkAACmAACsAACuAACwAABICh6LCh5hChynAAIoCh0TAAAeCh4VCh3jAAIsAACkAAEaAACgCiQnCiPhCh-TAABECiOVCiNjCiMXCiLbCiKdCiJlCiIpCiHrAACOAAI-AACyAAJAAACmAADeAACsAACkAAEaAACgAAFiCjBnCiqhCiVTAABECiXLAAIoCipDCioVCinbCimXCilpCikjCijdCiilCihrAACOAADqAADsAACmAACkAACyAACsAAC4AADAAAAmCjALCitTAAAeCi_DCi-VCi9bCi8XCi7pCi6jCi5dCi4lCi3rAACOAADqAADsAADoAACkAACyAADuAACuAACwAACgAAC6AABCCmkFClNDCkIPCjphCjInAAB2CjSTCjLLAAAeCjNNAAEICjRpCjQVAABoAAIqAAB-CjgNCjVXAAFACjXLAAAmCjfpCjeVCjdbCjcjAAIWAACkAAFkAAIqAAB-CjoLCjnVCjkXAAAgCjmjAAIsAACkAAIqAADKCjzTCjsNAAEICjuLAAAeCjynCjxbAAAyAAEwAABICkHnCj6NCj5pCj4bAAIOAACuAABWCkGpCkFbCkEVCj_XAAAgCkDLCkClAAD4AACqAADKAACwAACuAABWAABECkeNCkLTAAEICkXhCkOLAAAmCkQnAAB2CkWVCkVbCkUjAAIWAACkAAFkAAIqCkZLAAAmCkdnCkcbAAIOAACuAABECk6nCkhhAAB2CknTCkkLAAAeCkmbAAAyAAEwCk5LCk4pCk3VCk2XCk1bCk0dCkzjCkylCkxrAACOAAA2AADyAACkAADwAACuAAD2AACwAABWAADKClIhClHVClGpCk_TAABoClFLClEdClDjAAIsAACkAAAWAADKAAB-AAIqClMLClLTAAAeAABEAABICmDTCmChClRLAAAeCltPCloNCljnClWbAABeClYXAAFACladAAAWClcrAAFaClelAAFWCliVClhpAABoAACyAAFwClnpClmVAABoAAIqAAB-ClspClrbAADaAAAIAAAKCl9NCl8jClxbAADECl1VCl0pAABoAACyCl7lCl6nCl5XAACqAAAoAAFkAAFwAACkCmBpCmAVAABoAAEYAAAKAACgCmjhCmOLCmNnCmKPCmJbAABcAAAwCmMbAABcAAAwAAHWCmWPCmVNCmUnCmTbAAIOAAAwAAHWAADKCmiNCmhVCmgbCmfjCmepCmdnAAIOAAHWAACyAACkAAAwAAEaAADKAACgCnUhCnTnCm6PCmtTCmqLAAAeCmsbAABeAAAACm1LCmwXAAFACm0jCmzVAAIsAAA-AABuCm5NCm4bAAIOAAAAAADKCnGNCm9LAABICnBDCnAbAAIOAAAACnFTCnEbAABeAAAAAAAuCnMLCnLXCnKbAABcAAAAAAD2CnSDCnRTCnQbAABeAAAAAADKAAAmAABCCn6TCnpPCnonCnZLAAAeCnnNCnmjCnlpCnkVCnfXAAAgCnhdAAAWCnjlAADUAAECAAA-AABSAACkAAC6AABCCn3NCn2nCntLAAAeCn1DCn0jCnzVCnybAAIOAAAAAAA-AACkAACgAABCCn5LAAAeAAC6AABACsJLCp8PCpLNCokZCoRhCoCnAABICoETAADKCoQFCoHDAAAmCoPVCoKXAAA4CoObCoNlAACSAAHmAADeAAEaAABCCoTTAADKCojDCoenCodVCoYXAAA4CocbCoblAADQAACqAACuAACwCoibCohFAAAmAABCAABeAACgCo8nConhAABICo3TCosFCorDAAAmAACgCo2jCo1pCo0VCoxXAAAqCozbAAG8AAAAAAA-AABSAACkCo7DCo6FAAAmAABAAACgCpKFCpHTCpADAAAmCpGhCpFpCpEVAABoAAIqAAB-AACgCpJDAAAmAAHWAABCCp7FCp6nCpfhCpUTCpRZAABECpTbAABeAAAaCpWDAAB2CpeZCpdVCpaXAAHUCpclAACSAAHmAAEaAAHkCpnTCpmDCpjZAAAuCplbAAAyAAAaAACgCp5DCp4bCp3VCpwZCptlAAD4CpvXAAEAAACqCp2pCpzlAAD4Cp1XAAF2AACqAABWAACwAACuAACgAABKAAAYCq8NCqVhCqAnAABICqUFCqJTCqIpCqFZAABWCqHVAABoAAIqAAB-CqLDAAAmCqTZCqSbCqRVCqQlAAEuAAE6AAEaAADeAAHWAABCCq7DCqkTCqZFAAAmCqjnCqcZAADKCqijCqhVCqgbAAG8AAAAAAA-AACkAABCCqmFAAAmCq6ZCq5nCq4VCq3bCq2XCq1jCq0pCqzdCqylCqxrAACOAAFCAAE6AAF0AACyAACkAAFyAACuAACwAABCAABAAACgCsIFCsHnCrqDCrVZCrChAAB2CrETAAAuCrUVCrTbCrSXCrRjCrQpCrPdCrOlCrNrAACOAAFCAAE6AAF0AACyAACkAAFyAACuAACwCrpbCrYTAAAyCrahAAB2CroXCrnpCrmlCrldCrkrCrjVCrijAACOAACkAACwAAA2AADwAADyAABWAAD2AAAaCryTCrxhCruZAABECrwbAABeAAAaAACgCsGhCsFZCsEVCsDXCsCbCsBjCsApCr_dCr-lCr9rAACOAAFCAAE6AAHiAACyAACkAADeAAHgAAEaAAHkAACgAABKAAAYCuHDCtMFCtLhCscTCsPnAAB2CsbpCsSZAAAuCsaNCsXPCsWVAABoAAIqCsZVAABoAAIqAABKAAB-Cs0PCsxNCsgnAAB2CskZCsjpAAB8AAB-CswVCsvbCsupCsrXCsqjAAHKAACkCstlAADkAAHIAAB-AABqAABiCsznAAB2AABKCs2nAAB2CtKNCtJVCtIbCtHpCtGXCtFlCtEdCs_ZAAB8CtDjCtCrAACOAAFCAACkAACmAAE6AACsAAB-AABqAABiAABKAABGCuGNCuFnCtoPCtdZCtchCtTTAABECtbVCtWXAAA4CtalCtZbAADQAABqAAHIAABiAABGCtnTCtmjCtlpCtkhCtjbAABeAAAAAABGAABSAACkAAHsCtwTCtvhCtsZAABECtubAABeAAAAAABGCuEhCuDZCuCVCuBrCuAXCt_jCt-bCt9dCt8lCt7pAACOAACyAAE6AACmAABqAACkAACsAAFCAABiAAHsAABGAABCAAAYAAAGC9EfC2lJC0UZCw7PCvEhCupTCuQLAABGCugNCuTnAABECudFCuWDAAAuCuYXAAD2CuapAABWCucdAADwAAIuCufpAABWAAAECuinAABECukpAABWCuoFCunDAAAuAAAMAAAECu5NCusnAABKCuwFCuvDAAGYAACACu4bCu3VCu0lAAE6Cu2pAAGkAAAEAAAkAAACCu7LAABGCvDFCvCDCu_nAAB2CvBpAAB8AAHCAACAAAF4CwQTCvbNCvInAABKCvYDCvLFAAAuCvXVCvOXAAA4CvWbCvRLAADKCvTlAAE6CvVpAAGkAAAEAAACAAAkCvapAAGkAABUCvvLCvoDCvfFAAAuCvnbCvmVCvjXAAAqCvljAAByAAGmAAAkAAFQCvuVCvrXAAAqCvtjAAByAACUAAAkCwBDCvyFAAAuCwAnCv_pCv-jCv3lAAE6Cv9VCv8XCv7bAAGQAAFQAAHeAAAkAAC2AADGAABICwPnCwOVCwNFCwIXCwHbAAGQAAFQCwMjCwLlAAE6AAGsAACUAAAmAAAkAABICw6DCwXNCwUnAABKCwWpAAGkAAFcCwpFCwopCwbLAAGiCwnbCwmjCwflAAE6CwlVCwkXCwjnAAGQAABIAACqAAAkAAFYAAFQAAFcCw5nCw4LCw3pCw2jCwvlAAE6Cw1VCw0XCwzbAAGQAAFQAACqAAAkAAFYAAFcAAF4AAGGAACACyDNCxGLCw_hAABGCxBTAADKCxFDCxEpAAGkAAFcAACACxmDCxZTCxQhCxLFAAAuCxNnAABECxPpAABWAAAECxSnAABKCxUFAAAuCxYbCxXpAAGkAAAEAAACCxjhCxcFAAGYCxenAABKCxibCxhpAAGkAAAEAAACCxlpAAGkAAFcCyCTCx7hCxqpAABWCxsnAABECx6FCx5XCxwlAACqCx4VCx3dCx2bCx1jAADEAAGoAAFQAAGuAAAkAAGwAAAECyBVCx-nAABKCyApAAGkAABUAAAkAACACzRFCysDCyHTAAAuCyVhCyKLAABGCyMnAAB2CyUdCyTXCySbCyRpAAB8AAHCAAFQAACsAAAWCyZLCyYpAAGiAAFcCyrnCyqXCypbCyopCynVCymdCyljCyklCyjrAACOAACWAACSAAFYAACmAAAkAAFcAAFQAACsAABICy2LCyvhAABGCy1TCy0VCyzpAAB0AACeAAAkAACACzQTCy9hCy6nAABECy8pAABWAAAMCzPnCzOVCzNXCzMdCzLjCzKbCzJlCzIpCzHrAACOAACWAACeAACSAAFQAACUAAGuAAGwAAAkAABIAACACz3LCzUhAABGCziTCzdnCzcVCzbXCzabAAB4AAFQAAGMAAAkCzhpCzgVAAB0AAAkAAAECz2DCz1nCz0pCzzXCzybCzxlCzwVCzvdCzujCztrAACOAAGOAAFYAAGIAAAkAAGKAAFQAAGMAAFcAAGGAACAC0TTCz-hCz7nAABECz9pAABWAAAEC0SDC0RnC0QVC0PXC0OdC0NrC0MjC0LbC0KlC0JpAACOAADGAACSAAFQAAC2AACWAAGIAAGMAAAkAABIAAAmAAF4C2kFC1_DC00hC0ZNAAGYC0lPC0cLAABGC0kTC0jbC0gnAAAyC0ipAADaAADCAAC-AADKC0nnAAB2C0zbC0yXC0tTC0spAADaAADCC0xdC0wLAABGAADKAAAWAAD2AAC-C1oTC1JLC1APC05nAACCC07XAACsC0_jC0-VAAByAAAkAAGmC1CNAAAmC1EnAACCC1IVC1HjAAByAAG0AAAkC1dNC1UPC1NnAABKC1PXAADmC1TjC1SVAAGyAAAkAAGmC1WnAABKC1cXC1bbC1alAAG6AACSAAC-AAHUC1jPC1ibC1hnAAAyAABIAAC-C1nnC1mbAAAyAAC-AABIC1-pC1zPC1ynC1tNAABKC1xbC1wLAACCAADKAAC-AABEC15LC12NAAAmC14nAACCAABEC19NC18nAABKAABEAADKAABWC2jTC2ShC2DLAABGC2JPC2IbC2HpAADaAADCAAC-C2RNC2QbC2PVC2OpAABoAADCAAAkAAC-AAGCC2YLC2XVC2WpAAB0AACeAAAkC2iNC2dPC2cnAABKAAG2C2hVC2gnAABKAAG2AAAkAAGCAACAAABMC53PC44ZC3tNC3MLC27hC2sTAADKC2unAABIC2yFC2xDAAAmAACAC26bC25VC22XAAA4C24jAAEsAAGmAAAkAAACC29TAADKC3LDC3AFAAAmC3KnC3JpC3EXAAD2C3IjC3HlAADUAACqAAFYAAFcAAGGAACAC3ahC3ZTC3QnAABEC3UFC3TDAAAuAAAGC3YbC3XpAABWAAAEAAACAAAeC3sTC3rDC3onC3fXAAD2C3hdAAAWC3njC3mpC3llAADUAAI4AAIuAAGmC3qFAAAuAAIiAAAGAAAeC4lLC4ITC33hC3ynAABEC32bC31pAABWAADOAADMC4HFC36DAAAuC4GVC39XAAAqC4FbC4EpC4DjC4ClAAG-AAGsAACUAACeAAFQAAAkAAAYC4UhC4TFC4SDC4NnAAB2C4RbC4QpAAB8AADOAADMAACAAAAYC4kDC4jFC4ibC4hpC4aXAAEAC4gjC4flC4eVAAFeAAAkAACqAAFYAAFcAAFQAAAYAACAC4vhC4uTC4tbC4qpAABWC4snAABEAADOAAFQAAAeC43nC42TC41DC40FAAAuAAAYAAAGAAAeAABIC5eLC5dFC5OTC5DhC5CbC4_nAABeC5BpAADaAADCAAC-C5HDC5GNAAAmAAC0C5NnC5MNC5LbAAG8AAC-AAC0AAG2C5cDC5ThC5SNAAAmAAC0C5bpC5abC5ZnC5YNAAAmAAC0AABEAAC-AABWAACAAABMC52DC51FC5shC5rNC5qTC5pbC5mnAAAyC5ojAADEAAG0AAC-AAAeAAC0C50TC5znC5yNC5xbAAAyAAC-AAC0AAIoAAAeAABMAAAGC8LZC6qhC6PTC6GNC59LAADKC6FDC6ApAABWC6CnAABEC6EFAAAuAAAEAAAGC6OFC6JnAABEC6NbC6MpAABWAADOAADMAAAYC6pLC6eNC6dDC6cXC6VFAAAmC6bbC6YpAAEcC6anAABIAAAEAAFQAAFAAACAC6oFC6nDC6inAAB2C6mbC6lpAAB8AADOAADMAACAAAAYAAAeC7wDC7XLC7CFC6vTAAAuC7BXC7AbC6_pC6-jC61NAAAmC69dC68rC67VC66lAACOAAFWAAAkAAFaAAE4AAFYAAFcAAFQAAFAC7WNC7FTAADKC7VbC7UXC7TpC7SjC7RVC7QdC7PlC7OrAACOAAFaAAFWAAE4AAAkAAFYAAFcAAFAAAFQAAAYC7vTC7aFAAAuC7uNC7tnC7sXC7rjC7qpC7pbC7oVC7ndC7mlC7lrAACOAACWAACSAAE4AAAkAAFQAAIyAAIwAAFAAAIiAAAYAAAeC8KLC8JTC70NAADKC8IFC8HnC8GXC8FVC8EjC8DpC8CbC8BdC8AlC7_rAACOAAISAAIUAAE4AAFQAACeAACUAAAkAAFAAAIGAAAYAACAAAAGC9DNC8iDC8hFC8QLAAAmC8ahC8ZTC8YbC8XXC8WpAADaAADCAAFAAAC-AAAeC8gTC8fnC8ebAAAyAAC-AAIoAAAeAABMC9CLC9BTC8uhC8tbC8sXC8pnAABIC8rpAADaAADCAAFAAAC-C9AFC8_jC8-pC89VC88bC87dC86rC85XC84lAACOAAIUAAFAAAEmAAEkAAC-AAAkAACeAACUAABMAACAAAAGAAC0DAuDC-LFC9kZC9hhC9WPC9RNC9MLAAAmC9OTAAAuC9QpAAB8AACyC9TnAAB2C9VpAAB8AAB-C9YTAAAuC9cLC9bpAAB8AACyC9gJC9fpAAB8AACyAAAeC9jTAAAuAACiC-KpC-JnC94PC9phAAB2C93TC9yNC9tLAAAmC9xjC9wbAAAyAAC-AACkC92LC91bAAAyAAC-AAH0AACiC-AJC97hAAB2C9_TC9-bAAAyAAC-AACiC-ChAAB2C-ITC-HLC-GbAAAyAAC-AABGAACiAAEoAABgDAtZC_eNC_dnC-sPC-dhC-SLAABIC-UTAABEC-cVC-XXAAA4C-bbC-alAADQAACYAAFQAAAkC-rTC-gLAADKC-qVC-jXAAA4C-pjC-olC-nbAADQAAFQAACYAACkAAAkAACiC_GTC-vhAABEC_DJC-yLAADKC_CVC_BXC_ApC-_bC--dC-9jC-8lC-7rAACOAACWAACSAACkAACQAAFQAACyAACMAAAkC_FLAADKAABGC_chC_JLAABIC_bJC_aVC_ZXC_YbC_XdC_WjC_VlC_UpC_TrAACOAAH-AACyAAH8AACkAACmAAFQAACsAAAkAAAeAACiAABCDAsnC__PC_whC_jTAABEC_vLC_uVC_nXAAHUC_tJC_sjC_rlAACSAACYAACkAAAYAAAkAAF4C_-TC_9LC_8VC_1XAAAqC_7bC_6jC_5lAAG-AACYAACkAAFQAAAkAAC6AACiDArJDAWTDADhAABEDAVLDAUVDATpDASXDARbDAQjDAPdDAOlDANrAACOAADqAADsAAGIAACkAAFQAAGMAACyAAAkAAC6DAqLDAphDAoVDAnpDAmXDAlbDAkjDAjdDAilDAhrAACOAADqAADsAAGIAACkAAFQAAGMAACyAAAkAACiAAF4AAAYAABCAABMDBKhDBJTDBEZDA3PDA0nAABEDA2pAABWAAB-DA9LDA6nAABEDA8pAABWAAB-DBDJDBAnAABEDBCpAABWAAB-AAAGDBIpDBHbAADaAAC-AABgAACAAACg"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 6, 9), (2, 6, 10), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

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

theorem checked_037 : witnesses037.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses037.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_036
#print axioms checked_037

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036, checked_037]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07499
