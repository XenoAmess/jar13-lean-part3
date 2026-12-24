module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel07585MaskWindow007

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1920, 1984, 1888, 1888, 1792, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 257, 258, 260, 296, 304, 513, 514, 552, 560, 580, 584, 592, 1025, 1026, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[129], [130], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [257], [258], [514], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨54, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨12384, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12365, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨792, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨13134, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12616, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532576, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1352, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨534414, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (0,8), (4,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨533645, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1416, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨13472, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨533664, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4403, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨663712, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20640, ⟨[(2,6), (4,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨45, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨540832, ⟨[(2,6), (4,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2101408, ⟨[(2,6), (4,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2621600, ⟨[(2,6), (4,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532776, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨4614, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨532998, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨533040, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1363, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨631336, ⟨[(2,6), (3,6), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨557096, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨598528, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨98307, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨771, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨102662, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98328, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨102704, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨532557, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨533021, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨4392, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨12880, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨13968, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3566592, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196710, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162918, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨100710, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114214, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115174, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327782, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99686, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨294984, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081416, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130120, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2376, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16840, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨163912, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655456, ⟨[(2,8), (3,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨559456, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1572960, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨639280, ⟨[(2,6), (4,6), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨589872, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨2162896, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115152, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114192, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327760, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨100688, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196688, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨639238, ⟨[(2,6), (4,6), (1,7), (2,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨589830, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨561408, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨4656, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨163923, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16851, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2387, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨294995, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2654419, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1605715, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655446, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572950, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2621654, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540886, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786518, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨559446, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540979, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (2,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨557107, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨573696, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨13453, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164688, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17104, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082192, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2130896, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2640, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295760, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12875, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98357, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨598091, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99072, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨821, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13963, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (0,8), (4,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨599179, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (0,8), (4,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99664, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1616, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4651, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨557061, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨557872, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨13462, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557830, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1704096, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1606912, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨558432, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4382, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨6240, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5216, ⟨[(2,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨561667, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4357, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨2662, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1638, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5280, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8520, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨559715, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (3,8), (1,9), (4,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨558691, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2101968, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨791120, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (2,9), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨660048, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1053264, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨814, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨6230, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5206, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨562259, ⟨[(0,7), (1,7), (1,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨573651, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨563283, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨606416, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨596048, ⟨[(3,5), (4,5), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨595024, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨139942, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98350, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1675, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨594432, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99976, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1680, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨594179, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2101715, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨790867, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9), (2,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1053011, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨659795, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8784, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1639936, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨590597, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨565504, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨110670, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1769616, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1184147, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1183894, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102952, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592213, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (3,8), (0,9), (4,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532741, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨2405, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨598096, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102917, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1574195, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨12627, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨107080, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100936, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115400, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8779, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2635, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17099, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8806, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17126, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197448, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114952, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨328520, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2163656, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1053259, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1638475, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082624, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨197941, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1118256, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197891, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1573710, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1085445, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1445, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨565320, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨205109, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1085696, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨100752, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081427, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130131, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨594200, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨598296, ⟨[(2,6), (3,6), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨589853, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨164710, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082214, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295782, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2130918, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨566408, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8549, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16869, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨163941, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081445, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295013, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130149, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨563336, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197477, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114981, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨328549, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2163685, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557086, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨99941, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨107109, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100965, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115429, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532766, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨566419, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨163987, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572941, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1085470, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨111758, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (0,8), (4,8), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573717, ⟨[(2,6), (3,6), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1085480, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1089792, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨196774, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨205059, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1118720, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨205312, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨198144, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨106832, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589867, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨110677, ⟨[(2,6), (3,6), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1574184, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨590632, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1053000, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1115648, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨8531, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1082933, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1082883, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1085976, ⟨[(2,6), (3,6), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨565784, ⟨[(2,6), (3,6), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨144016, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨106854, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4637, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1122563, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2162891, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327755, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196683, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114187, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "A4sNAb_JAMwTACfhABKRAAHfAAC8AAJHAAAIAAXnAAMLAAB0AAOZAAEOAAQbAAA4AAUPAATpAAB6AAGyAAWVAADGAAAYABJLAAaZAACIAAyFAAdDAAACAAfBAAC-AAhVAADGAAjbAAEeAAxPAAmXAACyAAodAACsAAqjAACAAAslAAB8AAupAAB6AAwrAAB2AABOAAGCABIBAA1VAADGAA3bAAEeABHPAA6DAAA8AA8XAACyAA-dAACsABAjAACAABClAAB8ABEpAAB6ABGrAAB2AABOAAGCAADKAAA2ABYnABNLAAB0ABPZAAEOABXHABSfAABAABUbAAA4ABWpAAB6AAFsAABIACYfABbHAABAACNLABeZAACIAB2FABhDAAACABjBAAC4ABlVAADGAB1PABobAAEeABqXAACyABsdAACsABujAACAABwlAAB8ABypAAB6AB0rAAB2AABOAAAWAB4VAADGACMBAB7DAAA6ACLPAB-bAAEeACAXAACyACCdAACsACEjAACAACGlAAB8ACIpAAB6ACKrAAB2AABOAAAWAADgACTPACSZACRbAABKAAAqAABIACXZACWbAABKAAAqAABIACeZACbLAACIACdbAABKAAEkAACGAFnZACiLAACIADqDAC_BACmRAAA8ACoHAAAAAC0nACrfAADeACtFAAAsACvbAABKACxVAADGACzpAAD0AAFaAC-fAC7PAC4VAADGAC6pAAD0AAHGAC9VAADGAAAWAAA2ADBFAAAsADpHADERAAAIADgfADHbAABKADZPADKpAABgADYnADNVAADGADPXAACyADRjAABoADTlAABeADVrAABiADXdAACsAABOAAEyADfnADcpAABgADeVAADGAAFmAAEyADonADjbAABKADlVAADGADnpAAD0AAFaAADKAAAiAEcHADtRAAAIADvbAABKAEXfADypAABgAEMPAELBAEEnAD3VAADGAD5XAACyAD7jAABoAD9lAABeAD_rAABiAEBFAADKAEDdAACsAABOAEGVAADGAEIrAABiAEKFAAHcAACEAAHeAEUnAEPjAABoAETBAESFAADKAAG2AAG4AEWjAABoAAAeAEbnAEapAAD0AAG0AAEkAFInAE7fAEgRAACGAEibAABKAE2BAEzPAEmVAADGAEopAAD0AEqXAACyAEsdAACsAEujAADyAEwlAADwAEyrAADuAABOAE1VAADGAAAWAE4VAADGAE6jAADyAAFgAE9bAABKAFHBAFAVAADGAFCpAAD0AFGRAFFFAADgAAEKAAFaAAA6AFcPAFbfAFYRAFNpAACuAFPbAABKAFRVAADGAFTrAACwAFXBAFWFAADgAACEAAHCAFabAABKAAAqAAA2AFebAABKAFmRAFlfAFipAACuAFkjAACqAAAeAAA2AAAqAJNRAHmfAGJnAFsLAADMAFuHAAAIAF0DAFxBAAA8AFzFAADQAAAiAGGPAF3VAADGAF5bAAEeAF7dAACmAF9pAACuAF_XAACyAGBjAACqAGDlAAC0AGFrAACwAABOAGIVAADGAADmAGLHAAAIAG7LAGkDAGPBAAA8AGRFAAACAGTVAADGAGVbAAEeAGjPAGYXAACyAGadAACsAGcjAACqAGelAAC0AGgpAACuAGirAACwAABOAAAUAG6FAGnBAAC-AGpVAADGAGrbAAEeAG5PAGuXAACyAGwdAACsAGyjAACqAG0lAAC0AG2pAACuAG4rAACwAABOAADCAACEAHjPAHQBAG_DAAA8AHBVAADGAHDbAAEeAHFXAACyAHHdAACsAHJjAACqAHLlAAC0AHNpAACuAHPrAACwAABOAHSVAADGAHUbAAEeAHiDAHXXAACyAHZdAACsAHbjAACqAHdlAAC0AHfpAACuAHhrAACwAABOAAHCAHlVAADGAADmAHoHAAAIAIgLAIVnAH4DAHtFAAACAHvbAAAOAHxBAAA8AH1PAH0pAABwAAFkAH3VAADGAACoAH6bAAAOAIOPAINBAH-FAAC-AIAVAADGAICdAAAkAIEjAABqAIGXAACyAIIlAABsAIKpAABwAIMrAAAoAABOAAA6AIUBAIRFAAC-AITVAADGAAGuAAA6AIbFAIYDAAACAIaBAAC-AAA6AIfBAIeDAAA8AACEAADKAI-PAIxDAIkBAAA8AIwFAIvnAIoVAADGAIqbAAAuAIsdAACcAIupAACYAAGyAAA2AAAiAI9BAI0VAADGAI8FAI7nAI4bAAEeAI6pAAGwAAGyAAA2AAEKAAA6AJMnAJHDAJCBAAA8AJGFAJFVAADGAADmAAAiAJLFAJKVAADGAADmAAEKAAA2AMHfAKoLAJznAJWDAJTBAACkAJVFAAACAADgAJYbAAAOAJwBAJbFAADKAJdHAAA2AJtPAJgVAADGAJidAAAkAJkjAABqAJmXAACyAJolAABsAJqpAABwAJsrAAAoAABOAJvVAADGAAAWAJyjAABqAAG4AKjBAKMDAJ3FAAACAJ5HAAAAAJ7VAADGAKLPAJ-jAACKAKAXAACyAKCbAAEeAKEdAACsAKGlAACQAKIpAAFwAKKrAAFyAABOAAAWAKiFAKPHAAAiAKRVAADGAKhPAKUXAACyAKWbAAEeAKYdAACsAKajAAGIAKclAAGMAKepAAGKAKgrAAGOAABOAAAWAACEAKnDAKmFAAACAADgAAEUAMGHALxPALQBAKtDAAAAAK_nAKwbAAEeAKyVAADGAK0pAABgAK2XAACyAK4dAACsAK6jAABoAK8lAABeAK-rAABiAABOALBVAADGALDXAACyALFbAAEeALHdAACsALJjAABoALLlAABeALNpAABgALPrAABiAABOALcnALTbAAEeALXDALWFAAGaAADgALZVAADGALbjAABoAAFgALeVAADGALwDALhbAAEeALvFALkXAACyALmdAACsALojAABoALqlAABeALspAABgALurAABiAABOAADgAAEUAL9nAL0bAAEeAL6BAL3DAAAAAL5VAADGAAAYAL8VAADGAAAYAMDBAMADAAAAAMCVAADGAADmAMFVAADGAADmAABIAMvnAMOLAMLbAAAOAMNpAABwAAFsAMoFAMdDAMYPAMXHAMUBAAAAAMWpAACYAAFsAABIAMabAAAuAMcpAACYAAFsAMfVAADGAMnpAMmPAMlBAMkHAAGqAABIAAA6AADmAAFaAMuBAMtHAMsDAAAAAAA-AABIAADgAACGAVuhAPpnAM0LAAB0AN2DANVBAM4fAAA6ANKRAM7HAAAAAM9ZAAEUAM_FAACEANFPANCbAAE2ANEpAAB6AAGyANHbAAE2ANJVAAAyAAAYANMHAAAAANUZANPFAACEANRpAAB6ANTVAAEGAAFaAABIANXFAACEANrRANcfANbHAABAAAAiANqHANfZAAF0ANlPANibAADoANkpAAB6AAFkANnbAADoANpVAAAQAAAYAAAiAN1ZAN0HANvfAABAANxpAAB6ANzVAAEGAAFaAAAiAADgAPQRAOPfAN6HAABAAN8ZAACGAOKPAN_bAAEkAOBdAAB4AODpAAB6AOFXAAB-AOJBAOIFAADKAAAsAADIAOMbAAEkAOOVAADEAAAYAOjHAOSZAAF0AOePAOVbAADoAOXVAAAQAOZpAAB6AOdBAOcFAAF4AAAsAAHSAOgbAADoAOiVAAAQAAAYAPBZAO6BAOnFAADgAOpjAACAAOrbAAE2AO5PAOuVAAEGAOwXAAEEAOydAAECAO0lAAB8AO2pAAB6AO4rAAB2AABOAAEIAO8VAAEGAPAPAO_pAAB6AAHSAAEMAPFPAPEpAAB6AAGyAPPBAPIbAAE2APOVAPNFAPMpAAB6AAGyAAAsAAAYAADIAPcHAPTfAABAAPZZAPWpAAB6APYVAAEGAAFaAPbpAAB6AAFsAPoZAPnBAPmFAPhfAADKAPjpAAB6APlVAAEGAAFaAAD2AAA8AABIASffARWRAPtHAABAAQhDAPwBAAA6AQILAPzFAAACAP1ZAABCAP3VAADEAP5bAAHAAQHPAP8XAAB-AP-dAAB4AQAjAACAAQClAAB8AQEpAAB6AQGrAAB2AABOAAAUAQcPAQLpAAB6AQNXAAB-AQbFAQQVAADEAQSbAAHAAQUdAAB4AQWjAACAAQYlAAB8AQarAAB2AABOAAAiAQeVAADEAQgbAAHAAAAaAQ7LAQkZAABCAQ6FAQnBAAC4AQpVAADEAQ5PAQsXAAB-AQubAAHAAQwdAAB4AQyjAACAAQ0lAAB8AQ2pAAB6AQ4rAAB2AABOAAEMAAAsARRPAQ-pAAB6ARAXAAB-AROFARDbAAHAARFVAADEARHdAAB4ARJjAACAARLlAAB8ARNrAAB2AABOARQbAAHAAAAuARTbAAHAARVVAADEAAAaARYHAABAAR0LARfFARcDAAACAReBAAC4AAA8ARvZARsPARpBARkDAAA6ARmVAADcARobAAAEAAAuARrbAAAEAAEyARuVAADcAAAWARzBARyDAAA6AAAsAADgASMPASBDAR4BAAA6ASAFAR_ZAR8VAAD6AR-pAAB6AAHGAABIAAAiASLFASKBASFpAAB6ASJbASIZAAHEAABIAAAqAAA8AAD2ASeZASXBASQDAAA6ASWbASTpAAB6ASVFAAHEAAD2AAAqASdFAScVASbDAAD6AAA8AAAWAAAiAABIAVLRAT8HATJDASkBAAAAASqLASnZAABIASpFAAACAADKATAPAS_FASuZAADYASwVAAAQASyXAABkAS0bAADoAS2dAABmAS4jAACAAS6lAAB8AS8pAAB6AS-rAAB2AABOAADKATGZATDbAAAMATFFAADYAADKATIVAAAQAADmATbZATMLAABIATObAAAMATYPATRVAAAQATTpAAB6ATXBATWFAADgAAAuAAHSATajAACAAAAeATzPATyFATxBATgLAAAiATiVAAAQATkXAABkATmbAADoATodAABmATqjAACAATslAAB8ATupAAB6ATwrAAB2AABOAADeAAAsAT5LAT4FAT3BAAAiAADeAAAsAT7VAAAQAADmAVKLAUZZAUEDAUBBAAAcAUDFAAACAADKAUQPAUHVAADcAUJpAAB6AUPBAUMFAADgAUObAAAEAAAuAAHSAUWBAUTFAADgAUVbAAAEAAAuAUYVAADcAAEMAUxDAUcFAAACAUwBAUfbAAHOAUhVAAAyAUvPAUkXAACOAUmdAACMAUojAACAAUqlAAB8AUspAAB6AUurAAB2AABOAAGCAADKAVJBAVIFAVFPAU2jAACAAU4VAAFmAU6XAAE0AU8bAAGEAU-dAAGGAVAlAAB8AVCpAAB6AVErAAB2AABOAVHXAAE0AAGQAAAsAADeAAA2AVtZAVYLAVVDAVQFAAACAVSpAAB6AVUVAADcAADUAVXbAAAEAAEkAVsHAVjDAVcBAAAAAViFAVfpAAB6AVhVAAD6AADUAADKAVrbAVmpAAB6AVqBAVpFAAAGAADQAAA8AAEkAAA2AACGAaYnAXZLAWkfAWBRAV0HAAA2AV8BAV3DAACkAV5FAADKAV7ZAACGAAAsAV-ZAACGAWApAABwAAG6AWTDAWEBAACkAWGFAAACAWSZAWJHAAA2AWPPAWMVAADcAWOjAABqAAG-AWRVAADcAAAWAADgAWVHAAA2AWjBAWgZAWdPAWaVAADcAWcjAABqAAG-AWfVAADcAAAWAWiFAADKAAAsAAA8AXYRAXDZAW2DAWpBAAAcAWrHAABIAWzPAWuFAAACAWwVAADcAWyjAABqAAG-AW1VAADcAAEQAW4HAABIAXAPAW7VAADcAW9bAAAEAW_jAABqAAG8AXCVAADcAAEQAXVBAXMFAXHbAAAOAXJDAAACAXLpAABwAAG6AXUDAXPVAAAyAXRbAAAOAXTjAABqAAG8AAAsAXXpAABwAAG6AAC8AZRfAYiDAX5BAXkRAXfZAACGAXhHAAAAAXjpAACUAAG6AXmHAAAAAXyPAXpFAADKAXrjAACKAXtpAACUAXxVAXwZAAD8AABIAAG-AX4ZAX1FAADKAX3VAAD8AAAWAABIAYTHAYIRAX9ZAACGAX_bAADoAYBVAAAQAYHPAYEFAAGaAYGjAABoAAG8AAAYAYKFAAGaAYSZAYNjAABoAYRVAYQbAAFoAAG8AAG-AADgAYhFAYcZAYXRAACGAYZVAAD6AYbjAACWAAG-AYgRAYfpAACYAAG6AABIAAAiAZARAYvHAYmbAADoAYoZAACGAYqVAAAQAYuPAYtpAABgAAG6AAAYAYxZAACGAY1VAY0pAADUAAG6AY_PAY-pAY5bAAEkAY9BAY8FAADKAAAsAADIAAG6AADmAZMHAZLBAZEFAADKAZGjAABoAZKPAZJbAAFoAAG8AAG2AAA8AZQBAZPFAADKAAD2AAA8AaXRAaAHAZtDAZWBAAAAAZiFAZZZAADYAZfPAZcVAAAQAZepAACYAAG6AZhVAAAQAADmAZsZAZlVAAAQAZnbAAAMAZrjAZqpAAHKAAHMAAG8AAE4AZ1ZAZwbAAAMAZyVAAAQAZ0pAAHKAAHMAZ3VAAAQAZ_PAZ-pAZ9BAZ8FAAGqAAAsAAA6AAG6AADmAaWZAaRDAaKBAaFFAADgAaHVAAAyAaJjAAEcAAG-AaQFAaNVAAD6AaPjAACWAAG-AAAiAaVBAaUFAADgAAEKAAA6AAEuAAC8AbKRAbJZAagHAadLAABIAafbAAAMAAA4AasLAanBAakDAAAcAamFAADgAACEAapVAADcAarbAAAEAAA4Aa-DAa1BAa0fAaxpAAEaAazVAAAyAAEgAAA2Aa9fAa4pAAFsAa8VAa7FAAD6AAAiAAEgAAA2AbIfAbBpAAFsAbHVAbGFAbFBAADgAAHCAACEAAEgAAA2AAEOAb-fAbnLAbmZAbfBAbYFAbRDAAACAbTHAAAiAbVVAADcAbXpAAFkAAEgAbeDAbbVAADcAbdpAAFwAAEgAACEAbhVAADcAblDAbkFAAACAAEiAAA8AAEOAb9HAb0DAbrBAAAAAbzZAbyFAbvpAABgAbxVAAD6AAEgAAEiAAEOAb8ZAb7bAb6BAb5FAAAGAACEAAA8AAA4AAEOAAHIAAC8AtrLAjqHAghRAdSnAcFfAAA2AcHbAAAOAc3TAcKhAAHIAcMZAABIAceDAcPFAAD2AcZPAcSVAAAQAcUdAAAkAcWpAABwAcYBAAA8AAFkAcbpAABwAcdBAAA8AAFkAcwPAchVAAAQAcvBAckdAAAkAcmpAABwAcoXAABkAcqjAABqAcslAABsAcurAAAoAABOAAA6Ac2BAczFAAAiAc1VAAAQAADOAAA6Ac5ZAABIAdPPAdMhAdDDAc-BAAHCAdAFAACEAdCpAABwAAFkAdFVAAAQAdHpAABwAdLBAdKFAAAiAAAsAAHSAdOpAABwAAG6AdRVAAAQAABMAdUZAABIAfCTAeHhAdYfAAC8AdwBAdbDAAA8AddFAAAiAdfVAAAQAdhbAADoAdvPAdkXAABkAdmdAABmAdojAAFOAdqlAAFSAdspAAFQAdurAAFUAABOAADOAeGFAdzDAAD2Ad1VAAAQAd3bAADoAeFPAd6XAABkAd8dAABmAd-jAAFOAeAlAAFSAeCpAAFQAeErAAFUAABOAAGmAADKAejFAeKDAAD2AeMBAAAiAeifAePpAABgAefPAeSVAAAQAeUXAABkAeWbAADoAeYdAABmAeajAABoAeclAABeAeerAABiAABOAehjAABoAAEoAAA6Ae9fAe8DAenBAAA8AeppAABgAe5PAesVAAAQAeuXAABkAewbAADoAeydAABmAe0jAABoAe2lAABeAe4rAABiAABOAe7jAABoAAEoAACEAfBBAfADAAA8AACEAADKAgghAfzFAfGBAAAiAfcfAfJDAAEKAfLVAAAQAfbPAfObAADoAfQXAABkAfSdAABmAfUjAABoAfWlAABeAfYpAABgAfarAABiAABOAAESAfyDAfvPAfgVAAAQAfijAABQAfkXAABkAfmbAADoAfodAABmAfqlAABaAfspAABWAfurAABSAABOAfxVAAAQAAESAADeAgfDAgKBAf3fAAA6Af5VAAAQAf7bAADoAgJPAf-XAABkAgAdAABmAgCjAAHkAgElAAHiAgGpAAHmAgIrAAHgAABOAABMAgefAgNVAAAQAgdPAgQbAADoAgSXAABkAgUdAABmAgWjAABoAgYlAABeAgapAABgAgcrAABiAABOAAESAADKAAAsAAEOAjLfAgknAAA2AheZAhBTAgohAAEuAguBAgrDAADIAgtFAAAiAACEAg8DAgxFAAAsAg3PAg0VAADcAg2bAAAEAAEyAg5pAABgAg7bAAAEAAEyAg-bAAAEAhApAABgAAHeAhZhAhIFAhFBAAAiAhHDAAEKAAA8AhUPAhLVAADcAhRBAhODAAA6AhQbAAAEAAAuAhTbAAAEAAEyAhWpAABgAhYVAADcAAESAhbVAADcAhdpAABgAAEgAiYhAh5FAhiDAAEKAhkBAAAiAh4TAhnjAABoAhppAABgAh3PAhsVAAEQAhuXAAFAAhwbAAE-AhydAAFCAh0lAABeAh2rAABiAABOAAEqAAA8AiTTAiSBAh9DAAA6Ah_jAABoAiPPAiCVAAEQAiEXAAFAAiGbAAE-AiIdAAFCAiKlAABeAiMpAABgAiOrAABiAABOAiRpAABgAAEsAADgAiXDAiWBAAA6AADgAAAsAjKTAizBAicFAAAiAiyDAifpAABgAivPAiiVAAEMAikXAAFGAimbAAFEAiodAAFIAiqjAABoAislAABeAiurAABiAABOAixjAABoAAEoAACEAjJDAjIFAi3jAABoAi5pAABgAjHPAi8VAADkAi-XAADiAjAbAAFKAjCdAAFMAjElAABeAjGrAABiAABOAAEoAADgAAEUAAEOAjlnAjiZAjPbAAAEAjThAjSpAABwAAG0AjXPAjWpAABwAAG0AjhTAjcDAjbpAABwAAG0AjgBAjfpAABwAAG0AAA6AAC8AjkpAABwAAFsAjpZAjobAAAEAAEkAACGAnynAmRfAk0RAj_FAjwBAADKAj-DAjzTAADQAj1hAACEAj3VAADWAj5bAAAOAj7ZAACGAj9jAABqAAG8AAAAAkBZAACGAkDbAAAOAklTAkGVAADWAkgPAkJdAAAkAkLjAABqAkXBAkODAAA8AkQXAABuAkSlAABsAkUpAABwAkWrAAAoAABOAkZXAABuAkblAABsAkdpAABwAkfrAAAoAABOAkkDAkjBAAA8AACoAADOAknVAADWAkzPAkqjAABqAkyhAktdAAAkAkxBAkwDAAA6AAAsAAHcAAG8AABMAmQTAlVFAlSDAk5hAACEAk7BAADKAk9bAAAOAlPPAlAZAAAsAlCdAAAkAlEjAABqAlGVAADkAlIXAADiAlKlAABsAlMpAABwAlOrAAAoAABOAlRVAADkAAAWAlUBAADKAAAAAl5ZAl0PAlZbAAAEAlbVAADcAldpAABwAlfdAAAgAlhrAAAmAlrBAlkDAADeAlmXAADaAlojAABqAlqlAABsAABOAlzDAluXAADaAlwjAABqAlylAABsAABOAAAAAl2hAAEOAl4VAADcAAAWAmPDAmOBAl9VAADsAmNPAmAbAAAOAmCjAABqAmEXAADqAmGdAAAkAmIlAABsAmKpAABwAmMrAAAoAABOAAAWAADgAADYAAAIAnVZAnAPAmVbAAAEAm_hAmYTAAEOAmsDAmbFAACEAmdVAADcAmfpAABwAmrRAmidAAAgAmkrAAAmAmmXAADaAmojAABqAmqlAABsAABOAAAIAm-RAmvVAADcAm9BAmydAAAgAm0rAAAmAm2XAADaAm4jAABqAm6lAABsAm8pAABwAABOAAAAAAAIAABAAnUhAnDTAAEOAnTRAnMBAnHFAADgAnJbAAAEAnLVAADcAAESAnSDAnPFAACEAnRVAADcAAESAAAAAAAIAABAAnvTAnuhAnjFAnaDAACEAncbAAAOAnepAABwAniRAnhBAAEiAAAAAAFsAnlpAABwAnnbAAAOAntRAnsDAnrBAAA8AAFkAAGsAAFsAABAAnxpAABwAAHUAsUFAqrTApKDAothAoSRAn5fAAC8An7BAAA8An9ZAAAsAn_jAABQAoBVAADkAoPPAoEXAADiAoGbAAFKAoIdAAFMAoKlAABaAoMpAABWAoOrAABSAABOAoRXAADiAAGQAoqfAoVBAAA6AoXZAAAsAoZjAABQAobVAADkAopPAoeXAADiAogbAAFKAoidAAFMAoklAABaAompAABWAoorAABSAABOAAAWAosZAAAsAACGApHRApGfAoxBAAA8AozZAAAsAo1pAAF8Ao3jAAF6ApFPAo6VAADkAo8XAADiAo-bAAFKApAdAAFMApClAAF-ApErAAGAAABOAAEoAABAApJZAAAsAAF0AqqBAqJfApkhApPRAAC8ApRZAAE4ApTVAAGcApjPApWbAAGeApYXAAGgApadAAGiApcjAAGIApelAAGMApgpAAGKApirAAGOAABOAAAWApyZApnRAADgAptPApqVAADcApsbAAAEAAF2ApvpAAFkApxVAADcAAAWAqIRAp1pAAGKAqFPAp4VAAFmAp6XAAE0Ap8bAAGEAp-dAAGGAqAjAAGIAqClAAGMAqErAAGOAABOAqHjAAGIAAEoAAF0AqjRAqMZAADgAqihAqfPAqQVAAFmAqSbAAGEAqUXAAE0AqWdAAGGAqYjAAGSAqalAAGWAqcpAAGUAqerAAGYAABOAqhXAAE0AAGQAABAAqpZAqmVAADcAqobAAAEAAEkAACGAAAAAsHhAsGRArlDArIfAqxBAAA6AqzZAAA-ArFPAq2jAABQAq4pAABWAq6VAABcAq8XAABUAq-bAAHaArAdAABYArClAABaArErAABSAABOArHVAABcAAESArUZArRPArMBAADgArOVAADcArQbAAAEAAHWArTbAAAEAAHWArePArZBArYbAAGEAAHWArbjAABQArdpAABWAAHUArkbArhBAAGEArjpAABWAAHUAAHWAsFBAroZAADgAsCfAr7PArspAAGKAruVAAFmArwXAAE0ArybAAGEAr0dAAGGAr2jAAGIAr4lAAGMAr6rAAGOAABOAr9bAAGEAsBVAsAjAAGIAAHYAABMAsEbAAGEAAHWAAAAAAAIAsTZAsSRAsLVAADcAsNBAADgAsRPAsQbAAAEAAA4AAESAAAIAAEOAtEZAsXbAAAEAs3RAssTAsjhAscVAADcAsefAAC8AsiBAshDAAA8AAGaAADKAsrfAsmVAADcAsqBAspDAAA8AACEAAF4AABAAs2hAs1fAswVAADcAs0BAszDAAA6AAAuAABGAAHWAAA4AtDfAtCTAtBhAs8VAADcAtABAs_DAAA6AAGkAAEyAAF2AAAIAAEkAtgRAtTTAtOfAtJhAAC8AtNBAtMDAAA8AACEAAF4AtSDAtRBAAA8AADKAAGaAtfhAteBAtdDAtYfAAA6AtcbAtbpAAHeAAHUAAHWAAAsAAHcAAEOAtqfAtpTAtohAtnBAtmDAAA6AADYAADgAAF0AAAIAACGA2ZHAw0RAuLfAt-nAtxbAADoAtzZAACGAt9TAt2hAAC8At6PAt5pAABgAAFeAt8VAAAQAAAYAACIAuKhAuBTAAC8AuFPAuEbAADoAAAwAuJZAuIbAAAMAAAwAACIAAB0AwZTAvohAu3DAuQBAAA8AugZAuTnAAEOAuVpAAFQAuXbAAAMAudPAuaVAAAQAucFAAAsAADKAufjAAFOAAAeAu0PAujVAAAQAulbAADoAunpAAFQAuzFAuqXAABkAusdAABmAuujAAFOAuwlAAFSAuyrAAFUAABOAAFkAu2VAAAQAADmAvbPAu6VAAAQAu8bAADoAu-pAAFQAvaFAvNBAvCZAADgAvEXAABkAvGdAABmAvIjAAFOAvKlAAFSAvMrAAFUAABOAvZnAvQXAABkAvSdAABmAvUjAAFOAvWlAAFSAvYrAAFUAABOAACkAAACAvlZAvenAAEOAvgbAAAMAvipAAFQAvkjAAFOAAAeAvnVAAAQAADmAwABAvrDAAA8Av_FAvuZAADgAv4PAv3nAvybAABEAv0VAAAQAv2pAAGqAAFeAAB0Av-nAv7bAABEAv9VAAAQAAAYAAB0AAACAwYnAwHZAwGDAwFFAAAsAAC4AAA6AwTPAwSFAwLVAAAQAwRDAwObAAAuAwQpAAFiAAFeAAA6AAC4AwXDAwWVAAAQAADmAAA6AAB0AwzZAwcbAAAMAwynAwfVAAAQAwvhAwoDAwjBAAEUAwlpAAHKAwnFAACEAAHQAwuFAwrBAADgAwtpAAHKAAHSAAACAwxpAAHKAAHMAAAwAACIA0ifAyhBAx-hAxtTAw6DAAA6AxMnAw9bAAA4Aw_ZAAEOAxFPAxCVAAEQAxEFAADKAAACAxLVAxIpAABgAxKFAADKAAACAAAYAxgPAxPpAABgAxRjAABoAxfFAxUbAAE-AxWVAAEQAxYXAAFAAxadAAFCAxclAABeAxerAABiAABOAAACAxmZAxjpAABgAxljAABoAADSAxsVAxpjAABoAxrpAABgAADSAADmAxvDAAA6Ax9FAxynAADKAx4PAx3ZAx2bAAAGAAAwAACIAx8ZAx7bAAAGAAAwAACIAAACAygnAyNZAyCFAADKAyMDAyFTAADeAyHjAABoAyLVAyKbAAFoAAG8AAG-AAACAyfTAyUPAyRbAAFoAyTpAABgAAFeAyWFAADKAyeDAyZbAAFEAydVAycpAABgAAFeAAAYAAACAACIAAB0A0BTAzihAzFPAymbAAE-AyyZAyppAABgAyrnAAEOAytVAAEQAyxDAywFAAAsAAEyAAE6Ay0VAAEQAzEDAzDFAy4XAAFAAy6dAAFCAy8jAABoAy-lAABeAzApAABgAzCrAABiAABOAADgAAAcAzTnAzIZAAEOAzKbAAA4AzSVAzNpAABgAzRDAzQFAACEAADgAAAcAAAYAzbZAzWbAAE-AzYpAABgAzajAABoAAAeAzhVAzejAABoAzgpAABgAADSAADmA0AnAztZAzmbAAFoAzojAABoAzsDAzrFAAAsAAFqAAG4Az1PAzwbAAFoAz0DAzzpAABgAAFeAAAcAz_DAz-FAz5bAAAuAz9VAz8pAABgAAFeAAAYAADgAAAcAAB0A0hZA0QnA0PFA0ODA0HhAACEA0JjAABoA0NVA0MbAAFoAAG8AAG-AAA8AAC-A0ghA0ZPA0YDA0XbA0WFAAEmAAC-AAAwAAA8A0fbA0eDA0dFAAEmAAC-AAA8AAAwAAB0AACIA1ynA1ZhA1CTA01DA0sBA0pbAAA4A0rpAAFYAAG0A0uZAAEOA00pA0xVAAEgA0zFAACEAADgAAFsA03ZAAEOA1BpA06VAAEgA1APA0_BA0-FAAGqAAACAAAcAADmAAFsA1SBA1JDA1GpAAFYA1IbAAC6AAG0A1RZA1QFA1NbAAAGA1PpAAGqAAG0AAACAACIA1YZA1XDA1WFAACEAAC-AAA8AACIA1xZA1qBA1pTA1iDA1fbAAC2A1hpAAFWAAG0A1oFA1lbAAAGA1npAAGqAAG0AAACAAC8A1wDA1vTA1uFAAAsAAC4AAC8AAA6AABCA2YhA2XTA2IBA17DA16ZA15bAAC2AAEkAACGA1_pA1-ZAAG6AACGA2HbA2GZA2FVA2EFAAAGAAACAADUAACGAAEkA2WZA2LpAAG6A2VVA2UbA2TDA2QjAAG8A2SFAAAsAADKAACkAAEkAADUAACGAADMAAB0A35nA2-ZA2tRA2efAACGA2shA2hTAAEOA2nBA2kDAAEUA2mFAADgAAACA2rDA2qFAACEAAAiAAAAAABAA29TA2whAAEOA28fA23BA20FAADKA22DAADeAAACA27DA26FAAAsAAAiAAAAAABAAAAIA34TA33RA3cfA3DhAAC8A3RFA3GbAAEkA3KVA3JpAADUAAFeA3QPA3NBAADKA3PDAADQAAAAAAAYA3bpA3UVAADUA3aPA3ZBA3YDAAA8AAACAAAiAADmAAFeA32hA3rFA3gbAAA4A3kVA3jpAAEgAAGyA3qPA3nBAAEiA3pDAACEAAAAAAAYA31pA3uVAAEgA30PA3zBA3yDAAA8AAACAAAiAADmAAGyAABAAABIAACIA4RRA4QfA4PhA3-TAAC8A4OZA4FBA4CDAAA6A4EFAADgAAACA4NbA4IpAAFsA4MDA4LFAAA-AAAiAAAAAAAwAACIAAB0AAA2A4rfA4qTA4phA4oZA4jBA4YpAAG6A4ePA4bDAAA6A4dFAAE4AAACA4iVA4hjAAG-AADSAAAWA4nFA4mDAAAsAAAAAAAiAABIAAB0AAAIAAA2BVaJBDvLA7CHA5jnA5MRA4zfAAA2A41TAAAIA43hAAB0A45ZAABIA4_BA48FAAAiA4-DAAAAAAAsA5LpA5GPA5DVAAAWA5FjAADSAAG-A5KDA5JFAAACAAE4AAA6AAG6A5OfAAA2A5QhAAB0A5iTA5TZAACIA5dBA5WbAAAwA5cpA5ZDAAAAA5bFAAAiAAA-AAFsA5hDA5gFAAACAADgAAA6AAC8A6fZA5mTAACIA5oRAABIA6EfA5rhAABAA53FA5upAAGyA52VA5xPAADmA5zBAAAiA51DAAACAAA8AAEgA6DbA6AVA57PAAAYA5_BA5-DAAAAAACEAAEiA6CpAAGyAAEgAAA4A6ehA6RFA6IpAAFeA6QVA6LPAADmA6NBAAAiA6PDAAACAAA8AADUA6dbA6aVA6VPAAAYA6ZBA6YDAAAAAADQAADKA6cpAAFeAADUAAEkAAC8A6xRA6iTAAAIA6whA6lfAABAA6rBA6oDAAAAA6qFAAAiAAAsA6vFA6uDAAACAADeAADKAAEOA7BfA60hAABAA7ATA67BA64DAAAAA66FAAAiAACEA6_DA6-FAAACAADgAAEUAAEOAACGBAoRA87fA7snA7HhAAB0A7JTAADMA7ZBA7MZAACGA7YpA7PVAADUA7RbAAEkA7TDAACkA7XjA7WFAADKAAAsAAG8AAG6A7nDA7kpA7dbAAEkA7fZAACGA7hVAADUA7jFAAACAAAGA7mZAACGAAG6A7pZAACGA7rbAAEkAAC2A8GhA7vZAABCA73BA7yDAAA6A70TAAC8A72FAAC4AAAsA75TAAC8A8BDA78FAAACA8AbA7_pAAG0AAGqAAAGA8FbA8EpAAG0AAFWAAC2A8eTA8PBA8KZAACIA8MDAAA8A8OFAAC-AACEA8ZDA8SZAACIA8UFAAACA8YbA8XpAAG0AAGqAAAGA8dpA8cbAAG0AAC6AAFYA8sDA8rZA8ipAAFsA8qVA8lPAADmA8nBAAAcA8pFAAACAAGqAAEgAAEOA82BA81ZA8wpAAFsA80VA8zFAADgAACEAAEgAAEOA86bA85pAAG0AAFYAAA4A-9BA9eTA8_ZAACIA9RnA9ChAAB0A9KPA9FbAAAwA9HDAAA8A9JFAAC-AAEmA9MDAAA8A9ObAAAwA9QFAAC-AAEmA9TFAAC-A9VDAAA8A9dhA9cjA9ZVAAG-A9bbAAG8AAFoAABoAACEA9-hA9hnAAB0A91ZA9uPA9lDAAAcA9nFAADgA9tbA9qVAAAYA9spAAFeAABgAAAuA90bA9xDAAAcA9zpAAFeAABgAAFoA99bA98jA95DAAG4A97FAAFqAAAsAABoAAFoA-cPA-PnA-IZA-DVAADmA-HjA-GpAADSAABgAABoA-ObA-NpA-MjAAAeAABoAABgAAE-A-bZA-abA-TVAAAYA-ZpA-WDAAAcA-YFAADgAACEAABgAAA4AAEOA-8bA-xZA-wVA-hDAAAcA-jFAADgA-vXA-udA-tjA-slA-rpA-qrAABOAABiAABgAABeAABoAAFCAAFAAAEQA-7pA-6nA-5VA-2DAAE6A-4FAAEyAAAsAAEQAAEOAABgAAE-A_hhA_AnAAB0A_UZA_DTAACIA_PPA_OFA_HDAAACA_NbA_KVAAAYA_MpAAFeAABgAAFEAADKA_TbA_SpAAFeAABgAAFoA_gFA_XDAAACA_fTA_ejA_bVAAG-A_dbAAG8AAFoAABoAADeAADKA_zTA_yDA_lFAAACA_xnA_sPA_pZAACIA_rbAAAwAAAGA_uZAACIA_wbAAAwAAAGAADKAAA6BAnDBAWnBADPA_-ZA_5VAADmA_9jA_8pAADSAABgAABoBACpBABjAADSAABoAABgBAVpBAUjBAHFAAACBATbBASVBARXBAQdBAPlBAOrAABOAABiAABeAAFCAAFAAAEQAAE-AABoAABgBAmbBAlZBAgPBAbVAAAYBAfpBAeFAAACAADKAABgBAkVBAjFAAACAADKAAEQAAEOAAA4AAA6BDSfBBFTBAsZAACIBBEbBAvnAAAwBBDVBA0hBAzpAAHMAAHKBA8DBA3FAAACBA7BBA6pAAHSAAHKAADgBBCBBBBpBBAFAAHQAACEAAHKAAEUAAAQAAAMBB3hBBgBBBJnAAB0BBbZBBQPBBNDAAA6BBPVAADmAAAQBBSFAAC4BBaVBBVDAAA6BBZbBBYpAAFeAAFiAAAuAAAQBBdDAAA6BBfFAAC4AAAsBB2DBBjFAAACBB1ZBBsPBBnnAAB0BBrbBBqVAAAYAAAQAABEBBunAAB0BB0bBBzVBBypAAFeAAGqAAAQAABEAADgAAA8BCpDBCGPBB9ZBB8VAADmAAAQBCFnBCEbBCDpBCCjAAAeAAFOAAFQAAAMAAEOBCoVBCnbBCmpBCLFAAACBCZBBCOnAACkBCYXBCXdBCWjBCVlBCUrAABOAAFUAAFSAAFOAABmAABkBClZBCkXBCjdBCijBChlBCgrAABOAAFUAAFSAAFOAABmAABkAADgAAFQAADoAAAQBDRBBDCZBCvPBCuVAADmAAAQBDBVBDAbBC_pBC0FAAFkBC-XBC9dBC8jBC7lBC6rAABOAAFUAAFSAAFOAABmAABkAAFQAADoAAAQBDQnBDPpBDObBDJPBDIjAAAeAAFOBDNVBDMFAADKAAAsAAAQAAAMAAFQAAEOAAA8BDgnBDVhAAB0BDfTBDcPBDZZAACIBDbbAAAwAAAMBDebAAAwAADoAAC8BDubBDtZBDkTAACIBDshBDpPBDoVAAAYAAAQBDrpAAFeAABgAAC8AACGAADoBNxHBJqnBFJFBEaZBD_RBD2fAACGBD4TAAAIBD6hAAF0BD8BAADgBD-DAADYAAA6BENTBEChAAEOBEEBAAHcBEGDAAAsBEMfBEJbAAHWBELpAAHUAAHeAAA6BETfBEQDAAGaBESBAADKAAA8BEZhBEWBAAF4BEYDAACEAAA8AAC8BFIbBEpRBEefAAEkBEgTAAAIBEihAAF2BEoVBElBAAEyBEnDAAGkAAA6AADcBE1TBEshAAA4BEufAAHWBE0VBExBAABGBEzDAAAuAAA6AADcBE_hBE4fAABABE-VBE7BAAF4BE9DAACEAAA8AADcBFHVBFGfBFDBAADKBFFDAAGaAAA8AAC8AADcAAAEBGzTBFYhBFNZAAEOBFPRAAAIBFXVBFWBBFTPAAESBFVbAAA4AAAEAADgAADcBFaRAAAIBF8DBFdBAAAABF7ZBFifBFhbAAHWAAGEBFqPBFpbBFmVAABMBFojAAHYAAGIAAGEBF6pBF5VBF4XBF3bBF2dBF1jBF0lBFzrAABOAAGOAAGMAAGIAAGGAAGEAAE0AAFmAAGKAADgBGafBGPZBGGPBGBbAAHWBGFBBGEpAAHUAABWAAGEBGMBBGLjBGKpAAHUAABWAABQBGObAAHWAAGEBGTPBGSbAAHWAAAEBGZBBGYVBGXbAAHWAAAEAADcAADgBGyBBGxZBGgPBGfVAAESAABcBGwjBGvpBGuVBGtXBGsbBGrdBGqlBGprAABOAABSAABaAABYAAHaAABUAABcAABWAABQAAA-AAA6BIVDBG2BAAAABHYfBG_RBG6ZAACGBG-VBG9bAAEkAAAEAADcBHXZBHChAABABHGPBHFXAAGQAAE0BHWVBHVbBHUXBHTdBHSjBHRlBHQpBHPrAABOAAGYAAGUAAGWAAGSAAGGAAE0AAGEAAFmAADgBH-hBHxZBHcRAAF0BHwpBHhPBHgjAAEoAAGIBHvVBHuXBHtbBHsdBHrjBHqlBHprAABOAAGOAAGMAAGIAAGGAAGEAAE0AAFmAAGKBH9RBH4PBH3pBH2VAAAWAADcAAFkBH8VBH7bAAF2AAAEAADcAADgBIURBITZBISVBIDPAAAWBIRbBIQXBIPdBIOjBINlBIMpBILrAABOAAGOAAGKAAGMAAGIAAGiAAGgAAGeAAGcAAE4AAC8BIzhBIaRBIZZAAF0AAAsBIcfAABABIyBBIxZBIwpBIvjBIiPAAEoBIuVBItXBIsbBIrdBIqlBIprAABOAAGAAAF-AAFMAAFKAADiAADkAAF6AAF8AAAsAAA8BJPRBI4fBI3ZAACGAAAsBJOBBJNZBJMjBJLVBI-PAAAWBJKXBJJbBJIdBJHlBJGpBJFrAABOAABSAABWAABaAAFMAAFKAADiAADkAABQAAAsAAA6BJpfBJoBBJnZBJmjBJlVBJYPBJXXAAGQAADiBJkXBJjbBJidBJhlBJgpBJfrAABOAABSAABWAABaAAFMAAFKAADiAADkAABQAAAsAAA8AAC8BLMfBKJZBJwTBJvpAAHUAABwBJyhAABABJ-FBJ9pBJ8bBJ3RAAFsBJ5DAAGsBJ7BAAFkAAA8AAAOAABwBKIDBKHbBKGpBKDRAAFsBKFBAAAAAAEiAABwAAAOAACEBKfPBKMhAABABKeTBKPRAAAIBKXBBKSDAAAABKWFBKVVAAESAADcAACEBKdFBKcbBKbVAAESAADcAAAEAADgAAEOBLLbBKihAABABLKTBK3DBKmRAAAIBK2VBKpBAAAABK1dBK0rBKzXBKyjBKxlBKwpAABOAABwAABsAABqAADaAAAmAAAgAADcBLJFBLIVBLHpBK8RAAAIBLGdBLFrBLEXBLDjBLClAABOAABsAABqAADaAAAmAAAgAABwAADcAACEAAEOAAAEBMqRBLPTAAAIBMLFBLoZBLTDAADYBLVBAADgBLnVBLYPAAAWBLmbBLljBLkXBLjdBLilBLhpBLgrAABOAAAoAABwAABsAAAkAADqAABqAAAOAADsBLuPBLthBLsVAAAWAADcAAEOBMKbBMJVBMIpBMHdBMGrBL9BBL2DAAAABL8XBL7jBL6lAABOAABsAABqAADaBMFDBMEXBMDjBMClAABOAABsAABqAADaAADeAAAmAAAgAABwAADcAAAEBMPDBMOBAAAAAADKBMphBMoBBMnbBMWPBMVVAAAWAADkBMmZBMldBMkjBMjVBMiXBMhlBMgpBMfrAABOAAAoAABwAABsAADiAADkAABqAAAkAAAsAAAOAADKAACEBNgFBNfZBNebBM9TBM8VBMxPAABMBM7jBM0hAAG8BM6dBM3BAAHcBM5DAAAsAAA6AAAkAABqAADWBNdVBNEPBNBDAADOBNDBAACoAAA8BNcdBNbjBNQBBNPXBNOlBNNpBNMrAABOAAAoAABwAABsAABuBNaDBNZXBNYlBNXpBNWrAABOAAAoAABwAABsAABuAAA8AABqAAAkAADWAAAOAACGBNwBBNjDAAAABNvTBNuhBNtVBNsbBNrZBNqjAAG8AABqAACGAAAOAADWAACEAADQAADKBQ7RBOSfBN5nBN2ZAACGBN4bAAEkAAAEBN9ZBN8pAAFsAABwBORbBOOhBOLPBOCTAAC8BOIDBOFBAAA6BOHpAAG0AABwBOKpAAG0AABwBONpAAG0AABwBOQpAAG0AABwAAAEBQ6nBQBZBPIhBOXTAAEOBOvBBOaDAAEUBOcFAADgBOujBOtpBOgPAAEoBOsVBOrXBOqbBOpdBOolBOnrAABOAABiAABeAAFMAAFKAADiAADkAABgAABoBPHFBOyDAACEBPGpBO3PBO2jAAEoAABoBPFVBPEXBPDbBPCdBPBjBPAlBO_rAABOAABiAABeAABoAAFIAAFEAAFGAAEMAABgAAAiBPoFBPPTBPMDAAAsBPOBAADgAAA6BPRBAADgBPnDBPmjBPXPBPWpAAEsAABgBPlVBPkXBPjbBPidBPhlBPgpBPfrAABOAABiAABgAABeAAFCAAE-AAFAAAEQAABoAAA6BQADBP_BBPsTAAA8BP-jBP9pBPwPAAEqBP8VBP7XBP6bBP5dBP4lBP3rAABOAABiAABeAAFCAAE-AAFAAAEQAABgAABoAAAiAAEKBQfTBQIhBQHVBQGpAAEgAABgAADcBQaFBQPPBQOpBQNVAAESAADcAABgBQZVBQUBBQTbAAEyAAAEBQYDBQXbAAAuAAAEAAA6AADcBQeBBQdDAAA8AAEKAAAiBQ5hBQ0BBQnDBQmbBQlpAAHeAABgAAAEBQzFBQuPBQtpBQsbAAEyAAAEAABgBQyVBQxbAAEyAAAEAADcAAAsBQ4DBQ3FAACEAAAiAADIAAEuAAA2BULnBUKZBSdTBRAhAAEOBRuFBRDDAAAsBRZBBRGfAADKBRYVBRJPAAESBRXbBRWXBRVdBRUjBRTlBRSpBRRrAABOAABiAABgAABeAABoAABmAABkAADoAAAQBRtfBRsVBRrbBRePAABMBRqXBRpdBRojBRnlBRmpBRlrAABOAAHgAAHmAAHiAAHkAABmAABkAADoAAAQAAA6BScBBSHfBRyDAADeBR2PBR1VAAESAAAQBSGVBSFjBSEXBSDbBSCdBSBlBSApBR_rAABOAABSAABWAABaAABmAADoAABkAABQAAAQBSbDBSaVBSLPAAESBSZbBSYXBSXdBSWjBSVlBSUpBSTrAABOAABiAABgAABeAABoAABmAABkAADoAAAQAAEKAAAiBTZhBS-FBSlfBSiBAADKBSkDAACEAAA8BSnDAACEBS9BBS8pBStPBSsjAAEoAABoBS7VBS6XBS5bBS4dBS3jBS2lBS1rAABOAABiAABeAABoAABmAADoAABkAAAQAABgAAA8BTYDBTXBBTCfAAA6BTWpBTHPBTGjAAEoAABoBTVVBTUXBTTbBTSdBTRjBTQlBTPrAABOAABiAABeAABoAABmAADoAABkAAAQAABgAAAiAAD2BUJfBTyBBTdFAADKBTxDBTwVBTvbBTiPAAGmBTuXBTtdBTsjBTrlBTqpBTprAABOAAFUAAFQAAFSAAFOAABmAABkAADoAAAQAAD2BUIDBUHFBUGVBUFbBT4PAADOBUEXBUDdBUCjBUBlBUApBT_rAABOAAFUAAFQAAFSAAFOAABmAABkAADoAAAQAAAiAAA8AAC8AABIBVZfBVYbBUpTBUoZBUTPBUSVAABMAAAQBUXhBUWpAAG6AABwBUhDBUgVBUfpBUcBAAHSBUeFAAAsAAAiAABwAAAQBUnBBUmFBUlpAAFkAABwAACEAAHCAABIBVXhBVWZBVFDBU0PBUvBAAA6BUzFBUyVAADOAAAQAAAiBVEVBU3BAAA6BVDdBVCpBVBXBVAjBU_lBU-rAABOAAAoAABsAABqAABkAABwAAAkAAAQBVVFBVMPBVLpBVKBAAFkAAA8AABwBVUVBVTdBVSpBVRBAAFkAAA8AABwAAAkAAAQAAD2AABIAAHIAAAOAAA2BkqTBbthBXEnBWTRBVgfAAC8BV4LBVjHAAHIBVtDBVmZAAEOBVobAAA4BVqBAAA8BVsFAACEAAAGBV3BBVwZAAEOBVyFAAEiBV2pBV1VAAEgAAD6AABgAAAABV6ZAAEOBWCBBWBVBV-DAAA8BWAFAAEiAAACAADcBWKFBWFDAACEBWJVBWIpAAEgAAFwAADcBWSDBWRHBWQVBWPpAAEgAAFkAADcAAAiAAACBWVZAAEOBW_HBW0LBWjDBWafAAA2BWipBWdVAAEgBWfFAACEBWhBAAHCAADgAAFsBWtBBWmfAAA2BWspBWpVAAEgBWrFAAAiAAD6AAFsBWvfAAA2BWzpBWyVAAEgAAAyAAEaBW6BBW5VBW4bAAA4AAAEAADcBW-DBW9FAACEAADgAAAcBXDLBXCbAAA4AAAMAABIBaELBYNfBXIRAAC8BXgHBXLZAAEuBXRDBXOBAAA6BXQFAAEKAADgBXZBBXUFAAAiBXYVBXXjAAG-AACWAAD6BXfFBXeVBXdjAAG-AAEcAAAyAADgBX0DBXtZBXsVBXlPAADmBXnpAAG6BXpBAAA6BXrFAAAsAAGqAAAQBXzbBXyVBXxpAAHMAAHKAAAQAAAMBYMBBYBFBX4ZAAE4BYAVBX_bBX8jAAG8BX-pAAHMAAHKAAAMAAAQBYLZBYGPBYFVAADmAAAQBYKVBYJpAAG6AACYAAAQAADYAAAABY9DBYgRBYVHBYSBAAA8BYUFAAD2AADKBYXBAAA8BYfFBYejBYbPAAG2BYdbAAG8AAFoAABoAADKBYyHBYxZBYuVBYlPAADmBYnpAAG6BYtbBYqBAADIBYsFAAAsAADKAAEkBYwpAAG6AADUAACGBY8bBY7ZBY6VBY3PAAAYBY5pAAG6AABgAAAQAACGAADoBZnBBZOHBZBFAAAiBZHZBZERAABIBZGpAAG6AACYBZNRBZMVBZLjAAG-AACWAAD6AACGBZaRBZZFBZSZAADgBZYjBZVVAAG-BZXbAAG8AAFoAABoAAGaBZmZBZlbBZkVBZfPAAAYBZjFBZijAAG8AABoAAGaAAAQAADoAACGBZ9RBZ8HBZxPBZsZAABIBZwFBZvVAAAWAAD8AADKBZ7FBZ6jBZ5pBZ2VAAG-BZ4ZAABIAAD8AACUAACKAADKAAAABaDZBaCHBaBpAAG6AACUAAAAAACGBa6fBaHRAAC8BadZBaMBBaLpAAG6AABwBaWFBaPDAAAsBaVVBaUbBaTjAAG8AABqAAAOAAAyBacbBabDBaapAAG6AABwAAACAAAOBarDBaqHBajPBaiVAAEQAADcBapVBaobBanjAAG8AABqAAAEAADcAABIBa5BBa4HBaxPBawVAAEQAADcBa3FBa2VBa1jAAG-AABqAADcAAACAABIAAAcBbeRBbNDBbMHBa_BAAA8BbDZBbCFAAAsAADKBbHPBbGVAAAWAADcBbLVBbKjAAG-AABqAADcAAA2BbdBBbcFBbRZAADgBbbHBbWPBbVVAAAWAADcBbaVBbZjAAG-AABqAADcAAA2AAACAACkBbsHBblBBbkZBbjpAAG6AABwAACGBbrDBbqFBbpZAAAsAACGAADKAACkAAA2BhznBe-fBcTRBbyZAACGBcILBb1HAAA2Bb_DBb4bAAEkBb-pBb7BAAA8Bb9FAADQAAAGAAB6BcHBBcCFAADKBcGpBcFVAADUAAD6AAB6AAAABcMDBcLbAAEkAAAEBcSFBcRpBcQVAADUAADcAAB6AAACBdjHBcWLAAA2BdIZBcxDBcaBAADeBccFAAAsBcgPBcfXAAGQAAE0BcwjBcvVBcuXBctbBcsdBcrlBcqpBcprAABOAAB2AAB6AAB8AAGGAAGEAAE0AAFmAACABdHFBc0BAADKBdGbBdFVBc4PAAGCBdEXBdDdBdCjBdBlBdApBc_rAABOAAB2AAB6AAB8AACAAACMAACOAAAyAAHOAAACBdeDBdTPBdOBBdNVAAEMAADcBdSFBdRbAAAuAAAEAADgBddVBdcpBdXBAAHSBdbFBdabAAAuAAAEAADgAAB6AADcBdiBBdhFAADKAAACAAAcBeXDBeGZBdvPBdqLBdpVAADmAAAQBdsFAAAsBduBAADeAAAiBdxFAAAsBdzBAADeBeFLBeEVBeDXBeCbBeBdBeAjBd_lBd-pBd9rAABOAAB2AAB6AAB8AACAAABmAADoAABkAAAQAAAiBeWLBeVbBeMPBeLjAAAeAACABeUVBeTpBeQBAAHSBeSFAAAuAADgAAB6AAAQAAAMAABIBe9BBe4LBejPBeeZBedVAADmAAAQBeibBehFAADKAADYAAAMBelFAADKBe3ZBe2VBe1XBe0bBezdBeyjBexlBewpBevrAABOAAB2AAB6AAB8AACAAABmAADoAABkAAAQAADYBe8ZBe7FAADKAAACAABIAAAABgIRBgHHBfsLBfVPBfEZAABIBfMBBfHFAAAiBfJVAAAWBfLDAAA8AAD6BfUDBfPbAAAqBfTpBfSFAAD2AAHEAAB6AAA6BfhDBfYFAAD2BfaBAAA8BfgpBfdbAAAqBffZAABIAAHEAAB6BfrBBfkFAAAiBfmZAABIBfqVBfppAAHGAAB6AAD6AAA6BgCFBfzZBfwBAADgBfyDAAAsAAA6Bf3PBf2VAAAWAADcBf7BBf6bAAEyAAAEBgBDBgAVBf_bAAAuAAAEAADcAAA6BgGDBgFBAAA8AAC4AAACAABABhyHBg_DBgmLBgRPBgQbBgPVAAAaAADEAAHABglpBgkXBgXFBgWbAAAuAAHABgjbBgiVBghdBggjBgflBgerAABOAAB2AAB8AACAAAB4AADEAAHAAAB-AAB6Bg-ZBgpFAAAsBg9BBg8VBgtPAAEMBg7XBg6bBg5dBg4jBg3lBg2pBg1rAABOAAB2AAB6AAB8AACAAAB4AAHAAAB-AADEAAC4AABCBhxBBhaLBhHPBhGVBhFbAAAaAAHAAADEBhZpBhYXBhLFAAAiBhXVBhWbBhVdBhUjBhTlBhSrAABOAAB2AAB8AACAAAB4AAHAAADEAAB-AAB6BhwFBhvZBhuVBhtbBhgPAAAUBhsXBhrdBhqjBhplBhopBhnrAABOAAB2AAB6AAB8AACAAAB4AAB-AAHAAADEAABCAAACAAA6AABABkpLBjoDBiPRBiEHBh5ZAABIBh7BAAA8Bh9FAAD2BiDfBiCpBiBVAAFaAAEGAAB6AADKBiOfBiJZBiIpAAFsAAB6BiNpBiMVAAFaAAEGAAB6AABABjRfBi-HBihZBiePBiVBAADIBidbBiYVAAAYBiaFAAAsBicpAAGyAAB6AAE2BigpAAGyAAB6BipBBioVBilPAAEMBinpAAHSAAB6AAEGBi9FBi8jBi7bBiuPAAEIBi6VBi5XBi4dBi3lBi2pBi1rAABOAAB2AAB6AAB8AAECAAEEAAEGAAE2AACAAADgBjQZBjFPBjEbBjDVAAAYAAAQAADoBjPbBjOVBjNpBjKBAAHSBjMFAAAsAAF4AAB6AAAQAADoAAF0BjnHBjmZBjZPBjYbBjXVAAAYAADEAAEkBjlbBjkdBjjpBjiXBjfBAADIBjhFAAAsAADKAAB-AAB6AAB4AAEkAACGAABABkKBBkJFBj2RBjtZAADgBjvHAAAiBj1fBj0pBjzVAAFaAAEGAAB6AABABkGfBj5HAAAiBkFZBkAPBj_bBj-VAAAYAAAQAADoBkEbBkDpAAFkAAB6AADoAAF0BkIHAAAiAABAAACEBkofBkXRBkWHBkPZAABIBkVFBkUpBkTVAAFaAAEGAAB6AACEAAAABknHBkmZBklFBkgPBkfbBkeVAAAYAAAyAAE2BkkbBkjpAAGyAAB6AAE2AACEAAEUAAAAAAA6AAB0Bu8hBr1ZBoQRBlXfBkwnAACGBlSLBk5FBk0BAADgBk2HAABIBk4DAAA-AAAABlFDBlEVBk9pAAFaBk_PAADmBlBBAAA6BlDHAABIAAGqAADGBlLPBlKbBlJpAAFsAACYAAAuBlNHAABIBlRBBlQpAAFsAACYAAAABlWbBlVpAAFsAABwAAAOBm3LBlaHAABIBlwPBllnBlgBBlfVAADmAADGBlkDBljVAADmAADGAAAABlvbBlqBBlpVAAAYAADGBluDBltVAAAYAADGAAAAAAEeBmSBBmHnBmGVBl1DAAEUBmFbBl4FAADgBmEXBmDdBmCjBmBlBmApBl_rAABOAABiAABgAABeAABoAACsAACyAAEeAADGBmRbBmODBmNVBmMjAAFgAABoAADGBmQFAADgAAGaAAEeBm2DBmlnBmkVBmjXBmibBmhdBmgjBmflBmepBmdrAABOAABiAABgAABeAABoAACsAAEeAACyAADGBm1bBm0VBmzpBmyXBmxdBmwjBmvlBmurAABOAABiAABeAABoAACsAACyAABgAADGAAEeAAAABntnBm-BBm7DAAEUBm9FAADgAAACBnWDBnBFAACEBnVHBnUVBnFPAAAWBnTXBnSbBnRdBnQjBnPlBnOpBnNrAABOAAGOAAGKAAGMAAGIAACsAAEeAACyAADGAAAiBnsFBnrHBnqVBnbPAAAWBnpjBnoXBnnbBnmdBnllBnkpBnjrAABOAAFyAAFwAACQAACsAAEeAACyAACKAADGAAAAAAACBoLDBoKbBnzBBnyjAAG4AABqBoJFBoIHBn5PBn4VAAAWAADGBoHVBoGdBoFjBoEXBoDlBoCpBoBrAABOAAAoAABwAABsAACyAABqAAAkAADGAAA2AADKAAAOBoPBBoOFAADgAAACAACkBp4fBp3HBpALBojPBoWnAAA2BocDBoZFAAEKBobVAADmAADGBoiBBofFAAAiBohVAADmAADGAAA8BoxDBomBAAA6BowVBopFAAEKBornAAA2BovbBoupAAGyAAGwAAEeAADGBo_BBo0FAAAiBo2nAAA2Bo-VBo9bBo8dBo7pAAGyAACYAACcAAAuAADGAAA8BpMnBpHFBpEBAADKBpGDAACEAAA8BpLDBpKBAAA6AAC-AAACBpqDBppbBpWPBpRBAAA6BpVFBpUVAAGuAADGAAC-BpYBAAA6BpoFBpnVBpmdBpljBpkXBpjlBpipBphrAABOAAAoAABwAABsAACyAABqAAAkAADGAAC-AAAOBp2FBp1bBp0BBpxPBpwVAACoAADGBpzpAAFkAABwAAA8AAAOAAACAAAIBrWnBrVHBqmLBp_PBp-VAADmAADGBqTBBqSVBqRbBqEDAAHCBqQXBqPdBqOjBqNlBqMpBqLrAABOAACwAACuAAC0AACqAACsAACyAAEeAADGBqlDBqkVBqjbBqiXBqhdBqgjBqflBqepBqdrAABOAACwAACuAAC0AACqAACsAACyAAEeAADGAAA8Bq-DBqpFAACEBq9BBq8VBq7bBquPAADCBq6XBq5dBq4jBq3lBq2pBq1rAABOAACwAACuAAC0AACqAACsAACyAAEeAADGAAC-BrUBBrTFBrSVBrRbBrEPAAAUBrQXBrPdBrOjBrNlBrMpBrLrAABOAACwAACuAAC0AACqAACsAACyAAEeAADGAAACAAA8AAAIBr0LBrzHBruDBrdPBrcVAADmAADGBrtVBrsbBrrdBrqpBrpXBrojBrnlBrmrAABOAACwAAC0AACqAACyAACuAACmAAEeAADGBryBBrxFAAAiAADQAAA8AAAIAADMBu7LBt0DBtDHBsYnBsFPBsEbBr9RAAAqBr_fAAA2BsDpBsCjAAAeAACqAACuAABKBsHfAAA2BsLRBsKbAAAqAABKBsXpBsWbBsVVBsUrBsRBAAHCBsTFAACEAADgAACwAADGAABKAACuBsmfBslbBscBAAA6BskVBsjpBsgRAAFaBsiFAAEKAADgAAD0AADGAABKBtCRBtBbBsuBBstVBssjAAFgAADyAADGBsyPBsxVAAAWAADGBtAVBs_pBs-XBs9dBs8jBs7lBs6rAABOAADuAADwAADyAACsAACyAAD0AADGAABKAACGBtzRBtybBtLfBtInAAEkBtKpAAG0AAD0BtxpBtYPBtRnBtQjAAAeAABoBtXjBtUBAAG4BtWFAAG2AADKAABoBtaBAAHeBtinBthVBtgrBtfFAACEAAHcAABiAADGBtwVBtvXBtujBttlBtsrBtrFBtqdAABOAACsAADKAABiAABeAABoAACyAADGAABgAABKAAAIBugBBufFBt4HAAAiBueRBuDfBt8nAADKBuCbBuBVBuApAAFaAAD0AADGAABKBudbBuMPBuHnAAEyBuLpBuKVAAFmAADGAABgBucpBuPnAAEyBubVBuaXBuZjBuYlBuXrBuWdAABOAACsAABiAABeAABoAACyAADGAABgAABKAAAIAAAsBu6RBu5HBuunBulfAAA2BupPBuoVAAAWAADGButVBuspAAHGAAD0AADGBu4fBu3FBu2bBu1VBu0pAAFaAAD0AADGAABKAAAsAADeAAAAAAA8AACIBwSRBwFnBvGfBvBZAACGBvFLBvEbAAEkAABKAACIBwEHBvTLBvOPBvLZAABIBvNbAAAqAABKBvQZAABIBvSbAAAqAABKBwDZBvsFBvrVBvYBAADgBvqDBvbPAAAWBvpbBvoXBvndBvmjBvllBvkpBvjrAABOAAB2AAB6AAB8AACAAACsAACyAAEeAAA6AADGBwCDBwBBBwAVBvxPAAAWBv_bBv-XBv9dBv8jBv7lBv6pBv5rAABOAAB2AAB6AAB8AACAAACsAACyAAEeAADGAAC4AAACAACIAABABwRLBwQZBwJHAABIBwPfBwObBwNpAAFsAAB6AAA4AABAAAEOAAB0BxWfBxVHBxInBwXLAAA2BxHZBwwFBwbBAADKBwvVBwubBwfPAAGCBwtDBwsXBwrdBwqjBwplBwopBwnrAABOAAB2AAB6AAB8AACAAACsAACyAAA8AAEeAADGBxGDBxFBBxEVBxDbBw2PAAGCBxCXBxBdBxAjBw_lBw-pBw9rAABOAAB2AAB6AAB8AACAAACsAACyAAEeAADGAAC-AAACAACIBxULBxTZBxSbBxPPBxOVAAAYAADGBxRpAAGyAAB6AAA4AAEOAAB0AAAIAAC8"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07585
