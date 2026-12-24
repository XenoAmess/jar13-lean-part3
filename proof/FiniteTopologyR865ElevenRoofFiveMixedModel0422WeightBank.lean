module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0422

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1920, 1920, 1216, 2016, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [68, 72, 80, 129, 130, 132, 136, 144, 257, 258, 296, 304, 513, 514, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [68], [129], [72], [257], [130], [258], [513], [132], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3078, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18438, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49158, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33984, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3235, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33955, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨34448, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049792, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3728, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1050256, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1050165, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13056, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨3464, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2646, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21760, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1616, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨18624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1686, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨526528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2440, ⟨[(0,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39168, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨41104, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22040, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨26112, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1352, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨3173, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20622, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [72]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42064, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨197968, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨393299, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨208896, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨327720, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨393264, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨365664, ⟨[(3,5), (4,5), (2,7), (3,7), (0,9), (4,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨197376, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨254088, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13648, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨231048, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34184, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53384, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37000, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237704, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨200328, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨19024, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨526928, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨610304, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨24656, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨22664, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨218624, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨327821, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨49253, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨442453, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330891, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14984, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655440, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨589966, ⟨[(3,6), (4,6), (0,7), (4,7), (0,10), (3,10)], [72]⟩⟩,
  .edge ⟨589867, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨786435, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨615168, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591104, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨592008, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591917, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788485, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37776, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43520, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨1065152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21328, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨626688, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨592128, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨622637, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819205, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2704, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14736, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393365, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨12312, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨238848, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨219648, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1204224, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨679936, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1134592, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨1115392, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1181184, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656896, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨20552, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨27136, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨223368, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222464, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨603648, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨622728, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨450720, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨450565, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49315, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417795, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨447392, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨447237, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414467, ⟨[(2,6), (3,6), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨676608, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨688272, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨689032, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394024, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨340016, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨394125, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨443275, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196632, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨58248, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13896, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨250000, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨442515, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217168, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨221256, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨443213, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394059, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨25416, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656200, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1069192, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24726, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨655510, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨37960, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨21398, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨24627, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨21299, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [68]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42264, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨38424, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨414661, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨414560, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨417888, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨417989, ⟨[(2,6), (4,6), (3,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨526342, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨230800, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656664, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨675864, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨526899, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨329056, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨2613, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329157, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨328963, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨37931, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,9), (4,9)], [68]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨353120, ⟨[(2,7), (3,7), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨36909, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353221, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨353027, ⟨[(2,6), (3,6), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨42035, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,9), (4,9)], [68]⟩⟩,
  .edge ⟨41013, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327755, ⟨[(2,6), (3,6), (0,7), (3,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨348256, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨348357, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨348163, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨526635, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨614424, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨591384, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨406880, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨406981, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨406787, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨811056, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨405544, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨788016, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨405579, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨23064, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨328496, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨408653, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198216, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394848, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨394949, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨394755, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨589896, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨200080, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18760, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨787752, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨3373, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨806952, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨340117, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨340051, ⟨[(2,6), (3,6), (1,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨328597, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨328531, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨20523, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨2349, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26768, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨353584, ⟨[(1,7), (2,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨13718, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [72]⟩⟩,
  .edge ⟨22784, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨219280, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨349744, ⟨[(1,7), (2,7), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨435296, ⟨[(3,5), (4,5), (2,7), (3,7), (1,9), (4,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨1573027, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405645, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨811917, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨25387, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨1073296, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655411, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨807829, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨657688, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨346371, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨329989, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18995, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨395781, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330829, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572870, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨807728, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨657461, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1312304, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨1310725, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1311747, ⟨[(3,5), (4,5), (2,6), (3,6), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨526437, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1331240, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨1138712, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨1200152, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨1115672, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨346651, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨1312040, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [129]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1180952, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨25880, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨1323, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68]⟩⟩,
  .edge ⟨18731, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨412163, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨657552, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13966, ⟨[(3,6), (4,6), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [72]⟩⟩,
  .edge ⟨800296, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨800397, ⟨[(2,6), (4,6), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨13867, ⟨[(2,6), (3,6), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨408715, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨412256, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨13619, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨800048, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1062288, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨800149, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [68]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨234576, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨236032, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨350213, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨408992, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨239872, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1422, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (3,8)], [72]⟩⟩,
  .edge ⟨668928, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨669832, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (1,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨526664, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨361888, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨561224, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨361733, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨377747, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572965, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396960, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BE4dAcpPAH-NAAFXAAAqAAHfAADuADXZAAKHAACyABAJAANbAABmAAzhAAyTAARVAAAoAATRAACOAAVnAABkAAlFAAelAAZBAAEwAAbLAAEuAAdDAAAeAAE0AAkLAAhBAAASAAjDAAAeAAB8AAFcAAxDAAsBAAplAAEyAArLAAAGAAFcAAwlAAvLAAEuAAFeAACGAAAAAACKAA3RAA2TAACOAACKAA7VAA6TAAAoAACKAA_nAA-jAAB2AACgAACAACghABDpAACMACHRABGVAAAmABqTABJjAABOABbFABUlABNBAAEwABPbAAAgABRDAAAeABTLAAEuAAEoABWDAAAeABaBABZLAAASAABKAAGgABdnAABkABpDABkBABhlAAEyABjLAAAGAABKABolABnLAAEuAAGaAACGAAAAAB6FABzlABuBAAEwAByjABxbAABGAACKAACuAB5LAB2BAAASAB4DAAAeAAGgAAGcACCBACBDAB-lAAEyACALAAAGAAGcAAAAACGlACFLAAEuAAAcAAGeACPVACOTACLjAABqACNnAABkAAGKAAAOACfjACULACTbAABGAAEAACaBACZlACYbAABGAAEAAAGuACeFACdDAAAeAAG0AAFeAAGwADIRACjVAAAmADFTADEjACnnAADMAC3FACwlACrBAAEEACtLAAEGACvDAAAeAAB6ACyDAAAeAC2BAC1LAAASAABIAAB8AC_BAC-DAC7lAADKAC9LAAAGAABIAAAAADDLADClAAEGAACGAACEAADaADHpAACMAAGqADSVADRjADMpAAAWADQTADPnAACwAACSAAAOAADaADWnADVpAACMAACsAACAAFtbADwnADbJAABmADdpAACMADvRADmTADhjAACoADjHAADsADlhAAB-AADaADsVADphAACAADrjAACoAAHSADujAACoAACuAAAyAEkVADzpAAAWAEjRAEihAEHlAD4TAAA4AD6JAABmAEABAD9DAAEcAD_FAAEaAAEMAECLAAEWAEGFAEFDAAAeAAEUAAEYAEVFAEKJAABmAEMHAAA6AEOjAAC4AEQDAAAeAEUBAETLAAASAABKAAB8AEhBAEYHAAA6AEgDAEbJAABmAEdjAAC4AEfLAAAGAABKAAEMAACGAACQAAAyAFshAEnJAABmAFNjAE6FAEzlAEsBAAEKAEuHAADmAEyRAExTAABOAAECAAAyAE1HAADmAE5RAE4TAABOAAECAAAyAFMDAFDlAE-HAADmAFABAADEAFCLAAEIAAEiAFLBAFGHAADmAFKRAFJTAABOAAECAAAyAACGAAAAAFrTAFqRAFdFAFWBAFTlAAEkAFVLAAASAABKAFYDAAAeAFcLAFblAAEgAAB8AAGGAFpDAFkBAFhLAAAGAFjlAAEmAABKAFolAFnLAAEgAAGaAACGAAAAAAAyAACwAACQAH9RAGAVAF5hAFyHAAA6AF0pAAAWAF4JAF3TAAAoAACKAACeAF_TAF8JAAAoAF-HAAA6AACeAACKAH8TAGxnAGIHAGFjAADwAGHhAAFWAABGAGwJAGLjAAB2AGNpAACMAGdDAGUBAGRlAAB8AGTLAAAGAAFCAGWFAAAeAGcLAGbhAGalAAFKAAGeAABGAAEiAGnLAGmFAGhBAAASAGlhAGklAAFKAAGgAABGAAAAAGvBAGuhAGtFAGslAAFmAAFCAAAAAABGAAEeAACeAHVFAHUhAHDBAG6lAG3HAABsAG5JAAFmAACeAG8LAAASAG-jAABOAHCHAHBJAAAOAABKAAFCAHFDAAAeAHNJAHMlAHJHAAAOAHLLAAFKAAEeAAB8AHTLAHSlAHRHAABIAACeAAB8AAEoAACQAH7DAHsBAHrhAHiHAHblAAEsAHdJAAAOAHfLAAAGAHhjAABOAABKAHqJAHllAAFoAHnLAAAGAHpjAABOAAFCAACeAACQAH6lAH5hAH0JAHxHAAAOAHzLAAFKAAEiAH4LAH3HAABIAACeAAEqAACQAACGAAAAAACKAAAyASwHAKnZAI2JAIDXAABoAIFbAACeAIHfAABYAI1TAIKVAAA2AIuhAINjAADaAIdFAIQDAAA-AIWlAITLAABIAIVBAABsAAAGAIYpAACqAIcBAIbLAAASAAF6AAGgAInLAIglAABIAImDAIjBAAFqAIlnAABkAACGAAAAAItBAIsDAIrlAAEyAAF6AAAAAAA8AIwRAAAOAI0nAIzjAAESAACgAACAAACKAI4XAABoAJsnAI7fAABYAJfVAI-hAABkAJYTAJBjAACwAJTLAJElAAFgAJMDAJHBAAFqAJJFAAA-AJLRAAAmAAGOAJORAAAmAJSBAJRbAAA4AAHYAABEAJVbAAA4AJXRAAAmAAHYAJaRAAAmAJejAJdbAACoAACKAABOAJhhAABkAJrTAJmRAJlbAAAgAABAAJqjAJppAADyAACsAABCAAAoAKmTAJvfAABYAKljAKGVAJzRAAAmAJ1pAACuAJ5FAJ4hAABqAACSAJ_BAJ-DAJ9hAABqAACSAAEMAKFlAKELAKDhAABIAACSAAGiAACGAKQFAKLhAKKbAABGAABAAKPRAKObAAAgAABAAACAAKcBAKbDAKWhAKVbAABGAABAAKaRAKZbAAAgAABAAACAAAAAAKklAKjLAKghAABIAKiRAADSAACAAAA8AACGAAB2AABiANtJALYbAKrXAAFuAKtfAAA0ALNhAKwnAAE2AKypAAGEAK8FAK7RAK2VAAGyAK4TAAAOAK6jAADaAACuAAAyALIBALHDALGRALBTAAAOALDVAAGyALFjAADaAACuAAAyAAEMALMlALLLAABIAAGiAACGALXRALQVAAGyALWnALTjAACoALVTAAAOAAHSAACQAAAyAMqRALhVALcXAAAiALeTAAAOALgfAABWAACKALjXAAAwAMJjALmhAADaAL6nALpfAADOALtLALsTAAAOAACKAL1FALwDAAD2AL0BALzlAACcAABMAAAGAL5BAL4TAAAOAACKAAA8AL-FAL9TAAAOAAC6AMIDAMDBAMCTAAAOAAC6AMHLAMGlAABKAACGAAA8AAAAAMLTAAAOAMphAMaFAMZnAMQDAAB4AMUBAMTfAAC8AACKAMYlAMXLAABIAAAGAAFUAACwAMonAMjBAMiDAMfLAAB6AMhfAAC8AACKAAAAAMnlAMmLAABIAAA8AAGSAACwAABGANchANbTANAVAMvXAAAYAMxnAAE4AMzpAAAaAM3FAM2fAAAUAAAyAM7BAM6fAAAUAAAyAM_lAM-LAABIAAGiAACGANCXAACYANSFANFjAADaANRnANIDAAB4ANMBANLfAAC8AAAyANQlANPLAABIAAAGAAE-AAHcANWnANVfAAC8AAAyANaDANZjAADaAAHcAAAAAAAgANkVANjTANgXAAAYANifAAAUAAAyAAAgANsjANrnANoXAAG6ANqfAADOAAAyAACAAABGARJVAPKRANxXAAAiAPBnAN0hAACAAOWjAN3TAACwAOJDAOABAN7LAAG0AN9bAACoAN_lAAB8AADUAOCFAAHaAOEbAACoAOILAOHfAABWAACKAAEYAOLbAACoAORLAOOlAAFcAOQfAABWAACKAOVBAOUfAABWAACKAAAGAOuDAOjLAOaBAAG0AOcFAAHaAOelAAFcAOiTAOhbAAA4AABGAAGSAOlFAAHaAOtbAOoTAAA4AOsBAOrlAAB8AABKAAEYAABGAO4lAOxLAAFcAO1TAO0bAAA4AABGAO3fAABWAAHSAPAbAO7TAAA4AO_BAO-fAABWAAHSAABEAABGAPJjAPITAPFhAABOAPHfAABWAACQAABiAAB2AQujAP9TAPObAAA4APUhAPRXAABeAPTfAABUAAAyAPWnAACwAP8XAPtDAPaFAAAAAPgBAPdlAAFUAPfLAAAMAADUAPoLAPjlAAHsAPnfAPmpAACuAAGeAACQAPsfAPrpAACuAAHqAACQAP3BAP0FAPxlAAGSAPzLAAASAADUAP2pAACuAAGWAP7lAP6LAAHsAAAGAAB8AACSAQtbAQEhAQBXAAC2AQDfAABQAAAyAQGnAACoAQsXAQZDAQKFAAAAAQQBAQNLAAAMAQPlAADEAAFKAQSpAACmAQYlAQXLAQWfAAC-AACQAAHqAAGeAQlBAQcpAACmAQkFAQfLAAASAQjfAQilAADAAAFKAACQAAGWAQrlAQqLAQpfAAC-AACQAAAGAAB8AABiAAAgARInARDhAQ-DAQzFAAB4AQ5BAQ2LAAB6AQ4lAAB8AABKAQ7XAACCAQ9fAAC8AAAyARAXAACCARCfAAC8AAAyARHTARGbAAA4AABGAABOAAB2ARzhARWnARNXAACCARPfAAC8ARVbARUTARTRAAB-AAAyAAAoAABAARyjARtbARaXAAC2ARsTARdfAABQARhFARgRAABOAAAyARnBARmDARlRAABOAAAyAAAAARrlARqLAABIAAA8AACGAAAoARxTARwRAABOAABSAAAoAAB2ASpRASoTASBbAR4XAAAwAR-jAR7fAADcAR9nAACoAACQASAfAADcAAHQASnjASmfASTBASKFASHlAADWASJLAAASAADUASQDASNLAADCASPlAADYAADUASSXAAAwAAAAAShDASWFAAAEASeLASZlAADSASbXAAAwASdnAADQAACGASgXAAAwAAA8ASllASkLAADSAAAGAAFkAABAAABGAAAoASvjASubAStnAACoAACAAABSAABCAaqJAWRVAToTAS1XAAAYATfnAS4jAACwAS6bAAA4ATCZAS9hAABkAS_RAAAmATBfAAAUAAHYATYLATFlAAFEATPBATIfAAAUATKpAAAaATORATNhAACAAABGAAAyATXhATSpAAAaATWDATVFAAAsAAGeAAFGAABGATehATbRAACAATdfAAAUAAAyAABGATnRATmhATjZAAAmATlfAAAUAAHkAAFWAAHgAU6bATzjATsnAACoATyhATvRAAC4ATxXAAFuAAHgAAFWAUVRAT2ZAAAmAUOhAUJDAT6FAAD0AUEBAT9LAAD8AT_lAAEcAUBnAACAAUDfAAA0AAHkAUGnAACAAUIfAAA0AAHkAULnAACAAUNfAAA0AAHkAUQfAAA0AUUnAUTXAAFuAAHSAACQAU5nAUqDAUZFAAD0AUfBAUcLAAD8AUelAAB8AADSAUphAUiZAABkAUkXAAFuAUoLAUnlAAFAAAGSAAFsAABOAU4hAUtZAABkAUzBAUwfAAA0AUyXAAFuAAAyAU3LAU2lAAFAAADqAAAGAABOAADwAV2hAVtRAU-ZAAAmAVAnAACAAVsfAVZDAVKBAVFlAAEcAVHLAAAQAVJjAAEOAAFCAVMFAAAEAVOjAAEOAVUlAVRLAAHiAVTpAACsAAHqAVYXAVXpAACsAAGeAACGAVnBAViFAVdlAAHmAVfjAAEOAVhLAAASAAFCAVkjAAEOAVmpAACsAAGWAVrlAVqLAAHiAAAGAAB8AAHkAV1ZAVwnAABkAV0XAVzjAAF2AADwAAHgAAAgAWQnAWLjAWGDAV7FAAD2AWBBAV-LAAGGAWAlAAB8AABIAWDXAAG6AWFfAADOAACKAWIXAAG6AWKfAADOAACKAWPRAWOZAAAmAABGAABOAAFWAYpnAWgjAWVbAACoAWXXAAG6AWZfAADOAWfZAWeRAWdTAADMAACKAAA6AAD4AXObAWjXAAFuAXNRAWuTAWnZAAAgAWrDAWqfAAA0AAD4AWtfAAA0AAD4AXADAWxFAAD0AW7BAW0LAAD8AW6hAW3ZAABkAW5fAAA0AAD4AAFOAW_lAW-LAAFAAAA8AAGSAXMhAXDZAABkAXHBAXGfAAA0AAD4AXLLAXKlAAFAAAFUAAAGAAFOAAA6AX0ZAXRhAABkAXzRAXyTAXVXAACYAXjDAXYFAAD6AXeBAXbLAAD-AXdlAAB8AABIAXilAXhLAAGYAAA8AAGUAXrlAXqFAXnBAAGIAXpLAAGYAAAGAAAAAXxBAXwLAXvFAAASAAAAAABIAAEsAAFOAAA6AYoTAYNLAX4XAACYAYMRAYBBAX8FAAASAYADAX_fAADCAAD4AAAAAYFlAYEhAAFKAABGAYLDAYKFAYJfAAAEAAD4AAFMAAFGAAA6AYnlAYcBAYVFAYSXAACGAYUfAACWAAD4AYbRAYYXAACYAYaDAAB8AAAAAAA6AYeXAACYAYmRAYlDAYkFAYjfAAAEAAD4AAA8AAAGAAA6AAFCAADeAapRAZ2ZAYtXAAF0AZPFAZETAZDhAYybAAAgAY8BAY1lAAFmAY3fAACIAY5LAAASAY7jAABOAAF6AY-DAAD6AZClAZBLAAFKAAAGAAB8AAFWAZOjAZJbAZIhAABGAAFWAZNhAZMfAADgAACKAAFWAACwAZrBAZqDAZfTAZehAZVbAAAgAZXlAAEyAZZfAACIAZbLAAD-AZdjAABOAAF6AAFWAZpjAZkbAZjhAABGAAFWAZohAZnfAADgAACKAAFWAACwAAAAAZ1LAZ0lAZzhAZwjAABKAZyTAAFKAACwAAFWAACGAAA8AaofAZ5bAAA0AanTAaUBAaHFAaAlAZ_hAAFmAAFWAaCLAAASAaGhAaFjAABOAAFCAABIAaRDAaQhAaLlAAHoAaNLAADCAaPjAABOAAFCAAFWAaTXAACYAAAAAagDAaXFAAAEAaZXAACYAafLAaelAadhAAFKAAFWAACGAAA8AamlAalLAakhAAFKAAFWAAAGAAB8AADeAAD4AAA6AbsVAbZnAa2hAavRAACAAaxZAABkAa1TAa0bAAA4AACeAAAOAbYjAa5TAACwAa7bAACoAbTDAbCFAa_XAAAAAbBfAAAEAACKAbOBAbLLAbGfAAAQAbKRAbJXAAAMAACKAAAOAbNlAAB8AABIAbSRAbRZAAAmAACeAAAOAbXRAbWZAAAmAACeAAAOAADaAbrjAbqhAbhRAbeZAAAmAbgbAAC4AACeAbpTAboXAblZAABqAbnbAAA4AACeAAHgAAAOAAFWAAB2AcoRAcnTAcCZAb3hAbyXAAF0Ab0nAABkAb2jAABOAAB2AcBjAb6bAAAgAb-BAb9nAADMAAFWAcAnAADMAAFWAADaAcmbAcJnAcGhAAB-AcIjAACoAADaAclfAckjAcNXAACKAcZFAcUBAcRlAADAAcThAABOAAFWAcWDAAAEAcYhAABOAAFWAcfBAceDAcdhAABOAAFWAAAAAcjLAcilAAC-AACGAAA8AAB2AAD4AACeAAAoAAA6A0hVAoOHAejJAc2NAcvTAAAoAcxRAAA6AczZAACyAc1bAABmAAAgAdYnAdBRAc6hAACAAc8ZAAAmAc-jAAEQAdAbAAGyAABGAdJZAdETAAA2AdGhAABkAdIjAAESAABOAdRTAdMbAAA4AdOjAACwAdQhAAE4AABGAdXbAdUjAACoAdWhAAE2AABOAAAgAdsZAdbTAAA2AddRAAAmAdrpAdghAACqAdqXAdnDAdkFAAAAAdmjAAGoAABOAdpjAAGoAABOAAAuAACkAd2RAd1pAdwhAACsAdybAAGyAd0jAAGwAABGAACkAeiXAePDAeETAd7bAAA4Ad9FAAAAAeDpAeAhAAGqAeCjAACuAABGAACkAeGFAAAAAeObAeNpAeKhAAGmAeMjAACmAABOAACkAAAgAehpAeYTAeTbAAA4AeVhAAGqAeXjAACuAABGAechAebbAAGmAAAgAegjAefbAACmAAAgAABOAACkAAAuAi3nAf2RAenhAACAAepZAAAmAfvXAesNAAA6AfMDAevFAAAAAe9BAeyLAAE0Ae6bAe1TAAA4Ae3jAACoAe5lAAB8AABKAe8lAAB8AADUAfHbAfATAAA4AfCjAACoAfGlAfFLAAFcAAASAACcAfLlAfKLAAFcAAASAAFiAfgbAfPTAAA4AffFAfYBAfTlAACGAfVLAAFeAfXjAACoAABKAfajAACoAfeLAfdlAAFcAABEAAAGAAAeAfolAfjLAAFcAfnBAfmFAACGAAAeAAAGAfuBAftLAfsFAAFeAAAeAADUAAFkAf1TAfyjAACwAf0bAAA4AABGAACYAhSZAf5hAABkAgjTAf8bAAA4AgifAf_NAACyAgRDAgCFAAAEAgKBAgFlAAB8AgHLAAEeAgJjAACwAABKAgOlAgNLAAFgAAASAgQjAACwAACcAghFAgaBAgVlAACWAgXjAACwAgZLAAEiAABKAgcjAACwAggLAgflAAFgAABEAAAGAAAeAAA0Ag9FAgoDAgnXAAAAAACYAgqNAACyAgylAgtLAAFgAgxBAgwXAACGAACYAAAGAg8jAg1bAACoAg7BAg6fAg5LAAEiAAFKAAA0AAFoAABOAhHlAhALAAFgAhCNAACyAhGBAhFDAAB8AAAeAAASAhRBAhKNAACyAhQjAhPDAhOLAAFqAAFKAAAeAABOAAFmAiATAhVbAAA4AhXjAACwAhvFAhuXAhbDAAAAAhlBAhiLAhfNAAA8AhhhAACEAABGAhklAACGAABKAhthAhoNAAFWAhsLAhrlAABIAABEAAAGAABGAACaAh_hAh6BAh3DAh0lAAB8Ah2LAAB6AABKAh5NAAFWAAAeAh-LAh9lAABIAACcAAASAABGAi2XAibFAiEDAAAAAiabAiHjAACoAiRBAiOLAiLNAAA8AiNhAACEAABOAiQlAACGAABKAiZhAiUNAAFWAiYLAiXlAABIAABEAAAGAABOAAAgAi1bAiejAACoAiqlAiphAimBAijDAAB8AilNAAFWAAAeAioLAABIAAASAABOAi0BAizhAiyLAivDAAB6AixNAAFWAAAeAABKAABOAACcAAAgAACYAl7NAi6RAAA6Ai8ZAACyAl0XAkbTAjAbAAA4AjwjAjVlAjMBAjFDAAFUAjHFAAGSAjJLAAFQAjLpAACuAAGWAjOLAAFQAjUFAjRDAAAAAjTpAACuAAF8AAASAjfFAjYDAAAAAjeBAjbLAAA8AjdhAAFOAADUAAB8AjrBAjihAAFOAjqfAjpLAjmDAAAGAjopAACuAAGWAADUAAA0AjvfAjupAACuAAGeAAA0AkEFAjzDAAAAAkDfAj8BAj3LAAA8Aj7lAj6hAAGUAABGAABKAkCLAkBhAkAlAABIAAB8AABGAAGGAAA0AkQBAkPDAkOfAkJLAAAGAkNlAkMhAAEsAABGAABKAAA0AAD2AkalAkZfAkYDAkXLAkWhAABIAABGAAASAAD2AAA0AACcAlDFAkeDAAAAAlCfAkxBAkiLAAA8AkqlAkpbAkmjAADAAkohAAGUAABOAAAgAkwhAkvbAkujAADmAABKAAAgAAFKAk7jAk6bAk5lAk2LAAEIAk4pAACmAAF8AAB8AAAgAlBLAlAhAk_lAABIAAB8AABOAAGGAACIAlfjAlebAlPlAlILAAEIAlOBAlLDAADEAlNpAACmAAGWAAASAlbBAlShAADmAlafAlZLAlWDAAAGAlYpAACmAAGWAAFKAACIAldhAADmAAFmAAAgAlzfAlqBAlpDAlohAlllAAEsAlnLAAAGAABKAABOAAD2AlylAlxDAlwhAlvLAABIAAASAABOAAD2AACcAACIAl6jAl5TAl4bAAA4AACaAACYAAG6AoNXAnaDAl_FAAAAAnZjAm8BAmfRAmEZAAAmAmMbAmHTAAA4AmJhAAC4AmLpAACmAACkAmYlAmPhAAEcAmRLAAG0AmTTAAFUAmXfAmWpAAGgAACkAAA0AmaLAAG0AmehAmdpAACsAACkAADUAmtTAmibAAA4AmklAAFUAmqZAmnhAABqAmppAACuAACkAmspAACuAACkAm3ZAm2pAmxlAAGgAmzLAAFqAm1hAACqAAFKAACkAm7bAm6pAACmAACkAAAgAnYpAm_bAACmAnLZAnCRAAAmAnEhAACqAnKLAnHlAAGkAnJTAACuAAFmAAASAnXfAnOTAACuAnWRAnVLAnShAACsAnUlAAGuAAFiAAASAAAgAAA0AACkAAB2AoMjAoLpAnebAACmAn0ZAnhRAAAmAnjhAACqAnvBAnuFAnnlAAGeAnpTAACuAntLAnsfAAEiAAA0AAFKAAAeAnzlAnyLAAGkAAAGAAB8AoCBAn_RAn-FAn5lAAGeAn7LAAFeAn9hAACsAADUAAAeAoBTAACuAAAgAoKlAoJLAoGRAAGuAoITAACuAAAgAAAGAAB8AACkAAB2AAAuAsinApvTAoSbAAA4ApAZAoVhAABkAoXjAACwAo_JAo8XAobNAAAoAorDAoeFAAAAAomBAohLAAEUAojRAAAmAollAAB8AABIAoqlAopLAAFEAAASAABsAotRAAAmAo1lAo0FAoxBAACGAozLAAFEAAAGAAAeAo7BAo6FAo5LAAEYAABIAAAeAAEsAo-RAAAmAAAwAADaApuJApDjAACwAppXApYFApHDAAAAApJNAAAoApXhApQlApNBAACGApPLAAFEAAAGApSRAACAApWBApVLAAEYAAFCAAFGAABGApaNAAAoApohApjBApiDApflAAB8AphLAAEUAAFCAAAeApnLApmlAAFEAAF-AAASAABGApthApsRAACAAAAwAABGAACeArDRApyhAACAAp0ZAAAmAqebAp3jAACoAqdJAqOFAp_DAp8XAAAAAp-fAAAEAABaAqNfAqCNAABAAqIBAqFlAACWAqHLAAEqAABIAqMLAqLlAAFAAAEsAAAGAABaAqYBAqVDAqSLAAD8AqUlAAB8AABIAqXNAABmAAAeAqclAqbLAAFAAAASAABsAADaArCJArBjAqyFAqxXAqkDAAAAAqqBAqnLAAGaAqplAACGAABIAqsNAAB2AqwLAqvlAABKAAEsAAAGAAB0Aq8BAq5DAq2lAAB8Aq4LAAGGAABIAq7NAAB2AAAeArALAq_lAABKAABsAAASAABGAACeAshJAr6bArHjAACoArfFArMDArLXAAAAAAAwArehArPZAABkArdfArSNAABAArYBArVlAACWArXLAAEqAADSArcLArblAAFAAADqAAAGAABaAABOArtlAriLAAFAArsBArrhArmZAABkAroDAAB8ArqNAABmAAAeAABOAAASAr5BAr4hArxZAABkArzNAABmAr3DAr2LAAD8AADSAAAeAABOAADWAsgZAr9hAABkAsfjAsQFAsPXAsCDAAAAAsIBAsFLAAGaAsHlAACGAABIAsKNAAB2AsOLAsNlAABKAAEsAAAGAAAwAsaBAsXDAsUlAAB8AsWLAAGGAABIAsZNAAB2AAAeAselAsdLAABKAAASAABsAABOAAAgAAAOA0MXAxfhAuWZAsnRAAAmAtjTAsqjAABqAs4JAstNAAAoAs1DAswFAAAAAsybAAA4As0pAACqAACkAs3pAACqAACkAtOFAs7DAAAAAs9bAAA4AtFBAtENAtBLAAA8AtDlAAHUAABKAAB2AtNLAtMNAtLfAtKlAABMAAB8AAA0AAB2AAGGAtiDAtRbAAA4AtZBAtYNAtVlAAEyAtXLAAAGAABKAAB2AthfAtglAtfNAteLAABMAAASAAB2AACcAAA0AAD2AtxjAtwJAtnNAADkAttDAtqFAAAAAtspAACqAACkAtvpAACqAACkAAAOAuVJAuUNAuDlAt2LAAEuAt8DAt5FAAAAAt7BAAEyAAASAt-pAACqAuCBAuBFAAHUAAGWAAF8AuLFAuGDAAAAAuKBAuJLAAA8AADSAAB8AuTBAuSLAuPDAAAGAuRpAACqAAGWAADSAADWAADwAAAOAvubAuZTAAA4AvtfAvcRAudjAACgAu9DAugFAAAAAuwBAujlAAEcAurJAumNAABAAuoLAAD8AuqpAACsAACkAuvNAuuLAAAGAABKAAB2Au2JAuzNAABAAu1pAACsAACkAu8lAu7NAu6LAAEWAAASAAB2AACcAvNNAvAJAABAAvMFAvHBAvElAAGOAvGLAAA8AABKAvLLAvKlAAEWAAB8AAGGAAD2AvbFAvWBAvRlAAGOAvVJAvUpAACsAACkAAB2AvaJAvZpAACsAACkAAB2AAAeAvgNAvfJAABAAAAOAvoDAvjFAAAAAvnjAvmpAACmAACkAADwAvsjAvrpAACmAACkAADwAABaAxeJAwZNAvyTAAAoAwYRAwFFAv2DAAAAAv-BAv5lAAGOAv7LAAA8Av9jAABCAAFCAwElAwBLAAEWAwDpAACsAAF8AAB8AwRBAwODAwJlAAEcAwLLAAAGAwNjAABCAAFCAwQpAACsAAGWAwVlAwULAAEWAAASAwXpAACsAAGeAAAgAxDDAwcFAAAAAw0BAwjRAwglAAEcAwipAACsAACkAwzTAwqlAwnjAAFUAwppAAGgAACkAwyfAwtLAAGQAwxjAwwpAACuAACkAAFCAABaAAAgAxCfAxBpAw4RAACsAxATAw_LAw8jAACuAw-lAAGcAAF-AAASAAAgAACkAABaAxdpAxUBAxHRAACsAxTTAxSFAxLLAAAcAxRfAxOjAACuAxQlAAGeAAFCAABaAAAeAAAgAxclAxbLAxYTAAGcAxaRAACsAAAgAAAGAAB8AACkAACeA0LfAy0DAxjFAAAAAx7TAxmbAAA4Ax6NAxpJAAAoAx5ZAxsRAAAmAx4jAxzlAxwBAAFUAxyLAAFQAAASAx3BAx2LAAAGAABIAABsAADaAACeAAFWAyhRAx-ZAAAmAygNAyPbAyCJAABAAyOjAyJlAyGLAAEIAyIBAADEAAASAyNBAyMLAAAGAABIAABsAADaAyblAyaJAyVBAyUjAABEAABGAyZLAyYjAABKAABGAAASAACeAyfBAyeLAAAGAABIAABsAAFWAyzjAyyJAyxNAymbAABAAysBAyplAABEAyrLAAAGAABIAywlAyvLAABKAAASAABsAAFWAAAOAABOA0KNAzdJAy4TAAAoAy6bAABAAzcFAzLBAy-LAAA8AzGRAzBZAAAmAzFlAzEjAABwAABGAABIAzKjAzJlAABwAABIAABOAzVRAzOZAAAmAzULAzTjAzSlAABKAAB8AABGAAB6AzbLAzajAzZlAABKAAB8AABOAAB6AAB4A0JjAz0TAzhbAAA4AzpLAzklAAFQAzoFAznBAAA8AAB8AAB4AzzBAzyZAztRAAAmAzxFAzwlAAGSAABIAAB4AACeAAB6A0IRAz3ZAAAmA0HFA0ALAz7BAAA8Az_bAz-lAAEIAAB8AACeA0GBA0FbA0ElAADAAABIAACeAAB6AAB4AAAOAADaAAFWAAC8A0ghA0fRA0eNA0XJA0SZAAAmA0UbAABmA0WTAAAoAAB0A0djA0abAAC4A0cTAABOAACYAAG6AAAuAAAwAACCA9xNA4QHA1TJA0mZAACyA02nA0vXA0qRAAFaA0sbAABmA0uTAABgAAAgA0xjAAB2A0zhAAFWA01bAABmAABGA1KhA05jAADaA1JTA08XAABgA1CDA0_RAAAOA1BbAABmAAHcA1IFA1FRAAAOA1HbAABmAAHcAAAAAACwA1SRA1NTAAAOA1RjA1QbAABmAAC6AACwAACAA35TA2SRA1XXAAFaA2JjA1abAADsA1cnAADwA12DA1nlA1gBAADqA1iLAADSA1mfA1lFAAAEAAASAAA0A1xBA1qZAACyA1wfA1tLAAAGA1vhAABOAADUAAA0A11FA10fAAAEAAA0AACGA2IFA2DBA2CfA17lAADoA19ZAACyA1_LAABuA2BhAABOAADUAAA0A2HLA2GlAADSAAB8AAAMAAAAA2RnA2MZAACyA2ObAADsA2QhAAFWAABGAAG6A3GhA2VZAACyA2dbA2YjAADmA2aXAAC0A2cnAAFWAAG6A2fnAAFWA2xDA2wXA2plA2kBAAEsA2mFAAACA2oLAABIAAASA2rFAAACA2vBA2uLAAAGAAHKAAHOAACaA3FFA28LA27jA22lAABIA26BA25fAABuAAA0AAB8AAHcA3EBA3DjA3CXA3BlAAGSAAHKAACaAAHcAAHIAAFyA34nA3NbA3KXAAC0A3MjAACoAAFYA3PZAACyA33fA3kFA3TDAAAEA3ZBA3WlAACWA3YLAABuAADUA3jlA3iXA3hpA3gLA3fjAAHGAABGAAHIAACsAACaAAEcA3uBA3tDA3sjA3plAAB8A3rLAAAGAADUAABGAAFyA32lA31XA30LA3zjAAHGAABGAAASAACaAAFiAAA0AACAA4PXA38RAAFaA4GhA3_ZAACyA4FbA4CjAADmA4EnAAFWAACwAAAgA4OjA4JZAACyA4NbA4MpAACmAAAaAAAgAABOAAAYA7cJA6NXA4UTAABgA5WjA4XnAAB2A49hA4aZAADkA4cbAABmA4sDA4llA4gBAABEA4iFAAACA4kLAABKAAASA4nFAAACA4rBA4qLAAAGAAG-AAHAA44BA43FA4ylA4xfAABwAABaA42LA41fAABuAABaAAG-AAG8A48LA47lAABKAAB8AAHCA5VRA5UfA5HDA5CFAAACA5EbAABmA5GZAAAyAAC6A5TFA5OBA5LbAABmA5NZAAAyAAC6A5SLA5RlAABKAAB8AAB6AAB4AAC8AACAA50hA5bZA5anAABkAACwA5znA5uFA5fDAAACA5nBA5ilAACGA5kLAAGiA5mRAACSAADSA5pRAACSA5tLA5sbAABmAAAgAAG0A5wRAACSA5ybAABmAAAgAACwA6MRA6LfA6GFA55DAAACA6BBA6AnA59LAABuA5_lAACGAABIAACwA6DZAAAyA6FbAABmAABGA6IZAAAyA6KbAABmAABGAABUAABOA7bRA6ojA6RnAAB2A6nhA6UZAADkA6aDA6XbAABmA6ZTAABOAAB0A6mFA6hBA6ebAABmA6gTAABOAAB0A6lLA6klAABKAAB8AAAMAAAAAACCA7STA6rZAACOA6tbAABmA7RhA7CBA61DA6ylAAFoA60LAAAGAAFCA7BFA66LA65fAABuAABaA7AlA6_fA6-nAACWAAHeAABaAAFCAAAAA7MDA7HFA7GfAAAEAABaA7LlA7KLAAFKAAASAAF-A7QlA7PLAAFKAAAMAAHEAABGA7ahA7XZA7WnAABkAACwA7ZbAABmAAB0AABeAAAiA9ARA7_TA7whA7nZA7iXAAF0A7knAABkA7mjAABOAAG6A7vbA7qjAABOA7sXAAC0A7unAAB-AAG6AACeA7-jA73bA70XAAC0A72nAACoAACCA79ZA76XAAF0A78nAADMAACCAACeAADaA8_XA8-fA8hhA8EZAAAyA8OFA8HnAACSA8JDAAACA8NjA8MbAAHYAACeAACwA8SjA8RbAAHYAACeA8gDA8blA8WBAAGMA8apA8ZnAACSAACwAAAaA8fLA8eBAAAGAACcAABKAAAsA81FA80nA8lDAAACA8zpA8sBA8plAACGA8rLAABuAABIA8uZAAAyA8ybA8xjAACmAADaAACeAAAaAAE4A89jA88pA85ZAAAyA87bAACmAACeAAAaAADaAAAUAAAYA9wTA9vXA9ufA9FbAACKA9tZA9MhA9JjAACiA9LnAABkAAEQA9eFA9PDAAACA9XBA9UlA9TnAACGAACAA9WLAABuAABIA9dLA9cjA9blAAHGAAEcAADaAAG0A9sDA9rjA9mlA9jBAAG4A9lLAAHGAAASA9qLA9pBAAAGAABsAABIAADaAAHaAACeAABWAAAiAAAOBE3XBCMRBAHTA92ZAAF0BAGfA95bAACKA_HDA98FAAACA-iBA-PhA-AnAACSA-MJA-DlAAGMA-FHAAAOA-LpA-ILAAGQA-KjAABOAAFCAAAWA-OjAABOAAB2A-ZHA-SLAAG2A-UJAAAOA-YjA-XlAAG4AADUAABGA-hJA-cLAAGQA-glA-fnAAB8AAFWAABIAACeA-0hA-ljAABOA-vJA-uLA-plAAFKA-tpA-sHAAAOAAF-AAAWAAASA-zlA-ynAACSAAB2AACcA--HA-3JAAAOA-9lA-8jA-7LAADSAAASAABGAAFiA_GlA_FJA_ELA_DjAABKAABGAAASAACeAABsA_pBA_oFA_RlA_MnAACGA_OhAAGOA_QjAAGSAABGA_bHA_UJAAAOA_WLAAFsA_ahA_ZjAABOAABKAADUA_jhA_iJA_fLAAEYA_hjAABOAAFCAACeA_nJA_mLAAEYAABIAACeAAAeA_7lA_6LA_xhA_uJAAFKA_wHAABIAACeA_5jA_0HAADSA_4nA_3JAABKAACeAAFWAABGAAAGBABhA_-jAABOBAAnAACSAAB8BAFHBAEJAAAOAAFkAAEsAAAKBCLJBBinBALZAAF0BA3HBAOjAAGKBAkDBARFAAACBAZBBAULAAE0BAWhAACSBAYlAAB8AAFQBAjlBAchAACSBAipBAhLBAgbAAFAAABGAAASAAAWAAFSBAuBBAtFBAohAACSBAqlAACGBAsLAAFsAAFQAAAeBA2lBA1LBAyhAABIBA0bAAFAAABGAAAGAAFUBBhfBBQFBA7DAAACBBFBBA-lAACGBBCjBBBbAACoAADeBBEhAACSAAFOBBJjBBIbAACoAADeBBPlBBObBBNLAAFAAAAGAADeAAFUBBgbBBTjAACoBBblBBaDBBXBAAB8BBZLAAFAAAASAAAeBBfBBBehAACSAAFOAAFSAADeAAAKBBkZAAF0BB2HBB1pBB0jBBphAADaBBzfBBwDBBtFAAACBBvbAACmAAC6BBybAACmAAC6AAAKAACwAAAWBCKfBCBDBCAjBB_bBB8FAAACBB-pAACmAAAWAADeAACwBCJhBCIpBCHbBCGjAACmAACwAADeAAAWAAFWAAAKAAAoBE2HBEBJBC8hBCXZBCSjAADaBCUnAABkBCWpAACqAAAWBCdbBCanAAE2BCcpAAGmAAAWBCfjAADaBC7nBCuDBCjFAAACBCpBBCmLAAB6BColAAB8AAE6BCtlBCsLAABIAAASAAE8BC2BBC1FBCyLAACEBC0lAACGAAE6AAAeBC6lBC5LAABIAAAGAAE-AAHcBEAnBDhjBDOlBDBLAABKBDHFBDEDAAACBDGBAACGAAAGBDJbAACoBDNBBDMDAAB8AAAeAAASBDWDBDRFAAACBDVBBDULAAGGAAEWAAEaBDgBBDZZAAESBDfLBDcbAACoBDeFAAGaAAAeAAEWAAEcBD_TBDyDBDlFAAACBDnbAAC0BDtBBDqLAAEUBDslAAB8AAEWBDxlBDwZAAFIAABGAAEaBD0bAAC0BD4lBD3ZAAFIAABGBD-BBD9LBD8FAAEYAAAeAAEWAAEcAABOAACABE1TBEEbAAC0BE0fBEzZBEMhBEJnAABkBELjAACiAAB2BEeFBEPDAAACBEXBBEUlBETnAACGAACABEWLAAEiAAEWBEdlBEcpBEbLAAGkAAAGAAAWAAEcBEypBEplBEiLAAGkBEoDBEnBBEmjAAG4AABCAAASAAAeBExBBEwjBEvDBEuLAAFqAAEWAAAeAABCAAEaAAAWAABSAAAKAAAoAAA6AAAIBtIPBVRVBMCNBE9XAAAIBHpRBFAHAAA6BF2JBFDTAAAoBF1bBFGfAAAKBFIZAABSBFwhBFfFBFMpAAAWBFWlBFPBAAEaBFRjAABCBFTDAAAeBFVLAAEWAAFqBFeLBFZDAAAeBFbBAAASBFdjAABCAAG4AAGkBFvDBFoBBFjlAAEcBFlpAAAWBFnLAAAGAAGkBFslBFrLAAEWAAEiBFunAACAAACGAAACBF0nBFzjAAB2AACiAABkAAC0BG8hBF5nAACABGZjBF8TAABOBGKDBGJbBGGlBGBBAAEcBGDLAAEWBGFFAAAeAAEYBGIZAABGAAFIAAC0BGYFBGXbBGSBBGPlAAEaBGRZAABGAAFIBGWLBGVlAAEWAAB8AAEUAAC0AAACBGtlBGmDBGdBAAEcBGlZBGgLAAEWBGkbBGjFAAAeAAGaAACoAAESBGsFBGpBAAEaBGrLAAEWAAGGAAACBG7LBG2FBG1bBGyBAAASBG0DAAAeAAB8AACoBG6DBG5BAAAGAACGAAACAABKBHiZBHdbBHcjBHBnAAHcBHPDBHIBBHFlAAE-BHHLAAAGAABIBHKFAAAeBHOLBHNlAAE6AACGAACEBHbFBHWBBHTlAAE8BHVLAAASAABIBHaLBHZlAAE6AAB8AAB6AAACAADaBHhnBHgpAAAWAAGmAAE2BHojBHnnBHmpAAAWAACqAABkAADaBJvTBHsJAAAoBIWnBIVZBIEHBHxfAAAKBH7DBH0hAAFWBH2pAAAWBH4bAADeBH6jAACwAACmBH9jAACwBH_bAADeBIDFBICpAAAWAACmAAACBIGpAAAWBIIjAACwBIUhBILfAAAKBIPDBIObAAC6AACmBITFBISbAAC6AACmAAACAADaAAF0BJuZBJDHBIafAAAKBIsFBIdbAADeBIrjBIklBIhBAAFSBIjhAAFOAACSBImDAAAeBIqBBIpLAAASAAFAAAB8AACoBJCDBI5BBI2jBIxlAAFUBIzbAADeBI1LAAAGAAFABI4bAADeAACoBJBlBI-jBI9hAAFOAACSBJAbAADeAACoAACGAAACBJtjBJYDBJPBBJIlAAFUBJKLAAAGBJOhBJNbAABGAAFAAABIBJRFAAAeBJXhBJWlBJVLAAFQAAFsAACGAACSBJsFBJlBBJclAAFSBJkhBJfpAAAWBJhLAAASBJjbAABGAAFAAACSBJrLBJqhBJplAAFQAAB8AACSAAE0AAACAAGKAAF0BMBZBJyfAAAKBMAbBKzDBKSBBKBlBJ8hBJ5HAAEsBJ7JAAFkAAAOBKAjBJ_nAAB8AACSAABOBKDLAAAGBKNhBKGjAABGBKMHBKJnAAFWBKLJAACeAABKAADSBKRJBKQHAACeAABIAAFKBKUFAAAeBKslBKjHBKchBKZJAACeBKbLAABIAAEYBKeJAACeBKiLBKhjAAFCAABOAAEYBKrJBKqLBKnhAADUBKpjAABKAABOAAFsAAAOBKynBKxhBKwjAABGAAGSAAGOAACGBL_FBLaBBLJhBLAHBK5lAABsBK7JAACeBK9LAAASBK_jAABGAABKBLIJBLDlAAFiBLFjAABGBLHLAAASAADSAAAOBLZjBLQJBLNlAACcBLPnAAB2AACSBLSLAAASBLYlBLVpAAAWBLXHAAF-AAAOAAFKAABOBLuhBLlHBLeJAACeBLkLBLhlAABIBLjnAAFWAAB8AAGQBLtLBLsJBLpjAABGBLrlAADUAAG4AAAOAAG2BL-nBLzJBLyjAAB2AABOBL9lBL8HBL3pAAAWBL7LBL6jAAFCAABOAAGQAAAOAAGMAACSAAACAACKAAF0BRkHBOZJBM2RBMHTAAAOBMJXAAAiBMLfAABWBM1bBMOZAACeBMwhBMfFBMSDAAHaBMUjAADaBMalBMXLAABIBMZBAABsAAAGBMeBBMdLAAASAAHGAAG4BMvDBMoBBMjLAAG0BMljAADaBMnlAAEcAAHGBMslBMrLAABIAABuBMunAACAAACGAAACBM0jBMznAAEQAABkAACiAACKBN4TBM5XAAAYBM7fAAAUBNZhBNGFBM_jAADaBNBpAAAaBNFZBNEbAACeAACmAAAyBNInAAE4BNYDBNLpAAAaBNTBBNSZBNPbAACeBNRjAADaAACmAAAyBNXlBNWLAABIAABuAACGAAACBN3ZBNuFBNrjBNeDAAAsBNklBNhLAABKBNjBAACcAAAGBNqBBNnpAAAaBNpnAACwAACSAAGMBNtbAACeAAHYBN2nBN1DBNyjAACwBN0bAACeAAHYAAACAACSAAAyBOIhBN7jAADaBODbBN-ZAACeBOCXBOBnAACCAADMAAF0BOHXBOGnAACCAACoAAC0BOSZBOLbAACeBORjBOQXBOPnAAG6AAB-AAC0AABOBOYXBOXnBOWjAAG6AABOAABkAAF0BPpXBOcRAAAiBPQjBOnTBOghAABeBOkZBOjbAAB0AABmBOmnAACwAABkBPPZBPObBOrhAABGBO7BBOyDBOvlAAHEBOxLAAAMAAFKBO4FBO1lAAF-BO3LAAASAAFKBO6fAABaAAAEBPJDBO-FAAAABPGLBPBlAAFCBPDfAABaBPFnAAHeAACWBPIfAABaAABuBPNlBPMLAAFCAAAGAAFoAABmAACOBPonBPThAACCBPnZBPiDBPXFAAAABPdBBPaLAAAMBPclAAB8AABKBPhbBPgTAAB0AABOAABmBPmbBPlTAAB0AABOAABmAADkAAB2BRjTBQijBQFhBPuRAABOBPwfAABUBP2FBP1ZBP0bAABGAABmAAAyBQEDBP9BBP8ZBP7bAABGAABmAAAyBP_nAACwBQDLBQClAABIAACGAABuAAACBQfZBQInAACwBQOFBQNRBQMbAAAgAABmAACSBQeDBQXBBQWRBQTLAAG0BQVbAAAgAABmAACSBQdlBQcLBQbRAADSAACSAAGiAACGAAACBQhnAACwAABkBRinBQ9hBQmRAACABQofAAC8BQ2DBQrFAAB4BQxBBQuLAAB6BQwlAAB8AABKBQ1bBQ0ZAAC6AAAyAABmBQ8FBQ7bBQ6ZAAC6AAAyAABmAAACBRhZBRgbBRRDBRGBBRDLAAHCBRFlAAB8AABKBRIFAAG8BROlBRLLAAG-BRNfAABaAABuBRQfAABaAABwBRZlBRYFBRVBAAHABRXLAAG-AAAGAAACBRfBBReFBRdLAAASAABKAAACAABEAABmAADkAAB2AABgBUiJBR9TBRoXAAAYBR8RBRzhBRsjAABOBRyZBRvbAAAgBRxpAAAaAACmAACyBR7ZBR2bAAAgBR6jBR5nAACwAAFWAADmAACyAAFaBTlRBSyhBSBnAACABStbBSsZBSFfAAA0BSZFBSQBBSJlAAFiBSLXAACaBSNLAAASBSPjAABGAAHGBSSDAAFyBSUjAABGBSYlBSXLAADUAAAGAAB8BSrDBSmBBSdlAAEcBSfXAACaBShpAACsBSjLAAHIBSljAABGAAHGBSqlBSpLAADUAABuAACWAAAEAACyBSxXBSwjAAFYAACoAAC0BTkZBTdbBTcnBTLDBS4FAAFyBTCLBS7BAAHIBS9jAAHcBS_XAACaBTBlAAHKAAGSBTEjAAHcBTKlBTHBAAB8BTJfAAA0AABuAABIBTNXAACaBTVlBTUFBTRBAAHOBTTLAAHKAAAGAAACBTbBBTaFBTZLAAASAABIAAACAAEsAAFWBTjjBTiXBThnAAG6AAFWAAC0AADmAACyBUhXBTwjBTpnAAG6BTvZBTubBTthAABGAAFWAADsAACyBUgbBUfnBUGDBT1FAAAABT7BBT4LAAAMBT6lAAB8AADSBT9fAAA0BUFlBUEZBUDLBUChAADUAABOAABuAACyAADoBUWlBUNBBUKFAACGBUMfAAA0AAAEBUVZBUQfAAA0BUULBUThAADUAABOAAAGAACyBUeBBUdLBUafAAA0BUcFAAASAAAEAADSAADqAADwAADsAAFaBVQZBVBnBUuhBUnRAACABUtTBUqjAACwBUsbAAC6AABmAAAOBVAjBUxTAACwBU_XBU6DBU1FAAAABU5RBU4bAAHcAABmAAAOBU-RBU9bAAHcAABmAAAOAABgAADaBVJXBVIjBVHhBVGbAABGAABmAAFWAAB2BVPRBVObBVNTAAAgAABgAABmAAFaAACyBhlHBdSnBVpXBVWhAACCBVYRAAAwBVaNAAAuBViJBVdjAAG6BVhbBVgTAACYAABOAAC4BVoZBVnbBVmTAAB0AAAoAABmAAAmBYXhBVsfAAC8BXEDBVvNAAFWBWdJBVyjAADaBWITBV1RAAAOBWHZBV4FAAB4BWALBV7BAAB6BV9bAACeBV_lAABIAADABWGBBWDbAACeBWFlAAB8AAEIAAA8AAAmBWcbBWVLBWMBAAB6BWOZAACeBWURBWRFAAB4BWTlAABIAAGSAAAmBWblBWYFAAB4BWaBAAB8AAA8AAFQAAA4BXDTBXCbBWhFAAB4BWzBBWqRBWlLAAB6BWnjAABOBWplAAB8AABKBWyZBWtLAAB6BWvjAABGBWxlAAB8AABKAAAmBXBLBW6RBW3jAABOBW5lAABIAABwBXAZBW9lAABIBW_jAABGAABwAAAmAAA8AABAAAAoBYWFBX_TBXaRBXJjAABOBXLJAAAOBXNNAAFWBXZbBXUBBXRlAABsBXTLAAASAABKBXYlBXXLAABIAAAGAABEAABABX-ZBXdNAAFWBXvbBXklBXhBAABsBXjLAABIAAAGBXmJAACeBXsBBXpLAAASBXrjAABGAABKBXujAABGAABEBX9JBXyjAADaBX4lBX1BAABsBX3LAABIAAAGBX8LBX7BAAASAADEAAEIAABAAAAmBYVbBYCNAAFWBYUJBYFZAACeBYTRBYIjAADaBYOlBYLBAABsBYNLAABIAAAGBYSBBYRLAAASAAFQAAFUAAAmAAAoAAA4AAAABbhZBaKbBYbJAACeBZhNBY4DBYfpAACkBYpBBYilAAB8BYkLAAAGBYoTBYnRAAAgAACsAAGcBY3RBYsTAAAgBYuFAAAeBY2LBYxfAABaBY1jBY0lAAFCAAGeAACuAAAcAACsBZgFBZJBBY8fAABaBY-pAACkBZIRBZBTAAAgBZDLAAASBZHjBZGlAAF-AAGcAACuAACsBZbRBZMTAAAgBZWlBZPfAABaBZVLBZSjAAFCBZUpAACkAACuAAGQBZajBZZpAACkAAGgAAFUBZflBZepAACkAACsAAEcAAAABaJTBZkRAAAgBZ4FBZtBBZqlBZppAAGeAACsBZsLAAASAAEWBZxDBZwpAAGWAACsBZ3lBZ2LBZ1jAAFCAABCAAAGAAEcBaIDBaBBBZ8lAAB8BaALBZ_pAAF8AACsAAEWBaHlBaGLBaFjAAFCAABCAAA8AAGOAAAAAAAoBbgTBaNfAABaBafRBacNBaVDBaSjAADwBaUpAACkAACmBabFBaYjAADwBaapAACkAACmAAAABaeJAAAOAABABbfjBbADBaxNBakFAAAeBaqBBanJAAB2BappAACkAACsBawlBatJAAB2BavpAACkAACsAAGOBa_JBa0FAAD2Ba6BBa3LAAGGBa5lAAB8AAEWBa-lBa9LAABKAAA8AAGOAABABbeFBbPBBbKJBbFlAACcBbHNAAB2BbJLAAASAAEWBbONBbNpAACkAACsAABABbdlBbWJBbTNAAB2BbVLAABKAAAGBbcNBbbLBbapAACkAACsAAD8AABAAAEcAAAAAACgAAA4BdRRBcWTBcJjBbmJAAAOBboNAADwBb6lBbzFBbsBAADWBbuLAADSBbyDBbxpAAGWAACqAAAGBb5DBb2BAAB8Bb4LAADSAAA8AAAABcILBcDDBcCpBb_BAAF8BcBFAAGWAAHUAACqBcHFBcGBAAASAAEyAAAAAAEuBcLJAAAOBcVNBcQDBcPpAACkAACqBcUFBcTpAACkAACqAAAAAADkBdQjBdDJBcuFBcbDAAD2BctbBcmBBcffAAA0BchlAACcBcjNAAB2BclLAAASAABMBcoNAAB2BcslBcrLAABKAAAGAAEyAAA4BdCDBdBbBc6BBczLAAGGBc1NAAB2Bc3fAAA0Bc5lAAB8AABMBc8NAAB2BdALBc_lAABKAAHUAAA8AAA4AAAABdPNBdIDBdHpAACkAACqBdOFBdNbBdMpAACkAACqAAA4AAAAAAAoAABqAAAmBgGTBezRBdWJAAAOBd-bBdZZAAAgBd9hBdcjAABOBdsFBdjBBdglAABsBdiLAAASAABKBdnDBdmNAAAeAAB2BdrlBdqLAABIAAGGAAB8BduXAAAwBd8DBd3BBd2NBdzLAAAGBd1lAAEsAABKAAB2Bd7LBd6lAABIAACGAAGaAAAAAABkBeyjBebFBeOlBeDBAADWBeFhAABOBeNZBeMNBeJDAAAeBeLLAADSAAD8AABmAABkBeaLBeRBAAASBeThAABOBeZZBeYDBeXNAAAeAABmAAB8AABkAAFABevDBeehAABOBeuZBehfAABaBetNBeoBBelLAAAGBenlAADqAAFABeslBerLAADSAAEqAACWAABAAABkBexXAAAwAAAAAACoBgFhBgEZBfbbBe4JAACeBe6jAABGBfKFBfBBBe-LAAASBfAlAABsAABKBfFDBfENAAAeAAB2BfJlBfILAABIAAGGAAB8BfMXAAB0BfaDBfVBBfUNBfRLAAAGBfTlAAEsAABKAAB2BfZLBfYlAABIAACGAAGaAAAABgDjBfeJAADaBfuFBflBBfilAABsBfkLAAASAAFABfpDBfoNAAAeAABmBftLBfslAABIAAB8AAD8Bf-DBfxfAABaBf9NBf4BBf1LAAAGBf3lAAEsAAFABf8lBf7LAABIAAEqAACWAABABgCXBgBfAABaAAAEAAAAAACoAAAmAACABhkbBg3ZBgKJAACeBg2jBgRXBgOhAABGBgQRAAAwAACABgjFBgiNBgVhAABGBgbBBgYLAAASBgalAAF-AAFEBgdDAAAeBghlBggLAAFCAAEUAAB8AAAoBg1DBg0NBgnhAABGBgvlBguRBgrBAAFGBgtLAAFCAAEYAACABgzBBgyLAAAGAAFEAACGAAAoAAAAAACwBhjhBhijBg7JAADaBg_XBg-RAAAwAAAmBhhNBhSDBhRRBhKlBhFBAAEsBhHFAAAeBhJLAABIAAEYBhMFAAAeBhQBBhPLAAAGAAFEAACGAAAmBhgFBhZBBhWlAABsBhYLAAASAAFEBhfLBheRBhdlAABIAAB8AAAmAAEUAAAAAAAoAACwAABkAAA4BrRJBm-nBj7NBhqXAAAuBieDBhtjAAB2BhvpAACkBidbBiIZBh7BBh0lAAB8Bh2LAAAGBh6RBh5TAAAgAACuAAGuBh_RBh-TAAAgAACuBiBFAAAeBiHlBiGLBiFhAADUAACsAAFeAAGeBicRBibhBiQBBiNlAAB8BiPLAAAGAAGkBiSFAAAeBialBiZTBiWLAAFKBiYfAAA0AAEiAACuAAGeAACqAAAmAACmBj6FBihjAAB2Bi_BBikpAACkBi-bBizZBiofAAA0BiyTBirRAAAgBitLAAASBixhBiwlAAFiAAGuAACsAACuBi9RBi8hBi3LAAASBi7lBi6TAAFmAACuAAGkAACqAAAmAACmBjdRBjQTBjHZBjEbAAAgBjGpAACkAACmBjJpAACkBjPlBjOLBjNhAAFKAACqAAFqAAGgBjcbBjblBjWZBjVpAACkAACuBjahBjZpAACkAACuAABqAAFUAAA4Bj5ZBjybBjnlBjmLBjjhAADUBjlpAACkAACsAAG0BjxhBjwLBjvTBjsfAAA0BjupAACkAAGgAAFUAAG0AAEcBj4TBj3hBj2pAACkAACmAAC4AAA4AAAmAAAABm9RBm8ZBkFXBkAjAAG6BkCTAACYBkEbAACaAAA4BlfTBk4FBkdjBkKfAACIBkUBBkNlAACcBkPDAAD2BkRhAABOBkTLAAASAABIBkWDAAD2BkYhAABOBkclBkbLAABKAAAGAAEsBkfbAAAgBkvlBkkBBkjhAAFmAADmBkuhBknfAACIBkpLAAFKBktDBkspAAGWAACmAAAGAADmBk3LBkyBAAASBk2DBk1pAAGWAACmAADEAAEIBleDBk7fAACIBlNBBlEjBk_LAAGGBlBhAABOBlDlAAB8AABIBlGbAAAgBlIlAAB8BlMLBlLpAAF8AACmAAEIBldLBlWlBlRhAAFKBlTbAAAgBlVjAABKAADmBlYbAAAgBlcjBlbhAABOAAGUAADAAAA8AAAABm7bBmMjBl5FBluBBlllAACcBlnfAAA0BlpDAAD2BlrLAAASBlthAABGAABIBlwDAAD2BlyfAAA0Bl4LBl1lAABKBl3hAABGAAEsAAAGBmLDBl8fAAA0BmEBBl_LAAGGBmBhAABGBmDlAAB8AABIBmKLBmHlAABKBmJhAABGAAGUAAA8AAAABmolBmfFBmUBBmRfAAA0BmTpAAGeAACuBmehBmXfAAA0BmZLAADUBmdDBmcpAAGWAACuAAAGAAFOBmnDBmiBAAB8BmmLBmlhAADUAAFOAAA8AAAABmyBBmxLBmsFAAASBmwDBmvpAAF8AACuAAAAAAFQBm6DBm5FBm4LBm3pAAGWAACuAAFQAAGSAAFUAAA4AACyAAA6BqARBolZBn4TBnDXAACYBnfFBnGbAAAgBnejBnTlBnKBAACcBnMhAABOBnOLAABKBnSDBnRNAAAeAAFWAAB6BnVhAABOBnZBBnYLAAASAABIBndDBncNAAAeAAFWAAB8AACoBn3DBnibAAAgBn2jBntBBnmhAABOBnsNBnpLAAAGBnrlAABEAABIAAFWBnxLBnwlAABKAACGBn1NBn0hAABOAACEAAA8AACoAAAABokbBojjBoMFBn9hAABGBoDBBoALAAASBoClAACcAABIBoHDBoGNAAAeAAFWBoLlBoKLAABKAAB6AAB8BoOXAACaBoiDBoZBBoShAABGBoYNBoVLAAAGBoXlAABEAABIAAFWBodLBoclAABKAACGBohNBoghAABGAACEAAA8AAAAAACwAAA4Bp_hBpWTBo9FBo0lBorBAAFmBozNBoujAABOBowDAAAeBoyLAAFKAAFqAACyBo8LBo7NBo4BAAASBo6DAAAeAAB8AACyAAFgBpTDBpSNBpLlBpCjAABOBpKbBpFBAAFoBpHfAAA0BpJLAAFKAAEiAACoBpRLBpOBAAAGBpQXAACYAACGAAFgAACyBpVXAACYAAAABp-bBpZfAAA0Bp9NBpsDBpdFAAAeBplBBpkjBphLAAAGBpjlAABEAAFgAACwBprlBpqjBppLAABKAAEiAACwAACWBp8FBp1BBpylBpxjAACcAACwBp0LAAASAAFgBp7lBp6LBp5jAABKAACwAAEeAAB8AAAEAACyAAA4AABkBrQhBrPZBqKXBqFTAACYBqJjBqIbAABGAAA4AACwBrONBqvDBqcbBqVlBqQBAAFkBqSLAADUBqUFAAAeAAFeBqbLBqYBAAAGBqaFAAAeAACGAAFcBquTBqfFAAAeBqnBBqmjBqjLAAAGBqllAABEAAFcAACoBqtlBqsLBqrjAABKAACoAAFeAACGAAA4BrNFBrABBq3bBq0lAAFiBq2LAAASAAFcBq_TBq-jBq7lAACcBq9LAAASAAFcAACoAAA4BrMLBrFbBrElAADUAAB8BrLTBrKjBrJlAABKAAB8AACoAAA4AAE0AAAAAAA6AAAmAACABs_NBsenBsLZBsCRBrXXAAAuBrrDBrapAACkBrkTBrhhBrejAABOBrgbAAAgAACmBrjbAAAgAAGmBrqbBrphBrojAABGAACuAAGqAAA4Br3TBr2FBrvbAAAgBrxpAACkBr1hBr0jAABOAACmAAGmAAAABsBbBsAFBr7pAACkBr_hBr-jAABGAACuAAGqAAAAAAA4BsEpAACkBsKhBsJbBsIjAABGAAGwAAGyAACsBsdTBscRBsPpAACkBsbhBsSXAAAuBsWDBsVjAABOAAGoBsaFBsZjAABOAAGoAAAAAACqAAAmAAA2Bs2RBsvZBsoTBsjbAAAgBsnjBsmhAABOAAE2AACoBsubBstjBsshAABGAAE4AACwAAA4Bs1TBs0hBszjAABOAAESAABkAAA2Bs-hBs9ZBs8jBs7bAABGAAGyAAEQAAAmAACABtHTBtGRBtFZBtEbAAAgAABmAACyAAA6AAAoCB0NB3DHBvKJBuJVBtORAAA6BtQTAAAoBt2ZBtTbAACeBtxnBtWfAAD4BtYjAAB2BtwXBtlFBtgBBtdLAAA8BtflAACGAAC-BtiDAAAABtkhAAFWAABOBtrBBtqDBtphAAFWAABOAAAEBtvlBtuhAAFWAABOAADAAACKBt1hBt0jAADaAACoAAB-BuChBt5jAADaBuBbBt-BBt9nAAFWAADMBuAnAAFWAADMAAAgBuIXBuHnBuGjAAB2AABOAABkAAF0BudnBuMjAAB2BuOhAAFWBuYRBuRTAAAOBuTXAAHgBuXZBuWbAACeAAA4AABqBucZBubbAACeAAC4AAAmBvBhBugjAADaBvATBu_bBuoDBulRAAAOBunZAACeAAAmBu6FBuvBBusRAAAOBuuZAACeAAAmBuzLBuylAABIAAB8Bu5fBu2RAAAOBu4XAACKAAAMAAAQBu-XBu9fAACKAAAEAAAAAACoAACwBvJRBvIZBvFTAAAOBvHbAACeAAA4AABkAACABzkVBxNnBvORAAA6BwCZBvRfAAD4BwBbBvUTAADeBvoBBvdDBvYlAAB8BvaLAAAGBvchAAFWAAFKBvnFBvmXBvhLAAA8BvjlAACGBvlhAAFWAAFKAACYAAAEBv2FBvtDBvsXAAAAAACYBvvhAAFWBv1lBv0LBvzjAAFCAABOAADCAAHoBv-lBv9LBv6hAABIBv8jAAFCAABOAAASBwAhAAFWAAFmAAA0BxMXBwrFBwQBBwHLAAA8BwJlAACGBwLhAAFWBwPjBwOTAACwAAFKAABKBwSDAAAABweTBwVjAACwBwbbBwYhAAFWBwafAACKAADgBwdhAAFWAABGBwghAAFWBwqbBwplBwofBwnLBwmjAAF6AABOAAD-AACIAAEyAAAgBw3TBwujAACwBw0bBwxhAAFWBwzfAACKAADgBw2hAAFWAABGBw5hAAFWBxLbBxCBBxBDBw-lAAB8BxALAAAGAAFKAAD6BxKlBxJfBxILBxHjAAF6AABOAAASAACIAAFmAAAgAAF0BzXjByqbByFZBxSTAADeBxuLBxVlAAFCBxhBBxgXBxZRAAA6BxbDAAAGBxdFAAA8BxffAAD4AAAEAACYBxpFBxkRAAA6BxoXBxnDAAAAAAB8AACYBxtXBxsfAAD4AACWAACGByEXBxxRAAA6Bx9BBx6lBx1DAAFGBx3FAAFMBx5fAAD4AAAEBx8hAABGAAFKByDFByADAAAAByCfAAD4AADCAAASAACYByphByIRAAA6ByKTAAFOByoXBybDByUlByPBAAEsByRLAABIByTFAAAAAAASByWFAAAAByaBByZLAAAGAAGYAAGIBynFByiBByflAAGUByhLAAA8AAGYBymLByllAABIAAB8AAD-AAD6AACYAABkBzWXBytRAAA6BzNTBy8DByxhAAFOBy7ZBy4BBy1LAAAGBy3lAAFUAAFABy6fAAD4AAA0AABkBzMFBzDBBzAlAAGSBzCLAAA8AAFABzLLBzGhAAFOBzKZBzJfAAD4AAA0AABkAAD8AAD0BzVZBzSDBzRfAAD4AAA0BzUfAAD4AAA0AAAgAAFuBzjbBziXBzhfBzcZAAD4BzeRAAA6BzgTAACKAADMAADOAAG6AACoB2OTB09bB0ChBzpnAAFWBzvjBzsRAABOBzuZAABGAAAmBz1DBz0XBzzfAACKAADOAAG6B0BFBz8BBz7XBz6fAACKAADOAAG6B0ALBz_lAABIAAB8AAGGAAD2B0MRB0FZAAAgB0LnB0IXAAHgB0KjAADwAAF2AABkB08ZB07nB0QfAAHkB0kDB0XBB0UlAAB8B0WLAAAGAAHiB0dFB0cjB0bpAAGWAACsAAEOB0jlB0ijB0hLAAFCAAASAAEOAAHmB00BB0zFB0yjB0tlB0qXAACGB0spAAGeAACsB0xLB0wpAAHqAACsAAHiAAEOAAAEB06lB05LB04jAAFCAAEOAAAQAAEcAACAAAAmB2FjB1kRB1BnAADwB1RDB1EhAABOB1QZB1LBB1ILAAAGB1KlAADqAAFAB1PfB1OXAAAyAAFuAAA0AABkB1jFB1eBB1VhAABOB1dZB1cXB1ZLAAFsB1blAAGSAAFAAAFuAABkB1iLB1hlAADSAAB8AAD8AAD0B2EZB1thB1sfB1pnAACQB1rXAAHSAAFuAAA0B1zDB1ynB1xfAAHkAAA0AACAB2DFB16BB15nB14fAAHkAAA0AACAB2CLB2BlB2AnB1_fAAHkAAA0AACAAAEcAAD8AAD0AAAmB2NnB2IhAAFWB2MRB2LXAAHgAAFuAAC4AACoB3CXB2ZnB2SRAAHgB2UhAAFWB2YZB2XfAAHkAAAUAAAmB3BjB3AbB25ZB2kLB2fhAABGB2jRB2ifAAAyAAAUAACAB24lB2vBB2ohAABGB2upB2rDAAFGB2tFAAGeAAAsAAAaB23fB22pB2zRAAAyB21hAABGAACAAAAaAAAUAAFEB2_hB2-RB29fAAHYAAAUAAAmAABkAAA4AACwAAAYB_NZB8IJB4tVB4EhB3PRB3KjAABCB3MbAABSB3OnAACAAACoB3RTAAAoB35bB3UjAABGB3WfAABAB3qBB3dDB3alAAFkB3cLAAAGAADSB3pFB3iLB3hXAAA8AAAwB3olB3nXB3mnAACGAADQAAAwAADSAAAEB30FB3vDB3uXAAAAAAAwB3zLB3ylAADUAADYAADCB34lB33LAADUAAASAADWB4DXB3-jB39fAAHQAADcB4CfB4BnAACQAACoAADcAAAwB4inB4HjAAB2B4NbB4KTAAAoB4MRAABSAABOB4hXB4QTAAAoB4gfB4dFB4YBB4VlAACGB4XLAAA8AABIB4aDAAAAB4cRAAAyAABOB4fRAAAyAABOAABQAAC2B4sXB4rfB4mbAABAB4oTAAAoB4qRAAAyAAB-AAC8AACCB6tRB5KjB4xnAAB2B43hB40TAABOB42bAABGAAA4B49DB48XB47fAAAyAAC8AACCB5JFB5EBB5DXB5CfAAAyAAC8AACCB5ILB5HlAABKAAB8AAB6AAB4B58TB5NbAAAgB53hB52nB5RXAABiB5lDB5aBB5VlAAB8B5XLAAAGB5ZfAACQAAC-B5kpB5dFAAGWB5jLB5gfAACQB5ilAAFKAADAAAASAACmB51FB5wBB5vpB5qlAAGeB5sLAAHqB5ufAACQAAC-AACmB50LB5zlAAFKAADEAAAMAAAAAACoB57XB56fAAAyAABQAAC2B6sbB6nhB6mnB6BXAACSB6RDB6IBB6FlAAB8B6HLAAAGAAHsB6MFB6LpAAGWAACuB6QlB6PLAADUAAASAAGSB6lFB6gBB6ZLB6WfAACQB6YpAAHqAACuB6flB6cfAACQB6epAAGeAACuAAHsB6klB6jLAADUAAAMAAFUAAAAAACwB6rXB6qfAAAyAABUAABeAAA4B8HXB64nB6xjAAB2B6zTAABiB63hB62fAACQAABWAABOB8GhB7ljB7ODB7FlB6-bAABGB7ETB7BBAABEB7DfAAHSAABWAAA4B7NLB7KTB7JfAAHSAABWB7MbAABGAAA4AAFcB7aLB7ZFB7SbAABGB7YTB7VBAAEYB7XlAABKAAB8AAA4AAHaB7kBB7jFB7ilB7fTAAGSB7hbAABGAAA4AAFcAAHaAAG0B8FTB70DB7zbB7uLB7rBAAAGB7tfAACKAABWB7ylB7xfAACKAABWAAFcAACoB7-BB79FB78bB75LAAEYB77fAACKAABWAACoAAHaB8ELB8DbB8ClAADUAAB8AACoAAG0AACwAACAAAAiB-ebB9NRB8chB8VVB8OjAABGB8QnAACAB8UXB8TfAAAyAADOAAG6B8XTAAAgB8bXB8afAAAyAAAUAAAYB8eTAAAgB86VB85XB8qFB8nnB8kDAAAAB8mjAAHcAADaB8pfAAAyAAC8B84jB8tnAAHcB83DB80BB8xlAAE-B8zLAAAGAABIB82fAAAyAAC8AAB4AADaAACYB9MXB9LnB9KpB9HFB9EBB9BlAACGB9DLAAGiAABIB9GfAAAyAAAUB9JfAAAyAAAUAAAaAAE4AAAYB-XVB-WXB9xjB9wTB9ThAABGB9jFB9WnAACwB9cBB9ZlAAGSB9bLAAA8AABIB9eDAAAAB9iLB9hfAACKAAC8AAB6B9lnAACwB9vDB9sBB9plAAFUB9rLAAAGAABIB9ufAACKAAC8AAB4AAAOB-VhB-CnB9_FB92DAAAAB98BB95LAAA8B97lAACGAABKB9-TAAC6AAAOB-BTAAC6AAAOB-UfB-RLB-KFB-HBAAA8B-JTAACKAAAOB-QDB-NBAAAGB-PlAABMAACcAAD2B-TTAACKAAAOAADOAADaAAAwB-dXB-cTB-bfAACKAABWAAAOAAAiB_MXB_LfB-shB-jRAAAyB-rVB-mnAACQB-qjB-pTAAHSAAAOAACoAAGyB_KnB_JpB_AFB-1BB-ylAACGB-0LAAGiAABIB-3DAAEMB-5RAAAyB-_TB--VB-9jAACuAADaAAGyAAAOB_CRAAAyB_IVB_HTB_GjAACuAADaAAAOAAGyAAGEAAE2AAA0AAFuCA_JCA-XCALnB_STAABiCAKfB_VjAAB2B_1VB_sFB_hBB_alAACGB_cLAAA8B_ghB_fRAACAAADSAABIB_jDAAAAB_phB_mRAACAB_obAABAAAAgB_rbAABAAABGB_yhB_vRAACAB_xbAABAAAAgB_0bAABAAABGCAJRCAIpCAFFCAABB_7lAACGB_9LAAGiB__hAACSAABICACDAAEMCAEhAACSAABqCAHhAACSAABqAACuAAAmAABYCA9fCAaVCAZhCAQTAAAoCAWRCATjAABCCAVpAACsAADyCAYbAABAAAAgAABkCA8hCAjTCAiRCAfjAABOCAhbAACKAACoAAAmCA7jCAqLCApbCAoRAAHYAAAmAAA4CA6lCAzDCAyRCAvBAABECAxbAAHYAAA4AAAmCA5BCA4FCA3RAAGOAAAmAAA-AAFqAAFgAACwAABkAABYAABoCBzXCBybCBxfCBETAACKCBwVCBNhCBMRCBJnAACACBLjAACgAAESAAAOCBvjCBgFCBXLCBSBAAA8CBUDAAAACBWlAAF6AAEyCBflCBaDAAAACBeBCBdnAACGAABkAAFqAABICBuDCBplCBopCBlBAAGgCBnLAAF6AAASAACqCBtLCBsBAAAGAABsAABIAAA-AADaAAA2AABYAACeAABoCJuXCJtfCGeZCEJbCB6RAAAyCD4VCB9TAACKCDJnCCmFCCBDAAAACCRBCCElAACGCCGhAACQCCMJCCJLAAEqCCLHAACeAABICCQHCCPLAAEiAAFKAAAOCCThAACQCCdHCCWJAACeCCclCCbLCCajAAFCAABOAAAGAAFoCCllCCkJCCjLCCijAABKAABOAAAGAAAOAAEsCCohAACQCC6BCC5DCCyJCCtLAAEoCCvlAAB8CCxHAACeAABICC0lAAB8CC4HCC3LAAEeAAFKAAAOAAAeCDElCDDLCDCjCC_HAAFCCDBJAABKAAAOAABOAAASCDIHCDHJAACeAAFmAABsCDzHCDMJAACeCDyjCDxpCDiDCDZLCDSBAAEeCDUhAABGCDWFAAAACDYlAAFCAAFmCDbFAAAACDhBCDehAABGCDglAAGgAAFKAAASCDsBCDrFCDmLAAEiCDohAABGCDqlAAGeAAFKAAAeCDwlCDvLAAFCAAAGAAB8AACMAAB2CD3jCD2hAABGAAFWAADwCEAhCD7TAACKCD_JCD-HAACeAAA6AAAoCEIHCEHpCEEJAACeCEGTAACKAAAoAAAWAAA6CGHnCFUVCENhAACQCFTJCEujCERTAACwCETRAAAyCEhFCEWDAAAACEcBCEZlAACGCEbLAAGaAAEgCEgLCEflAABKAAEmAAAGCEpBCEoDCElLAAGGCEnlAAB8AAEgAAAeCEtlCEsLAABKAAASAAEkCFCFCExDAAAACE7lCE0BAACGCE6HCE3RAAAyCE5TAAECAABOAADmCFBHCFABCE_LAAEiAAEIAADEAADmCFKlCFJHCFGRAAAyCFITAAECAABOAADmCFSBCFRHCFORAAAyCFQTAAECAABOAADmAAEKAABmCGGpCFXRAAAyCFZhAACQCF1lCFoFCFdBAACGCFnHCFgDAAEMCFmJCFljCFkLAABKAAAGAAC4AABmAAA6CF0JCFzHCFyjCFxDCFuBAAB8CFwLAABKAAASAAAeAAC4AAA6AABmCGFTCGEJCF_BCF-LCF7FAAEYCF9DAAEUAAAeAAEWCGDDCGCFAAEMAAEaAAEcAABmAAA4AAAWCGdJCGcpCGLRAAAyCGVTCGQVCGPjAACuAACoCGUhCGTjAAHSAACoAACACGbjCGaHCGZhAADaAAB-AADsAACoAACMAABmCJsHCI3JCHYhCGxRCGoVCGlnAACACGnpAACsAACMCGqjAADaCGwpCGtTAAAOCGvnAACSAACwAAAWCHXVCG2TCG1pAAGqAACMCG4jAADaCHWnCHHFCHABCG9LAACECG_lAACGAAEGCHCDAAAACHGlCHFLAABIAAAGAADKCHPlCHODCHLBAAB8CHNLAABIAAASAAAeCHVBCHULCHTDAAB6AAAeAAEGAAEEAADMAAAmCI2pCHzRCHsVCHdjAAGwCHpLCHkBCHhFAAFeCHjDAAG0AAAeCHmlAAGuCHobAAEAAABGCHrbAAEAAABGCHuTAAAOCHyjCHxnAAGKAABkAABqCI1VCISTCIDFCH8BCH5lAAGeCH7LAAAcAAEuCH-DAAAACIClCIBLAAGcAAAGAAEyCILlCIGLAAGcCIKBCIJDAAGgAAAeAAASCIRBCIOjAACuCIQbAACKAABGAAEwCI0jCIjFCIinCIXDAAAACIdBCIalAACGCIcLAAGaAAEuCIhlCIgLAABKAAAGAAEyAABkCIrlCIqDCInBAAGgCIpLAABKAAASAAAeCIzBCIybCIxDCIwLAAEoAAEuAAAeAAAgAAEwAABOAAAmAACMCJrbCJGhCJDRCJAVCI9nAACACI_jAACgAAB2CJCTAACKAAAoCJFTAACKAACOCJITAACKCJqVCJpRCJonCJZFCJODAAAACJUBCJRlAACGCJTLAAFeAAEuCJYlCJXLAAFcAAAGAAEyCJhlCJcLAAFcCJgBCJfDAAB8AAAeAAASCJnBCJmLCJlDAAE0AAAeAAEuAAEwAABkAACOAAAoAABmAACyAADuAAAq"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0422


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0422

open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 8), (3, 5, 9), (3, 5, 10), (4, 5, 8), (4, 5, 9), (4, 5, 10)]

private theorem triangle_roster : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem fixed_weights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster triangle_roster fixed_weights

#print axioms weights_checked

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0422
