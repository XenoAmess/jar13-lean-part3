module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0223

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1792, 1472, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 130, 132, 136, 144, 257, 258, 296, 304, 513, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [66], [68], [130], [72], [257], [513], [132], [258], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3084, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18444, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33984, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3238, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33958, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨34448, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨1049792, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1616, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨3728, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1050256, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13104, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨26160, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨1692, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨13210, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨21760, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨26266, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨197376, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1179657, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1196037, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨1134592, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨22784, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨24582, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨24672, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨153, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨209050, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨1116416, ⟨[(0,8), (4,8), (0,10), (4,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2704, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40970, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572876, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393370, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨329056, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨339968, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨393317, ⟨[(1,6), (3,6), (2,7), (3,7), (1,10), (2,10)], [66]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197893, ⟨[(1,6), (3,6), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨786528, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨1311840, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨591104, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨412256, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨393219, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨1313283, ⟨[(1,6), (2,6), (1,8), (4,8), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨526947, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1635, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨39168, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨1313328, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨1310880, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43568, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨41120, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19024, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨18624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1182208, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨43523, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨1351680, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨350218, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2757, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26634, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788490, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590597, ⟨[(1,6), (3,6), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨656896, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨655440, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨655365, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨602208, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨668512, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨13157, ⟨[(1,6), (3,6), (2,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨14602, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1180752, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨2569, ⟨[(1,6), (4,6), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526348, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14752, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24659, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨1179845, ⟨[(1,6), (3,6), (3,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233530, ⟨[(2,6), (4,6), (1,7), (2,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610304, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26115, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨210438, ⟨[(2,6), (3,6), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨13574, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨1541, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨199056, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394758, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨787971, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨406272, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨419328, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨427680, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1590, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨1049766, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1737, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨210634, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨13770, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨24778, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨208944, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨210604, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [72]⟩⟩,
  .edge ⟨13740, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [72]⟩⟩,
  .edge ⟨24748, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨34313, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394924, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨393264, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26281, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨13225, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨209065, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨393385, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨13664, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨210528, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨394848, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨526485, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33804, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049612, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427530, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1181184, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨394954, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨208982, ⟨[(2,6), (3,6), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨13142, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨208899, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13059, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨1073162, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1126410, ⟨[(2,6), (4,6), (0,9), (2,9), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179740, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1150976, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨393302, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨364554, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430858, ⟨[(2,6), (4,6), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37724, ⟨[(3,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37641, ⟨[(1,6), (4,6), (0,8), (1,8), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233481, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233564, ⟨[(3,6), (4,6), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨442458, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819210, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3221, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1704080, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655561, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨668618, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨786634, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨526528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602314, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨557248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨668422, ⟨[(2,6), (3,6), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨786438, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨602118, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨3642, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199109, ⟨[(1,6), (3,6), (3,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨408005, ⟨[(1,6), (3,6), (3,7), (4,7), (0,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14790, ⟨[(2,6), (3,6), (3,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨211654, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395974, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨406789, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788537, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26681, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414470, ⟨[(2,6), (3,6), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨1179792, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348166, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨1217280, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨233616, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37776, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41158, ⟨[(2,6), (3,6), (3,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨236032, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨37829, ⟨[(1,6), (3,6), (3,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233669, ⟨[(1,6), (3,6), (3,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1180677, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨328602, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨217093, ⟨[(1,6), (3,6), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨42080, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨208997, ⟨[(1,6), (3,6), (2,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨3178, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179811, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21253, ⟨[(1,6), (3,6), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨233635, ⟨[(1,6), (2,6), (2,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37795, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417797, ⟨[(1,6), (3,6), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨57401, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨57491, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688272, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688291, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49318, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198089, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨197968, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨679939, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨3161, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41990, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨49241, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396438, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328966, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨565254, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨1573013, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨377750, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨623504, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1115024, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328451, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨1323920, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (2,9), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1586070, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1062154, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526853, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨655459, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨799644, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (2,9), (2,10), (3,10)], [72]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590748, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [72]⟩⟩,
  .edge ⟨407952, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1835018, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819347, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655414, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨34467, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573030, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1348355, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (4,9), (2,10), (4,10)], [66]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114889, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310730, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33881, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328549, ⟨[(1,6), (3,6), (2,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨1572970, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24629, ⟨[(1,6), (3,6), (1,7), (2,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨786515, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨786485, ⟨[(1,6), (3,6), (1,7), (2,7), (2,10), (3,10)], [66]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328496, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨328534, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨1049689, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590672, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨590793, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨328617, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨406985, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨799689, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (1,8), (0,9), (2,9), (2,10), (3,10)], [66]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21328, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨348256, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨1064972, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657417, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42067, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨1311827, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨1572953, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114972, ⟨[(3,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657466, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨799493, ⟨[(1,6), (3,6), (0,8), (1,8), (0,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨679984, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1065152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434268, ⟨[(3,6), (4,6), (1,7), (3,7), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696368, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨406864, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨26771, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41068, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788016, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨42037, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨18949, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨1192714, ⟨[(2,6), (4,6), (0,8), (1,8), (0,9), (2,9), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414560, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨406940, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨33941, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1049749, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨396453, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1220611, ⟨[(1,6), (2,6), (2,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨1204227, ⟨[(3,5), (4,5), (1,6), (2,6), (2,9), (3,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨49258, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49301, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BToFAZ1HAGKVAD7PAAGNAADAABMJAAJBAAA6AAtDAAMTAAAkAAOpAADiAAQfAADgAASXAAAAAAgZAAbbAAWRAACkAAahAAZjAAA8AABwAAA-AAflAAejAABIAABwAAB0AAshAArRAAklAAF2AAmLAAASAAqbAApnAABWAABSAAB0AABiAAD4AAvTAAAkAAxpAADiAAzXAAAAABLjAA2fAADgABKlABBZABAbAA7LAADOAA9RAAHsAA_hAABMAAA-AAByABJRABIhABFLAADOABHnAABWAABeAAD4AABiAABcAABwACCDABPpAADiABRfAADgABTXAAAAABxTABalABXjAACqABZnAAEeAACEABwbABlZABeRAACkABgLAAASABkjABjhAACiAAA-AADOABndAAA2ABvhABuRABrjAAAsABtnAABWAACEAAA0AAAyAAB0ABzLAAASACBlAB8ZAB7bAB4hAABMAB6RAACkAAA-AABoACARAB_hAAF2AAD4AABiAABkACmBACfjACGTAACmACIpAAAuACKXAAAAACedACNfAAAEACThACQZAAFMACSRAABQAABiACdRACabACXlAAFcACZLAADIAABkACcZAAAoAAD4AAA-AABsAChTAACmACjXAAAAAClpAADiAABwADCdACppAADiACrXAAAAACtfAAAEAC7TAC2jACzlACyLAADMAAAGAC1nAACCAAGsAC6LAC5bAADIAAH2AAAGADBlADAbAC_LAADIAAAGAAByAABcADenADFpAABEADHXAAAAADdTADKjAACCADcbADbLADOfAABqADWZADRRAADGADVhADUlAABMAABaAAA-ADaRADZhAABWAAAyAAA0AAAGAACYAABsAD6LAD5bAD4lADjpAABmADrZADmXAAAAADqTADpjAADMAACEAABsADtfAABqAD3hADwXAAAAAD2RAD1TAD0jAAAsAACEAABsAAA0AAAyAAGsAACYAAAGAD9pAADiAD_fAADgAEBXAAAAAFHNAEqJAERLAEGTAAAaAEQjAEJlAADOAEPbAEMBAAAWAEODAAAIAABcAAB0AABwAETTAAAaAEpjAEolAEXDAAD6AEfRAEahAAFqAEeZAEdbAAHcAABqAAD4AEnZAEiBAAAWAEmbAElhAABMAAA-AABqAABiAABmAABwAFGjAFFTAE0lAEvBAACmAExLAADcAEzDAACqAAAGAFEbAE_ZAE4BAACmAE-LAE7RAADYAE9hAADaAAA-AABmAFDhAFCRAAAsAABiAAD4AAB0AABAAAE2AGJnAGIdAFnTAFMjAACCAFWbAFPDAAA2AFRBAACmAFVLAFUJAAAiAAE2AAFUAFmlAFfhAFaRAABWAFcDAAEeAFeBAACmAAH2AFlZAFiBAACmAFkDAAEeAAH2AAD4AAB0AGHjAF4bAFrlAAHyAFxhAFuZAACeAFwRAABWAABiAF3RAF0DAAA2AF2BAACGAABcAAA-AGGlAGBRAF8hAABWAGAJAF_LAADOAABqAABAAGFZAGEhAACeAAA-AABiAAB0AABwAABuAABGAP0NAHznAGOPAADAAGkDAGRlAAEeAGTpAABEAGXJAGWLAAAIAABmAGjTAGebAGbXAACUAGdLAAAIAABmAGgXAACUAGiLAAAIAABmAAAeAGyBAGnJAAAWAGvTAGqXAACSAGsjAACGAGupAABEAAE2AGxpAABEAAAeAG0pAABEAHuTAHXjAHULAHBdAG6bAAA4AG8XAAACAG-lAABSAHAfAAAEAAB0AHDJAACEAHPZAHMbAHHRAACKAHJhAACIAHLXAACUAAA-AHOXAACUAAHeAHTRAHShAAAsAAAyAAAoAHWJAACEAAAGAHtLAHgdAHbbAAA4AHdXAAACAHffAAAEAAH2AHsbAHlZAHklAABSAABaAHrRAHqhAHpJAAG2AAE2AAAyAAAoAAH4AAFUAHyJAHxjAACEAADmAAAeAJ_dAH2PAADAAJMJAH5BAAAWAIRDAH8bAAA2AH-pAAHEAIAfAAAEAIQlAIDjAAD6AIPTAIGXAAACAIKRAIJLAAAIAABqAIOhAINLAAAIAABqAAA-AACCAAB0AJBTAIUpAAHEAIsLAIXXAAACAIZfAAAEAIjRAIcZAAHAAIebAAA4AIihAIhjAAAsAAH2AAD4AIrhAImbAAA4AIqlAIpZAAHCAABiAAB0AAA-AIufAAAEAJAjAIxXAAACAI3RAI0ZAAHAAI2hAAAsAAD4AI_hAI-bAI9ZAI8lAABMAABmAABiAABqAAA-AAFUAJLjAJEfAAAEAJGpAAD2AJKlAJJLAADOAAGaAACsAACCAJ8TAJPpAAHEAJ7jAJkLAJTbAAA4AJVXAAACAJXfAAAEAJjlAJeRAJbZAAHqAJdhAAAsAAD4AJihAJhZAAHCAABiAAA-AAB0AJmXAAACAJofAAAEAJyRAJxlAJuZAJtbAACuAABqAJwhAAAsAAD4AABmAJ6hAJ5bAJ4lAJ3ZAABMAABiAABmAABqAAA-AAEOAJ-pAAHEAAAeANtjAKCPAADAALmJALFZAKelAKHDAAD6AKJBAAAWAKTfAKMbAAHYAKSTAKPRAAEAAKRhAAEGAABWAACgAKVLAADOAKdTAKcbAKZRAACuAKbhAABMAABWAABqAAGaALEbAKthAKiDAADqAKkBAAAWAKsTAKnfAAEGAKppAAD2AKrLAADCAABmAACsALDRAK6TAKxBAAAWAKzfAAEAAK1DAADsAK3pAAD2AK5LAAAgAABmAK8BAAAWALCDAK_LAAAIALBpAAD2AABmAACsAABWAAHyALHpAAD2ALlhALYlALLLAADOALXRALODAAD6ALQBAAAWALSTAAAsALWbALVfAAHYAAGaAACgAAAoALkbALjLALcDAAAIALiRALfTAAAsALhBAAAWAACsAAAoAABmAAHyAAAyANWTANRZAMSBAL9RALsfAAECAL4bALvDAADwALxhAAAsALzLAACMAL1pAAAuAL3lAACuAABmAL8lAL7LAABOAABqAAHyAMRhAMKbAMBDAADuAMDfAAEEAMFLAAFQAMHpAAAuAMJlAABMAABmAMQlAMNfAAEEAMPLAABOAABqAAHyAABWAM0DAMpbAMeRAMXfAABCAMZpAAHoAMblAACuAMdLAAAIAABmAMohAMhfAABCAMjpAAD0AMlLAAAIAMnlAABMAABmAABWAMzlAMwfAMtRAAD-AMvhAAD8AABWAMyLAAAIAABqAAHyANIbANBfAM8RAM5pAAE6AM7LAAHgAAAGANAhAM_LAAHgAAAGAABWANHlANERAACuANGhAABMAABWAAGWANQfANPXANMRAABiANOhAAFCAABWAAHeAAFgANVhANURAAAsAAAoAACeANiLANZDAAAIANdBANcpAAAuAAAeANhbANgfAAHgAAAUAACgANsbANrpANqfANnDAABCANplAAB0AAHiAAAUAAAeAAAiAPzTANwPAADAAPIJANzBAAAWAOjDAOMRAOBZAN4bAADsAOAlAN7hAAGyAN9fAAEAAN_LAAAIAABqAAHyAOLhAOElAAGyAOKbAOHLAAAIAOJpAAHOAABmAAHyAACeAOiZAOZbAOYhAORfAABCAOTlAABMAOVLAAAIAOXpAAD0AABmAABWAOhlAOghAOdfAAD8AOfLAAAIAABqAABWAAHyAAAoAPHbAO2LAOtRAOoZAAAgAOshAOrlAAGwAABaAACeAO1ZAOwfAAHgAO0hAOzlAABMAABaAABWAAAoAPAZAO_pAO-fAO7RAAEAAO9hAAD4AABWAAFkAAFUAPGhAPFRAPEpAAHOAAFUAAAoAACeAAFsAPypAPdbAPcfAPNDAABCAPXRAPUBAPRZAAECAPThAAGgAACeAPWlAAB0AABaAPbZAPahAAD4AABWAAAoAAFiAPxLAPgDAAAIAPwBAPpRAPkhAAGgAPoZAPnfAAECAAFiAACeAPvZAPuhAPtfAAD4AAFiAABWAAAoAAFsAAHUAAEOAACCAYePASrnAP4pAABEARuJAP7BAAA6AQBDAP-lAAEeAQALAAASAABUARRTAQEXAABAAQkfAQXRAQIhAAF-AQSbAQLLAABqAQRlAQOZAAE-AQQdAAAEAAAyAABUAQUjAAFiAQWZAAE-AADuAQZdAAAEAQjZAQcjAAFiAQibAQhlAQghAABMAAA-AABaAAH4AAAoAQ8bAQvRAQohAAGQAQuZAQrlAAGOAQtLAAAgAABUAAD4AQ7ZAQ6hAQzlAABMAQ5LAQ2dAACeAQ4jAADCAABaAABUAAA-AABiARIhAQ_RAAGQARHZARGLARFjARElAADOAAB0AAH2AAFOAABiARQZARPLAROjARNlAADOAAB0AAH2AAFOAAD4ARtjARsLARnbARWdAADIARYfAABqAReZARbXAACUARdlAADOAABcARmRARlhARiXAACUARklAADOAABcAAAyAAAoARpXAACUARrfAAFiAAByAABgAADmASCdAR3DARybAAA2AR0lAAEeAR2LAAASAABUAR7BAR6jAACGAACQASBLAR-bAADIASAfAAAEAAHIAAAGASqTASPBASGXAACSASKRASJjAACGAACQASOZASNjAACGAACQAAAoASVDASSlAAEeASULAAASAABUASpbASolAShZASgjASbRAACuASdXAACUASfhAABMAAA-AACQASnRASmhASljAAAsAACQAAAyAAAoAAHKAACYAAAaAVRdAT0LASvDAAASATNBASyJAAA6ATMjAS1pAAAuATLTAS4XAAACATCRAS7ZAAFWAS9bAADIAS_hAAAsATBfAAAEAAD4ATKhATFbAADIATHfAAAEATJZAAFMAABiAAA-AAAaAACEATpJATQpAAHEATkTATTXAAACATVfAAAEATXbAADIATdhATcjATblAADOAAB0AAH2ATjRATijAThlAADOAAB0AAH2AAA-ATojATnlAADOAACsAACCATrpAAHEATzjATylATvbAADIATxfAAAEAAHIAAGsAACEAUmJAT3pAAHEAUdTAT6XAAACAT8fAAAEAUclAUPhAUEDAUBZAAE4AUDRAAFKAABiAUGBAAA6AUObAUJZAABMAUNRAUMjAAAsAAGMAABiAAFOAUbRAUabAUTDAAA2AUVBAAA6AUZZAUYjAACuAAGMAAD4AAFOAAA-AABSAUljAUklAUhDAABIAUjBAAA6AABgAABSAACCAVQjAUppAAHEAVPlAU6DAUtbAAA2AU1ZAUwhAAE4AU0RAUzTAAE0AAAaAABWAU5RAU4fAAAEAAFOAADYAVOBAVNTAU-XAAACAVGRAVBZAAFWAVDbAAFcAVFfAAAEAAFOAVMhAVJZAAFMAVLbAAFcAADYAAA-AAAaAAAGAABSAACEAXDLAWUJAVzjAVWlAADOAVkZAVjbAVahAADCAViRAVdTAAAgAVfDAAASAVhBAAA6AACsAABWAAHyAVyhAVxRAVopAAE2AVwbAVrDAAASAVtTAAAsAVvBAAA6AACsAAHyAAAoAACeAWTTAWERAV3BAAA6AWBbAV6ZAAAgAWAhAV9lAAGwAV_DAAASAABaAACeAWDDAAASAAFsAWGXAABAAWSZAWJDAAASAWLBAAA6AWRbAWQhAWPlAABMAABaAABWAAFsAAAoAACCAXCjAXBTAWwBAWpZAWaDAAASAWiRAWdhAAAsAWfbAADSAWhlAADWAAHyAWohAWlbAADUAWnlAADWAAHyAABWAWrpAAAuAWvhAWuRAAAsAAAoAAAyAWyDAAASAXAbAW7ZAW6lAW3RAACuAW5hAABMAABWAAGsAW_RAW-hAAAsAACeAAAoAACYAAAaAACEAX9JAX8lAX7bAXeZAXTjAXKDAABIAXQTAXNRAACuAXPhAABMAABWAXSBAAA6AABgAXdTAXaRAXXDAAAmAXZBAAA6AAGMAXchAABMAABWAACCAXopAXhjAAE2AXnRAXmTAXlhAAGAAACeAACCAAAoAX6hAXzTAXyRAXtDAAFKAXvBAAA6AXxjAAAsAAGMAAAoAX5jAX2DAABIAX4BAAA6AABgAACCAAAyAAA4AABSAYdTAYcbAYblAYajAYNZAYIDAYFRAACuAYHhAABMAABWAYKRAACuAYMhAABMAABWAYVpAYQBAAAuAYURAYTDAAGiAAAGAAAoAYZhAYYRAAAsAAAoAAAyAACEAABSAAA4AAAaAZ0pAYhdAAHEAYjnAABEAZzfAZyXAZLTAY6ZAYpjAABwAYzbAYsDAABCAYuRAABiAYwlAAB0AYyBAACSAABaAY5lAY2BAACSAY4DAAGiAAFsAAHyAZGbAY9lAAB0AZFhAZABAACSAZCjAABwAZEDAABCAABaAACeAZKhAZJRAAA-AAAoAACeAZfbAZOlAAB0AZejAZXhAZSZAAD4AZUBAAAuAZWDAABCAACsAZdRAZaDAABCAZcBAAAuAACsAABWAACCAZxjAZwLAZrZAZkhAAD4AZmBAAAuAZqDAZpRAABiAABWAACgAZvlAZuJAADOAAAaAAHyAAA4AACCAAAKAAAMAAAYA1JBAmeDAebjAZ6nAACGAb8NAa5VAacPAZ_JAAAWAaBLAAAIAaDpAAAYAaFTAACmAaXbAaIfAAAMAaQZAaLRAACkAaNhAADuAaPXAAAKAAA-AaWhAaTXAAAKAaVRAABQAABiAAD4AaZlAABaAabXAAAKAABkAaeTAACmAagJAAAWAaybAajdAAA2AarZAamLAAAIAaolAABaAaqpAAFIAABmAatfAAFwAaxRAawhAABQAACeAAE-Aa0lAABaAa2pAAFIAa4LAAAIAABmAbRdAa8bAAA2AbEPAa_pAAAwAbBlAABaAbDfAAB8AAB0AbGlAABaAbIJAAAWAbOTAbLpAAAwAbNLAAAIAABmAbQpAAAwAAAeAbTlAABaAbnZAbmbAbXhAADuAblRAbaTAADwAbgPAbdLAAAIAbfJAAAWAAHiAbiJAAAWAbkLAAAIAAHiAABWAAHyAb7hAb6RAbzPAbspAACaAbuJAAAWAbwTAAAsAbyLAAAIAAHiAb1JAAAWAb3TAAAsAb5LAAAIAAHiAAAoAACeAd-PAdBVAcATAACmAcmLAcDpAAC2AcFJAAAGAcVdAcIfAAAQAcKlAABaAcQZAcNRAAAoAcPhAAFMAAG2AcUhAcTbAAA2AAB0AAD4AchhAcYlAABaAcgbAcbfAAAQAcdRAABQAcfXAAAOAABsAAHyAclZAckXAAAOAABsAAAyAc4dAcpbAAA2AcvJAcspAAAwAculAABaAABSAc1hAcyZAAFMAc0RAABQAAAgAc3lAABaAABSAc8JAc7lAABaAABSAdAbAc_lAABaAABSAAA4AdfdAdEbAAA2AdcLAdHpAAAwAdJJAAAGAdThAdMZAAFMAdSTAdPlAABaAdRfAAFmAAB0AAAaAdbRAdYZAdXTAAFWAAAaAdafAAFmAAD4AABWAdelAABaAABSAd7LAdiJAAAGAd6TAdzZAdqRAdnbAADwAdplAABaAAHyAdspAAFUAdyhAdvbAADuAdxlAABaAAHyAABWAd1pAAFUAd5hAd4RAAAsAAAoAAAyAAAaAd9lAABaAABSAeIVAeFdAeCTAACmAeEpAAAwAABGAeHpAAFIAABGAeMdAeLpAAAwAAAYAeapAeZXAeYfAeRTAABwAeTbAAH2AeXLAeWJAAAGAAAaAAA4AAAMAAAKAAAYAiDJAgETAefVAACmAehNAAAWAfrPAekLAAAGAfKnAenXAABAAe7RAeybAerZAADwAetfAAF4AevhAACAAexpAAF6AAD4Ae6fAe1hAACAAe3lAAEeAe5ZAAE-AABMAAFOAfBdAe-bAAA2AfAfAAH8AAFOAfJZAfIbAfFlAAEeAfHhAAEgAABKAAA4AAAoAfadAfNbAAA2AfVRAfQZAAFWAfUhAfTlAAGCAABSAACIAfZhAfYfAAH8AAFOAABWAfqlAfjRAfibAffZAADwAfhhAAGCAACeAAA4AfpZAfobAfnhAABMAABWAAA4AAAoAABSAf1nAfydAfvbAAA2AfxXAAGKAAAKAf0XAAGKAAAKAf5dAf4XAAHmAAAKAgDpAgCXAgBfAf-lAABcAgALAAAGAABSAAAMAAAKAAAYAgGNAAAWAg6PAgJLAAAGAg1VAgcbAgNfAAFwAgPXAAEMAgZZAgSdAAA2AgYlAgVhAABMAgXpAAHwAABwAABYAgbpAAHwAABwAginAgfXAADeAghpAAF6AABwAg0dAgrZAgmfAAHuAgopAAHwAgqXAAEMAABwAgtfAAHuAgzRAgyhAgxlAAF2AABSAACIAACKAAA4Ag5lAg4nAAEeAACCAADcAhwVAhfdAg-bAAA2AhMnAhBlAAEeAhHZAhERAAAoAhGhAACeAAAsAhLRAhKhAABWAABMAACuAhOLAAAGAhWZAhVpAhShAAAyAhURAAAoAAAsAABGAheRAhdfAhclAhbhAAF2AACIAABSAABqAACKAhnnAhiLAAAGAhmbAhlfAAFwAAB8AAA4AhvfAhupAhrbAAFwAhtLAAAGAAA4AABGAAB8AiCpAhzLAAAGAiBfAiAlAh3bAAB0Ah9ZAh6hAAD4Ah8nAAEeAACCAh_nAAEeAACCAADcAAAMAAAYAj3TAi0nAiHVAACmAiXNAiSPAiLXAAB4AiNLAAAIAiPfAAEaAiRlAAEeAADOAiULAAAIAiWlAAEeAADOAivPAialAAEeAiuLAirbAiefAABqAikRAihZAADwAijpAAGcAACQAimdAAA2AiqZAiphAAEgAAFqAAAoAitpAAGcAACQAADOAizpAiyXAAGKAAAKAAAYAj2NAjVPAi4LAAAIAjAdAi7XAABuAi9bAAA2Ai_fAAB8AAHaAjUbAjDVAACmAjNZAjGRAADwAjIXAAB4AjMhAjLlAABMAADOAABWAjTRAjShAjRlAAGCAADOAACeAAAoAAHUAjXLAAAIAjfbAjepAjdfAjclAAB0AADOAAFiAAEOAj1fAj0pAjrZAjqdAjlRAAFWAjnhAAAyAjpXAAHmAACoAAHUAjzhAjylAjvRAAGCAjxXAABcAACWAADOAADCAAEOAABqAACEAktPAkYNAj7LAAAIAkLbAj-fAAFAAkGpAkBdAAA2AkDnAABGAkFVAAAYAACCAkKXAkJVAAAKAADmAABwAkRnAkOpAABGAkQXAAEWAABwAkXVAkWdAkVfAAAMAAHaAAHUAACCAksVAkhLAkcfAAAQAkepAAC2AkgXAAAOAABwAknbAkmlAklnAAEeAACEAADOAkrlAkqnAAEeAACEAADOAAAaAmFVAlonAlNRAk4bAkzZAACkAk1fAAFwAk3hAABWAAE8Ak6lAAEeAlMLAlLXAlIZAk_dAAAoAlHpAlChAAA-AlENAAAIAlGfAABiAAB8AAE2AlKhAABWAABMAABAAADOAlnhAlgZAlRbAAEgAlfpAlUdAAAyAlaNAlXLAAAIAlZfAAD4AABqAleXAldfAAD4AAB8AABAAAE2AlkbAljfAAFwAAE-AlmlAAEeAACuAAAsAmENAlrLAAAIAlxbAlwpAlvfAAFwAAFiAAEOAmDfAmCpAl7ZAl2hAAD4Al6RAl5dAAAoAAHUAAAsAmBRAmAhAl_lAAF2AADOAADCAAAgAAEOAABqAACEAmdNAmcpAmJLAAAIAmbfAmObAmNlAAB0AADOAmalAmZXAmWZAmThAAD4AmVRAABiAAAsAmYnAAEeAACCAAAcAADOAAAUAAAeAAAaAwiPApBNAnCpAmjJAAAWAmljAACaAmnnAABGAmpVAAAYAmrdAAHWAm7lAmuLAABmAm6bAm5XAm2hAmzZAABMAm1RAAA-AAAoAm4TAAB4AACCAAHQAAHUAnBbAnATAm_XAAB4AAB-AACCAAHyAncXAnFTAAB4AnHnAAEWAnJVAAAKAnblAnajAnNdAABuAnVZAnUbAnRRAAEmAnThAABMAABWAADyAnZhAnYRAAEkAAAoAAAyAACCAAGUAoEfAnfJAAAWAoDlAoAbAnjLAABqAn7jAnmdAAB8AnwZAnphAABMAnvRAnsTAACuAnuVAAAMAAEiAAA-AnyVAAAMAn6RAn1nAACGAn5hAn4TAAAsAAEiAAAyAAAoAn_TAn-nAAEaAAHQAABwAoCdAAB8AAB6AAGiApAlAo_bAoijAoJLAABOAoVZAoSRAoNTAACuAoPVAAEuAoRJAAAWAAEiAoUhAABMAAA-AoXdAAFcAohRAoghAobVAABQAodJAAAWAofTAAAsAAEiAAAyAAA0Ao-TAozZAoqLAonRAACMAophAABMAAA-AowRAotnAAHSAovJAAAWAAHQAoyhAABMAAA-Ao9hAo8RAo3LAAGmAo5nAACAAo7JAAAWAAHQAABiAAD4AABwAABCAAGiAq3JApspApFVAAHwApHnAAF6ApVLApKlAABmApUfApNdAAH8ApTXApQTAABAApSjAAE2AACCAAB-AAEKApddApYjAAAwApcTApbXAABAAAFSAACCAprlApqbApjZApifAAB0AAH6AppRApoXApnhAAA-AACeAAFSAAAoAAA4AABSAq2lAqlbAqMLApxjAADOAqFTAp0VAACmAp2XAABAAp-RAp5ZAAAgAp7hAAGwAp9dAAGqAAAyAqAdAAGqAqEZAqDhAABMAAA-AAAoAqLVAqIfAABqAqKXAAEMAABwAADmAqSXAqPTAABAAqRnAADeAAGoAqkVAqVfAAHuAqdZAqcdAqZjAAFcAqbTAACmAABwAAH6AqjdAqgjAAFcAqiTAACmAABwAAH6AAFSAqxXAqoTAABAAqujAqrnAACGAqtLAADOAAGoAqwVAAEMAADmAq1dAq0fAAH8AABCAAB6AAGiAtFjAr6TArPpAq8VAACmAq-dAAAwArAXAABwArObArLlArGRArFLAABmAAFSArKZArJLAABmAAFSAAAoArNnAACGAAB-AAB6ArRnAACGAr5lArobArVdAAFcArfZArYRAACuAreLArbVAACmArdhAABMAABWAAGoArnhArmLArjVAACmArlRAAAsAAAoAAGoAAAyAr4dArxZArsRAAFWAruVAACmArwhAAFMAABWArzVAACmAr3RAr2hAAAsAAD0AAGIAADyAAGUAsWdAr9pAAAwAsVlAsAbAAFcAsKZAsJVAsERAAAoAsGhAAFMAsInAACGAAG2AAAaAsUVAsThAsORAABQAsSLAsRXAAH0AACOAAAgAAD0AAAaAAGiAsuLAsdpAscXAsbVAAFIAAAaAABsAstbAsmZAsllAskXAsjVAAH0AAAaAABsAAGiAsshAsrRAsqVAABQAAAaAAHAAAAyAADyAtEbAtBlAtAVAs5RAs0hAABQAs2pAAFIAs4ZAAEuAAAyAs_ZAs8pAAFIAs-nAACGAAGoAAHAAAAaAtDnAACGAABSAAA4AuNTAuMnAtvdAtQZAtLRAAFWAtNhAACeAtPVAACmAAFqAtSVAACmAtibAtVlAAHyAthLAtYXAAGKAtgpAtbfAABqAtfRAtehAACAAAD8AABiAACQAADOAtupAtlXAAGKAttLAtsRAtphAACAAtrlAABmAABMAACOAAFSAACQAuFbAuAlAtzVAACmAt7RAt6pAt3LAABmAt5XAAGKAAFSAACQAt_ZAt-hAABMAAFqAAAoAuELAuDfAABqAAEIAADOAuLLAuKpAuJXAAGKAAB6AADyAAA4AACEAv3LAvIpAuRlAABmAu1fAuuRAudXAuWZAABiAucnAuZhAAA-AubbAABqAABMAACEAutnAusdAulZAuihAAAyAukVAAAoAAAaAurVAuobAABqAuqhAABWAABMAAAaAABsAAB-Au0hAuxZAAD4AuzbAABqAACuAAAsAvHnAvAZAu_dAu6hAAAyAu-VAu9RAAAoAAAsAAAaAAEIAvGRAvFhAvEVAABWAAAaAAD8AAD-AACEAv2VAv1lAvgbAvXRAvQZAvPXAACWAABwAvWnAvThAABWAvVdAAHyAAAyAACEAvfhAvaZAABMAveXAvdfAABqAAE6AABwAAAsAvqRAvpdAvkZAAAoAvohAvnnAABWAACEAAD0AADyAv0ZAvzXAvyhAvxdAvwnAACeAACEAADyAAAsAABwAAHoAAGiAAAaAwhVAwglAwPbAwOnAv9dAAHyAwDhAwARAABWAwCZAABMAAHAAwNfAwMRAwLXAwIZAABiAwKpAAB0AAAyAABsAAAsAAH6AACEAwfdAwYZAwXnAwURAAAoAwWhAACeAAAsAACEAweRAwdhAwcnAABWAACEAADCAAAgAAA4AADOAAAaAy2NAwlJAAAWAxbjAw-TAwrlAwqLAABOAAASAw9pAwuVAACmAwwXAABwAw2ZAwzdAAAwAw1nAACGAAB-Aw4dAAAwAw8RAw7hAAAsAAB2AAAoAAGiAxaLAxBlAABOAxZpAxEdAAAwAxGVAAFIAxYXAxXfAxOZAxLhAAD4AxNRAABiAAFKAxWRAxVbAxShAAA-AxUnAACGAACeAAAqAAAoAAAUAAAcAAGiAAASAydTAyclAybLAx0bAxhnAABSAxzpAxkVAABUAxshAxnZAABMAxpRAAGmAxrdAAA4AAAoAxyRAxvZAACMAxxfAAB0AAE8AABWAAEOAyapAyHhAx4RAAGmAx-ZAx7dAAAyAx9fAAD4AABCAyGXAyBVAABUAyDnAABSAyFdAAHmAAAoAACOAyZZAyKVAABUAyUXAyNnAABSAyTRAyQdAAA0AySfAABiAABCAABWAyYRAyXdAAFWAAB6AACoAAA8AAE2AAASAABIAy1pAy0LAyzlAyiVAABUAyyfAylbAAB0AyxXAysZAyphAAD4AyrRAABiAAAsAywRAyvhAAA-AAA8AAAmAAAcAAAUAABIAAASAAE2A0inAz9dAzuVAy7jAACGAy9TAACmAzbJAzEZAzBhAACeAzDRAAAoAAAsAzIbAzHLAAGqAAASAzSRAzLhAABWAzRfAzQlAzPLAAGuAAASAABMAABCAzafAzZpAzYLAzXlAAGuAACuAAASAAHoAABCAzhZAzehAACeAzgRAAAoAAAsAzpRAzkhAABWAzobAznlAAHyAABIAAA8AztbAzslAAHyAABIAAAmAzyTAzxXAAGKAAAKAz0jAACGAz8JAz7lAz4bAAHyAz6LAAGuAAASAADoAAAaA0TVA0SbA0BTAACmA0DjAACGA0JJA0ILA0HfAAHkAAB8AAASA0RXA0QlA0PpA0OfAAB0AAB8AAE2AABIAABAAAC-A0hpA0gXA0ffA0YTAAGKA0ebA0blAAB0A0djAACGAADoAAC-AAAMAAAKAAAYA1IpA1HfA1GXA0vjA0oTAABwA0qdAAAwA0ubA0tlAAB0AAEUAAC-A1FlA0ybAAB0A08ZA07dA02RAAA0A04hAAAyA06TAAHmAAAsAAC-A1EhA1BTA1AdAAHmAAC-A1DRAAA-AAESAAEYAAEUAAEWAAEaAABGBI3DBBYPA45NA10VA1PLAAAIA1dJA1STAAAaA1ajA1VpAAAYA1XfAAAMA1ZXAAAKAACSA1cXAAAKAACSA1ffAAAMA1hXAAAKA1jpAAAYA1zTA1yjA1nlAACqA1xbA1sZA1rnAACCAAEwA1whA1vRAAAsAABiAAD4AAB0AAAuAACSA2SnA13fAAEaA15pAABGA2RTA18lAAEeA2IZA2HbA2AXAAEWA2GjA2DhAAEgA2FRAAEcAAA-AAAuAAB0A2KXAAEWA2QhA2PRA2OjAAAsAAAuAABiAAD4AADKA3AdA29TA2WXAABuA2YLAAAIA28jA2vRA2kJA2dZAAHAA2fpAAE2A2hfAAB8A2jhAAAsAAD4A2ulA2nZAAE0A2pfAAB8A2rhAAAsA2tpAAHWAAD4AAEwA27hA2yfAAB8A26ZA21lAAE4A23pAAAyA25bAAA2AAB0AABiAABWAAHGA2_fAAB8AADKA4QjA33TA3WJA3NRA3GhAAAsA3MZA3JbAADsA3LlAAD6AAHyAACeA3VZA3UhA3RbAADqA3TlAAD6AAHyAABWAAAoA3yZA3nbA3eXA3bRAAEoA3dhAAEqAABWA3gLAAAIA3mlA3jRAACuA3lhAABMAABWAAEwA3pLAAAIA3xXA3wfA3tRAABiA3vhAAFCAABWAAFeAAEyA32hA31RAAAsAAAoAACeA35LAAAIA4LJA4EZA4DfA3-hAAE8A4CRA4BXAABiAACSAABWAADKA4KRA4JhA4IXAACoAACSAACeAAAoA4PbA4OfAAFAAADKAAAiA44TA4TLAAAIA4jJA4cZA4ZRA4YXAABAAAHGA4bXAABAAAHGA4ihA4hRA4gpAAGAAAAuAAAoAACeA43bA4uZA4tXA4oRAAEoA4shA4rlAABMAADOAABWAAHGA42hA41XA40pA4zRAAA-AAAoAAAuAAHGAACeAAHUAACCA-1JA6YLA5vTA4-VAAC0A5ojA5BnAAGYA5VRA5EhAAAsA5OZA5HbAAAgA5JlAADOA5LfAAE-A5NpAAE2AAB0A5QpAAE2A5UdA5TfAAFmAAD4AAAyA5XXAABAA5jZA5ihA5bbAADCA5dlAADOA5ffAAE8A5hpAAE2AAB0AABWA5ndA5mfAAFmAABiAAAoA5upA5rnAAGcA5tXAABAAAHGAAAuA6RjA5ynAAGYA56VA51fAAAQA53pAAC2A55XAAAOAACSA6QfA6FhA5-ZAAE8A6AdAAFmA6ERA6DXAACoAACSAAAoA6HdAAFmA6JpAAE2A6PRA6OZA6NXAABiAACSAAAyAABWAADKA6XpA6UVAAC2A6WnAAGcAACCAAAuA8kTA65VA6wjA6dpAAAeA6flAACqA6hfAAAUA6vbA6oZA6lRAACkA6nnAACCAABSA6uhA6rXAAAcA6tRAAAsAABiAAD4AAB0A6yXAAAcA64nA61fAAAUA63pAAAeAAAuAAHGA7rnA7SbA7PpA6-jAAEOA7GZA7BhAAEgA7DRAAGGA7FlAAEeAABKA7IdAAA2A7ORA7LhAAGAA7NfAAF4AAEEAAAoA7RlAAEeAABUA7opA7VjAAEOA7dhA7YRAAGAA7cZA7bdAAAyAAA4AADYA7lZA7kfA7hRAAE-A7jlAAEeAABKAAFOA7nlAAEeAABMA7qlAAEeAABUA8RhA8ApA7vRAAGAA75ZA7ydAAAyA74bA71jAAE2A73lAABMAABSAAA4A77XAABAA7_dA7-bAAA2AADYAAAoA8QlA8PjA8ERAAAsA8KZA8HbAABMA8JfAAE8AAFOA8ObA8NdAAA2AAAoAADYAAAuAABSA8fZA8eRA8VXAABAA8djA8clA8ZbAACuA8bfAAE-AAFOAABSAAHGAABWA8jdA8ibAAA2AACIAACeA98jA89nA8ofAAFiA8qpAAEOA8slAAEeA88VA81hA8wRAABWA80ZA8zbAAEgAAB0AAECA87ZA86RA85bAACkAAB0AAGgAAD4AABUA9hbA9glA9JZA9ChAABMA9GRA9FXAAGSAACSA9IpAAE2AAGgA9XfA9MpAAB0A9OdAAA2A9WhA9RVAAFwA9VRA9UXAACoAACSAAAoAAAyA9fRA9chA9bXAACoAACSA9edAAA2AACeAAECAABSA97lA9uhA9tXA9mRAACoA9oVAAF0A9sZA9rfAAE8AADKAADYAACSA96ZA9zVA9yXAAF0AACSA95RA94fA93XAABiAACSAADKAABWAACIAABSA-wVA-VRA-UXA-FZA-CdAAAoA-EbAACkAAA4A-LhA-InAABWA-KlAAF2AABSA-PbA-OfAAFwAAEEA-TlA-SnAAEeAACIAABMAACSA-jZA-ihA-dbA-anAAEgA-clAABMAABSA-hdA-gpAAAyAAAuAAA4AAAsA-vhA-uXA-pbA-ofAAFwAAECA-tlA-snAAEeAACKAACuAACSAAAsA-0lA-znAAEeAACCAADcBApVA_OLA-5fAAAQA-7pAAC2A_NjA_ATA-_nAACCAAHMA_KRA_JdA_EZAAAoA_IhA_HnAABWAAHMAAD4AAFyA_MXAAAOAACSAAAuA_-nA_dbA_SlAAEeA_WTA_VjAACCAADOA_YdAAA2A_cXA_bfAAFwAAFyAABsA_9dA_sZA_hhAACeA_jRAAAoA_pTA_mjAACCA_olAAEeAADOA_rlAAEeAAGwA_0TA_vjAACCA_zhA_ylAAEeAADOAADCA_8RA_3hAABWA_7jA_6lAAEeAABMAADCAAAgAAA4BAojBADTBAClAACqAABSBAXdBAORBAHZAAAoBAJbAAA2BANlBAMhAAF2AACIAABSBAWhBATZBASlAAE4AABSBAVbAAA2AAAgAAG2BAnbBAmXBAhRBAcZAACkBAghBAffAAFwAAFyAACeBAlhBAkfAAFwAAFyAAG2AABsAAA4AACEBBXTBBWpBBVfBA0LBAvnAAGcBAzjBAyXAABwAAFuAACEBA6bBA3nAAF4BA5lAAB0AABSBBEZBBDXBA-hAAD4BBARAABiBBCjAABwAAFqAAFuBBOnBBNRBBMXBBJhAAA-BBLlAAEeAABMAAFuAADYBBUhBBTXBBSjAABwAACEAAFuAACIAAGkAAG0AAAaBFYNBFXJBBcLAAAIBDgjBCVTBBgVAAAaBB8RBBvZBBkbAADsBBmlAAD6BBupBBphAAAsBBrXAABwBBtfAAE6AABqAABmBBxhAAAsBBzlAAD6BB7bBB2dAAA2BB6pBB5nAACEAACeAAAyAABMBB-nAACEBCMdBCBXAABsBCDbAAA2BCLZBCKhBCHlAAD6BCJpAAAyAABmAABWAACWBCUZBCThBCQbAADqBCSlAAD6AAHyAABWAAAoBDBbBCYlAAD6BCuhBCbZAADqBChVBCeRAAFqBCgfAAFwAAECBCtfBCknAACEBCmdAAA2BCsRBCrXBCqpAAA-AABmAACSAAAoAADKBDARBC1VBCyZAACkBC0pAACQAABmBC_fBC4nAACEBC6dAAA2BC-ZBC9XAABiAACSAACeAADKAAG6BDDlAAD6BDVRBDIVBDHpAACQAABmBDUfBDTXBDMZAABiBDSdBDRhBDQpAAA-AABmAABMAADQAACSAABqBDfZBDepBDdhBDadAAAyBDcVAACQAADQAAG6AABmAADSBEaTBEZlBD2bBDlnAAEeBDtZBDoRAADsBDqhAABMBDsVAAAaAABWBDvdAAA2BD1hBDyRAAGyBD0VAAAaAAAoAACeBEIhBD5RAAGyBEBZBD8dAAE4BEAfBD_pAAD4AAAuAABqBEHXBEEVAAAaBEGdAABsAAAoAACWBEYZBETRBEMdAAHABESfBEPXAABiBERnAAEeAAHGAABqBEVnAAEeBEXVAAAaAABWAADUAADWBFWlBExbBEenAAEeBEwVBEvXBEoRBEjZAACkBElhAAF2BEnfAAFwAAEEBEuhBErZAABMBEtfAAFwAAECAAAsAACSAACCBFLZBFKpBE9hBE2dAAAyBE8VBE5RAAF2BE7fAAD4AABqAADQBE_nAAEeBFJVBFIXBFHRBFEdAAAoBFGfAABiAABqAAAsAACSAACCAAAuBFVRBFUhBFPVAAF2BFTpBFSXAAA-AACSAAAuAADUAADSAADWAAA6BICVBG7nBGYdBFdbAAA2BF3ZBFghAACeBFqTBFjjAACCBFpJBFmLAAC0BFolAAEeAADWAAA6BFsRAAAoBF2pBF1JBFyLBFxjAAGYAAAsBF0lAAEeAAG6AAA6AAGgBGBTBF6jAACCBF8lAAEeBGALBF_JAAC0AAA6AADWBGNRBGEhAABWBGIjBGHlAAEeAABMBGMJBGLlAAEeAABMAAA6BGXJBGWLBGRjAAGYBGVfBGUlAAEeAACuAAECAADSAAA6BG6JBG1LBGcTAAC0BGejAAGYBG0pBGzfBGibAAFwBGyXBGrRBGmhAAA-BGoZAABiBGqlAAEeAABMBGxhBGuZAAD4BGwlAAEeAACuAAAsAABuAAB8AAAuBG5bBG4fAAFwAAB8AAA4AAA6BIBjBHATBG_pAADmAABGBHodBHTRBHSXBHFZAAAoBHRpBHIbAAA2BHKhAAA-BHQLBHPJBHOlAADOAABMAAA6AACIAABGAACSBHnJBHmhBHbZBHYbAAA2BHapAAAyAABGBHlfBHebAAA2BHkLBHjXBHilAADOAAG-AACSAADSAAECAAG4AAA6BIAXBH_fBH-pBHtbAAFwBH5hBHwRAAA-BHyZAAD4BH4LBH3JBH2lAADOAAG-AAA6AAA4BH9ZBH8RAABiAAG4AACeAABGAAB8AABuAAEQBI2JBIrnBIqfBIHbAAF4BIppBIoXBIVZBIMhAAD4BIORAABiBIUjBIRLAAGYBITTAABwAAC4AAFoBIfLBIYlAAEeBIajAAGYBIeRBIdhAAA-AABMAAG8BInRBImTBIjhAAA-BIllAAEeAABMAAC4AADYAAAKAAAYAAAMBI1pBI0fBIzXBIyTBIxjAABwAAEQAAC4AAAKAAAMAAAYAAA6BPpPBL0pBJvNBI8VAAAYBI-nAABGBJAdAAHWBJoTBJTXBJEjAABwBJSbBJRlBJILAABmBJMhBJLJAABAAAAGBJQZBJPJAABAAAAGAACeAABaAAFsBJnlBJmbBJdZBJcjBJZJAAE2BJbLAABmAAAGAAHGBJlRBJgLAABmBJkjBJjJAAE2AAAGAAHGAAAoAAB6AAB-BJubBJtlBJsfAAB0AADKAACsAACgBK3JBKOTBJzjAAE2BJ1XAABABKNlBKGbBJ5LAABmBJ7fAAB0BKBZBKAnBJ_dAAHyAAH6AAGMBKFnBKEdAAHyAAH6AAGMBKILAABmBKMdBKLVAAAeAAFSAAA4AABaBKQjAAE2BK2lBKjbBKULAABmBKinBKXfAAB0BKhVBKchBKbdAAHyAAH6BKgZBKfdAAHyAAH6AAEEAABgAAGMBKlLAABmBK1XBK0VBKvZBKudBKrRAAAoBKthAAAyAAAsAAA4BKzhBKyRAAA-AADwAADuAABgAACSAABaBLzLBLYfBK7lAABmBLPXBLOjBK_TAABwBLHRBLCZAABiBLEbAABqBLGhAAA-AABMBLNhBLKZAAD4BLMbAABqAADwAAGCAABaBLXnBLWTBLVjBLUVAACCAAFuAABaAACSAAB-BLyVBLblAABmBLxnBLwdBLnZBLghAAAyBLkTBLjjAACCAABaBLmRAAAoAAGCBLrTBLqjAACCAABaBLvRBLuhAABWAAD8AAECAAFyAAEKAAGkAAAGBPolBOdbBNkNBMnLBL6fAABqBMUTBMTjBL-JAADOBMKZBMBdAAA4BMDRAACuBMFVAADcBMHhAABMBMJnAABSAABWBMMdAAA4BMShBMPRAAAsBMRVAADcAAAoAAAyAAAuBMmjBMdZBMYhAABMBMcXBMbRAACWAAGgAACSBMlXBMgdAAA4BMkhBMjVAAAKAADKAAAyAACSAAAuBNFXBNEJBMrTAABABNDjBMunAACEBM2RBMxZAAGSBMzhAACoBM1dAABuAAAyBNChBM_fBM6VAAAKBM8ZAABMBM-dAABuAAAoBNBVAAAKAADKAAGgAAAuAAAGBNjjBNiTBNhJBNKVAAAaBNWRBNNZAACuBNPnAACEBNRhAAAsBNVdBNUfAAB8AAD4AAAyBNYnAACEBNghBNbZAABMBNfdBNefAAB8AABiAAAoAAA-AAAGAACSAAAuBOGJBNxTBNwjBNpLAADOBNrXAABABNvnBNuVAACCAAFSAAGoAAAuBOFjBN0LAADOBOEXBN7ZBN4RAAGSBN6hAABMAAGgBN_fBN-nAAFiAAGoBODhBOCRAACoAAECAAD4AACSAAAuBOcVBObnBOKdAAHyBOafBOPTBOOjAACCAAAuBOZXBOURBOTLAABqAAAGBOYhBOXLAABqAAAGAAGgAABsAAFyAAHMAAG0BPnjBOoNBOjXBOidAABuAADyBOnfBOmdAAB8AAB6AABCBPQJBO7TBO6fBOtVAAAUBOzRBOwhAAAsBOyZAAE-AAD0BO5ZBO2XAABABO4LAADOAAFSAAGIAABCBPPfBO-LAADOBPOXBPHZBPGdBPDRAAA0BPFhAAE8AAGgAAA4BPNdBPMRBPLhAACoAAD0AADwAAA4AACSAABCBPmdBPlVBPWTBPVnAACCAAHMBPeRBPZZAAAoBPdnBPchAABWAAD0AAHMBPkZBPjnBPihAACeAAGgAAHMAADwAAG0AACYAAAuAAGiBRlNBRkJBQhjBQETBQDLBPwlAADOBP6bBPznAACEBP1VAAAaBP5XBP4pAABwAAGUAAB-BQCpBP9VAAAaBP_XAABwBQBnAACEAAB-AAGiAAASBQgLBQHlAADOBQPbBQKnAACEBQOpBQNVAACQAACsAAGUBQfpBQeXBQTVAACQBQdfBQaZBQXhAAD4BQZRAABiAAGCBQcnAACEAACsAABCAACSAAGiAAASBRFTBRELBRDlBQ8bBQnVAAAaBQpdAAA4BQzZBQshAABMBQypBQvXAABkBQxnAABSAAHGAAAuBQ7RBQ2hAAGwBQ6pBQ5fAAB0AAEEAAAuAAAoBRCpBQ_XAABkBRBnAABSAAHGAAAuAABaAAASBRjpBRilBRPbBROLBRLVAABUBRNnAABSAACCAAASBRhLBRgXBRTVAABUBRbZBRadBRXhAAAyBRZRAAA0AAAsAACgBRfRBRehAAA-AADuAADwAACSAAASAABaAAAuAAA6BTnJBTmLBThnBSabBR5TBRwjBRtVAACCBRvfAAHaAAAMBR4lBRzVAAHiBR3pBR2fAAB0AAAMAAAYAABaBR_jBR8dAAHUBR-fAAHaAAB8BSZVBSYpBSRhBSKZBSFdAAAyBSJXBSIfAAD4AAB8AABuBSMRAABWBSQfBSPlAAB0AABaAAECBSXlBSUfAAB0BSWdAAHyAAB8AABaAAAuAAC4BTgdBTDVBSyZBStpBSghAAAyBSmTBSjjAACCBSllAAHiAABaBSoRAAAoBSsjBSrlAADOAAGCAAAsBSxlBSwjAADOAAAuAAGiBS4TBS1jAACCBS3lAAHiAABaBTCRBS7hAABWBTBfBTAjBS_lAADOAABMAADuAABCAADwBTfTBTepBTRZBTIhAAAyBTQXBTPfBTMRAAA0BTOjAABwAAFoAAAMAAAKBTdRBTWhBTVXAAA-AAAKBTcfBTbjBTaXAABwAAAKAADuAAAMAAC8AAAYAAC4AAC-BTllBTkjAADOAAEQAAEUAAASAAA6CNcHByJBBecDBXrPBVwNBTvJAAA6BTxLAAASBT3nBT0lAAEUBT2jAAEQAADOBU_bBT6dAAC-BUYVBT9TAAC4BT_pAAAYBUNZBUCRAAC8BUKhBUFfAAAMBUHjAADuBUJXAAAKAABwBUMXAAAKAAA-BUXhBUQXAAAKBUSfAAAMBUWRBUVjAAFoAABwAAA0AAAyBUqZBUlTBUcRAADwBUkhBUffAABCBUhjAADuBUjlAABMAADOAABWBUpjBUolAABaAAHiAACCBUwpBUtlAAGiBUvjAAAuAADOBU-hBU5TBU4RBU1jAAAsBU3lAAGCAADOAAAoBU9jBU8lAABaAAHiAACCAAAyBVhTBVcjBVDVAAC4BVFpAAAuBVNhBVIlAABaBVMfBVLdAAB8AAHyAAB0BVVZBVURBVRfAAECBVTlAABaAAB0AABWBVbdBVYXAABuBVafAAB8AAD4AAAyBVgdBVffAAB8AAHaAAHUBVrjBVklAABaBVqVBVnpAAAYBVpfAAAMAAB0AAHiBVvVBVufAAAMAAHaAACCBVyJAAA6BW2jBWTTBV2pAAAuBV4lAABaBWMbBV7LAAASBV9XAACSBWLVBWEZBWBRAADwBWDhAADuAAA-BWGdAACgBWKhBWJRAAAsAAA0AAAyAABUBWOLAAASBWSVBWRnAACCAABSAABUBWVLAAASBWXlAABaBWfbBWapAAAuBWeXBWdnAAHGAABSAABkBW1VBW0dBWrZBWkRAAAoBWqhBWnpAAAuBWpfAAEEAAB0AAGwBWzhBWupAAAuBWyXBWxnAAHGAABSAABkAABMAAA4AAAaBXUTBW5LAAASBXTlBXMbBW9pAAGiBW_XAACSBXLVBXCfAABCBXGZBXFnAACsAACEBXKhBXJRAAGCAABiAAD4AACQBXSnBXPpAAGUBXRVAACsAACQAACEAADOBXWLAAASBXqlBXhbBXapAAGiBXgVBXfXBXenAAB-AACEAABwAAAaBXpnBXoVBXlXAAB-BXnpAAGUAABwAAAaAACEAADOBbhpBXulAAGiBY6bBXxjAAAuBYxNBYKJBX1dAACYBX3VAAG0BYHTBYARBX7ZAADwBX9nAAHMBX_hAAGgAACeBYGZBYDnAAHMBYFhAAD0AABWAAAoBYJnAAHMAACCBYgTBYNfAABCBYfLBYQXAACSBYYZBYTdAAA4BYVRAADwBYXhAAD0AACoBYadAAA4BYeRBYdhAAGgAAE8AAA0AADOBYifAABCBYwVBYrRBYmZAAGIBYqXBYpLAAFSAADOAABABYvhBYuZAAD0AAE-AAAsAAAUBY3XBY0fAABCBY2dAAB6AAB8BY5dAADyAABuBZ0NBZTJBY-VAAG0BZAnAAHMBZSdBZDfAAFyBZPTBZGXAABsBZMRBZJhAAGgBZLLAAAGAABqBZOLAAAGAABqBZRjAAAuAACCAAHyBZpTBZWjAAAuBZoLBZZXAACSBZjZBZgfBZdhAAD4BZfRAAECAACoBZinAAGoAAFiBZnRBZmhAAGgAABMAAGSAADOBZrjAAAuBZzLBZyXBZvnAAGoBZxVAAFSAACCAABAAADOBayLBaVXBZ4jAAAuBZ6TAACSBZ8JAAAGBaUVBaJRBaInBaBhAAA-BaHZBaEdAAAoBaGfAABiAAB8AABMAACEBaTZBaSnBaRhBaOdAAAyBaQfAAD4AAB8AAAsAACEAACuAAAaBaXJAAAGBaxTBaajAAAuBawnBapRBaehAAGgBaifBahVAADKAAAKBaoVBanZBamdAAAoAABuAABMAAAKBavZBauhBatdAAAyAABuAACoAAGSAACEAABABbgfBbHTBa2jAAAuBbAZBa5XAACSBa_dBa8hAAAyBa-VAADKAAAKAAA4BbGhBbDXAACSBbFRAAGgAACWAABMBbJjAAAuBbfJBbUZBbTdBbOhAAAyBbSRBbRVAAAoAADcAAAsAAA4BbedBbdRBbcVBbbhBbanAABWAABSAABMAADcAACuAAA4AADOAABqBdnNBcgJBblLAAAGBcBfBboVAAGkBcAlBbrnAAEKBbtdAAFyBb3ZBb0TBbxRAAECBbzhAAD8AABWBb2jAABaAACCBb_hBb8TBb7RAAGCAAAoBb-jAABaAACCAAAyAABmBcflBcMXBcFnAAB-BcHTAACSBcJjAABaBcLVAAFuAACCBcOjAABaBceTBcXRBcShAAGCBcWZBcVbAADwAABqAAD4BcdZBccbBcbhAABMAAA-AABqAABiAABwAABmBdKTBdJjBcklAABaBc4bBc3LBcoXAACSBcqVAABgBcwZBcthAADuBcvRAADwAAA-BcydAAA4Bc2RBc1hAAAsAAAyAAAoAABmBdILBc7nAAGMBdHfBc-VAABgBdEhBdBZAAEEBdDdAAH6AAHyBdGdAAH6AAHyAAB0AABmAAE2BdmjBdlXBdOlAABaBdWbBdVLBdSdAAA4BdUVAAFSAAAeAABmBdkLBdjfBdeZBdbnAAGMBdddAAH6AAHyBdgnAAGMBdidAAH6AAHyAAB0AABmAABAAAE2BebVBeanBeZdBdyTBdtbAACgBdvlAACsBdxfAADKAAB0BeIXBd1lAAB-Bd3bAAB6BeBZBd6RAAAoBeALBd9jAAHGBd_JAAAGAAE2AABmBeDjAAHGBeHJBeGLAAAGAABmAAE2BeYjBeLbAAFsBeNlAABaBeXLBeUhBeRZAACeBeTJAAAGAABABeWJAAAGAABAAABmAABwAAHWAABGAAAYBl8PBh9NBfUVBehJAAA6BetnBekpAAAYBemfAAAMBeoXAAAKBeqTAAC4BesjAAEQAABwBevfAAAMBfTbBeypAAAYBe0XAAAKBfIZBe_LBe4RAADYBe6TAAC4Be-hBe9lAABMAAEeAAA-BfHlBfGjBfDRAAG8BfFhAABMAAA-AAGYAAEeBfShBfRRBfMjAAFoBfQLBfPTAAC4AABwAAGYAABiAAD4AAF4BgcnBfXjAAEQBgZTBfydBfbXAABuBfdfAAB8BffpAABGBfxbBfmhBfjZAACeBflRAAG4AABiBfwRBfvZBfqLAAA4BfsJAAA6BfulAAG-AADOAAD4AAA-AAFwBgIRBf1JAAA6Bf3hAAG4BgDZBf6fAAECBgCbBf9LAADSBf_XAACSBgBlAAG-AADOAAA2BgHbBgGpAABGAAAyAAA2BgKXAACSBgYZBgNpAABGBgXbBgWhBgRLAACIBgTJAAA6BgVlAABMAADOAAA-AAA2AAAoBgbpAABGAADmBhAdBgfJAAA6BglLBgibAAA4BgkfAAB8AAFwBg_TBg-jBgppAAAuBgrfAAB8Bg9bBguXAABuBg2RBgxhAAAsBg1ZBg0lAACuAAEeAAD4Bg8hBg7ZBg6lAABMAAEeAABiAAA-AAFwAAGYAAC0Bh8bBhjZBhaTBhPRBhGJAAA6BhILAADSBhOjBhLfAAECBhNlAACuAAEeAAGYBhZhBhWjBhTJAAA6BhVlAABMAAEeBhYlAABMAAEeAABWBhijBhhlBheLAADWBhgJAAA6AAC0AAEeAACCBh7hBhyTBhxRBhopAAGgBhqJAAA6BhuLBhtlAAG6AAEeBhwjAAAsAAGYAAAoBh6jBh1JAAA6Bh5LBh4lAADWAAEeAAC0AACCAACeAAA2Bh_JAAA6Bl7LBj4jBi_TBiElAADWBiqbBiRZBiIRAADSBiKhAADUBiQVBiNpAAAuBiPXAACSAAA-AAF2BiTpAAAuBihhBignBiXVAACCBiZXAACSBibRAAAsBifdBiefAABqAABiAAAoAAEeBipdBikVAADQBioRBinfAABqAAD4AAF2AAAyBi-nBitVAACCBivXAACSBi3RBiyhAAAsBi2ZBi1fAAECAAFwAABMBi9ZBi8hBi7fAAEEAAFwAAF2AACkAAEeBjBlAADWBjlbBjUhBjFZAADUBjLRBjKnBjJVAABWAAAaAAEeBjTdBjOfAABqBjSXBjRnAAHGAAEeAABiAAHABjkRBjdZBjYXAACWBjcVBjbdAAAoAABsAAAaBjjdBjgfAABqBjipAAAuAAD4AAE4AAGyBj3nBjwZBjvdBjqhAACeBjuRBjtVAAAoAAAaAAGyAAA2Bj2RBj1hBj0VAABWAAAaAABMAADsAAEeBlETBkZbBkYlBkHRBj-ZAADSBkApAABmBkChAAG6BkGdBkFVAADQAACQAAAyBkVVBkKfAABqBkMXAACSBkUZBkPdAADQBkRhAABMBkTpAABmAAA-AABiBkXpAABmAACQAAD6BlDlBkuhBkdRAAG6BkpVBkgfAADKBkonBkndBkkZAACeBkmXAACSAABiAAA2AACEBktZBkspAABmAACQAACkBlCZBk9VBkyfAADKBk8nBk7dBk2RAAAoBk4XAACSBk6pAABmAAA-AAA2AACEBlBRBlAfAAECAAFwAAFqAADqAAD6Bl6VBlfRBlenBlRdBlKZAAAoBlMhAABWBlQbBlPlAAHyAAD6AADqBldXBlcbBlVZAACWBlXhAABWBlblBlapAABmAAAyAAD6AAA2AABsAACEBltZBlshBlrlBlkbAABMBlqdBlnpAAAyBlpnAACeAACEAAA2AAD6AAAsBl5bBl4lBlxpAABmBl3hBl2XBl1fAABqAAE6AABwAAAsAAD6AADsAAAaAAAIBucNBohJBmuVBmBTAAAaBmDpAAG0BmFfAAGkBmnLBmibBmZZBmQnBmLhAACIBmNXAAFuBmPjAACEAABwBmSRAADYBmUXAAFuBmYhBmXlAABMAAEeAAA-BmbXAAFuBmhhBmgRBmfjAAFqAABwAABiAAD4BmmnBmllAABSAAB0AAF4BmtnBmqjAACEBmsXAAFuAABwAAGcBoKLBnbnBmyjAACEBnYTBnFdBm2bAAA4Bm4XAABsBm-RBm7hAAG2Bm9fAAFyAAFwBnEZBnBhAACeBnDfAAFyAAFwAACkBnPRBnIhAAG2BnMZBnLbAAAgAAA2BnOlAABSAAE4BnXZBnWbBnTlAABSBnVhAACIAAF2AAA2AAAoBnalAABSAACqBn9bBnedAAA4BnwZBnpTBniRAAAgBnohBnljAADCBnnlAABMAAEeAABWBnvjBnshAADCBnulAADOAAEeAACCBn8hBn7RBn2TBn1lAAGwAAEeBn6jBn5lAADOAAEeAACCAAAoAACeBoJlBoGTBoFdBoCXAABsBoEfAAFyAAFwAAA2BoIjAADOAACCAAEeBogfBofpBoOjAAAuBocTBoTRBoSXAACSAAAOBoVdAAFyBobZBoYhAAD4BoanAAHMAABWAAAoBoenAAHMAACCAAC2AAAQBs_LBq0TBpdjBoqVBonlAADcBopnAACCAAEeBpGRBo5ZBouhAAAsBowXAACSBo2bBozlAACuBo1nAACKAAEeBo4fAAECAAFwBo7hAAAsBpBbBo-dAAA4BpApAAAuAAAyBpFnBpElAABSAABMAAEgBpIXAACSBpYZBpThBpQbBpNlAABMBpPnAACIAAEeBpSfAAEEAAFwBpXnBpWlAABSAAF2AABWBpcdBpbbAAA4AACkAAAoBqdnBp6bBphlAABSBpvhBpkZAACIBpsVBpnRAABWBppfAADKBprXAACSAABiBpuXAACSAAF0BpxXAACSBp5RBp4VBp1ZAADYBp3fAADKAAE8AAF0AACoBp8lAABSBqUZBqHfBqARAAECBqEhBqDdAACeAAA2BqGXAACSAACoBqTpBqSdBqLhAAAyBqRVBqORAAAoBqQXAACSAACoAAFwAAA2AAB0BqchBqZRBqYpAAGgAAE2BqbXAACSAAGSAABMBqzfBqypBqxlBqiVAABUBqqhBqlZAAD4BqnRAAGgBqpbAAB0AACkBqwRBqtZAAECBqvbAAB0AAEgAABWAAEeAAEOAAFiBsgVBrvnBrKhBq9ZBq6dAACeBq8bAACIAAA2Bq_RAABWBrJXBrCjAAHGBrElAABSBrIbBrHfAAFOAAE-AACuAABABrcpBrNlAABSBrPjAAAuBrbRBrWZBrTbAADYBrVdAAAoAAA2BrabBrZfAAFOAAE8AABMAAAsBruRBrlZBrkXBrhdAAAoBrjbAADYAAA2AABABrtdBrobAAA4BrsjBrrlAABSAABMAAE2AAAyAAGABsJbBr0pBrzlAABUAAEeBsIjBsBhBr6ZBr5lAABMAAEeBr8fAAFOBsARBr_lAABKAAEeAAE-BsHRBsEZAADYBsGdAAA4AAAyAAGAAAEOBsNpBsMlAABUAAEeBsfjBsYZBsXdBsSRAAAoBsWhBsVfAAEEAAF4AAGAAAA2BsehBsdRBsclAABKAAEeAAGGAAEgAAEOBsqjBspXBsknAAHGBsofBsnpAAAuAAAeAAAUAAAcBs-pBs9lBs8fBsvbAAB0Bs3ZBsyhAAD4Bs2XBs1RAABiAAAsAAAcBs7RBs6nAABSAACCAACkAAAUAACqAAAeBtpTBtIjBtDpAAAuBtHVBtGnAACCAAGcAAC2BtonBthVBtMfAADKBtYhBtXdBtWpBtRRAABWBtTZAAAyBtVXAACSAABiAAE2AAFmBtgZBtfdBtcRAAAoBteXAACSAACoAAFmAAE8BtnfBtmpBtlXAACSAAAOAAC2AAAQAAGYBubVBtyjBttpAAAuBtxnBtwXAAHGAABAAAGcBuanBuHRBuGXBt7ZBt4dAAAoBt6fAABiAAFmBt9hAABWBuFbBuElBuDfBuCpAAB0AAE2AAE8AADOAADCAABABuZhBuQZBuPpBuMdAAAyBuOfAAD4AAFmAAE2BuYbBuXlBuWfBuVpAAB0AAE2AAE-AADOAAAgAAAsAAGYAAC0BxiVBxFnBwYdBvJjBuiTAACCBvILBu5JBumbAAHUBuwZBuphAACeBurXAAHGButpAAAuBuvRAAAoAAA-BuyXAAHGBu4RBu1hAABWBu3lAADOAABMAAEoBvBZBu8hAACeBu-RAAAoBvApAAAuAAGABvFRBvEXAAHGAABABvHXAAHGAABAAAAIBvjTBviLBvRJBvObAAAiBvQfAADKAAFABvZZBvURAAAoBvWhAACeBvYXAACSAACoBvbfAADKBvhhBveRAABWBvgXAACSAABiAAE8AAAIBwFJBvqZBvnhAACeBvpRAAAoAAAsBv2bBv1LBvuXAAEyBvwfAAFeBv0RBvzhAABWAAFCAABiAAAIBwAXBv_LBv6lAAEwBv-RBv9hAABWAABMAACuAAAIBwERBwDhAABWAAEqAAEoBwPRBwIZAAAoBwKhAABWBwObBwNlAAHyAAD6AADqBwXhBwSZAACeBwWbBwVlAAHyAAD6AADsAAAsBwcTBwbfAADKAAB8BxEXBxDLBwgjAAHGBwuRBwjhAABWBwtfBwmZAABiBwslBwrpBwqbAAB0AAA2AAAyAAE4AAB8Bw6JBwxlAAEwBw5ZBw4fBw3hBw2pAAD4AAHWAAAsAAB8AAE0BxCZBxBpBxAfBw_hAAD4AAAsAAB8AAE2AAHAAAAIAABuBxhfBxgpBxJTAADKBxflBxUZBxTXBxOhAAD4BxQRAABiBxSjAAAuAAAsAAEWBxWbAAB0BxeXBxZjAAAuBxdhBxcRAAA-AAEcAAEgAAEWAAEeAABGAAEaByILBx7JBx6fBx5XBx4pBxpTAACSBxrjAAAuBx3lBxubAAB0Bx0ZBxxhAAD4BxzRAABiAAAsBx2nAAEwAACCAACqAAAYAAAKAAAMByHTByAjBx_XAACSAAAKByGpByFfByEXAACSAAAKAAAMAAAYAAAaAAAICA1DB2yPB0fNBy0nByPpAABGByRfAAEaByTXAAEWByrjByWlAAEUByqbByhZByahAAEYByeTBydRAAESAAA-BygdAAC-AAHmByjdAAC-BypRByohBynTAAAsAAHmAAAyAAA0AAB0ByzTByydByvbAAC-ByxlAAEUAAB0AAAwAABwBzadBzFVBy4pAAAYBy6XAAAKBy8fAAAMBzETBy_bAAC-BzDlBzCjAADoAACGAAB0AAGKBzHbAAC-BzZTBzYjBzTJBzMXAABABzOlAABIBzQpAAE2BzSfAAB8AAB0BzVLAAASBzXfAAB8AAHkAACGAACmBzqVBznTBzmjBzfJAAAaBzhlAADoBzlbBzkLAAASAAGuAAHyAACGBzpXAAAKAAGKB0ejB0dTB0AJBz7ZBz0RBzxbAAAmBzzlAABIAAHyBz6hBz3bAAA8Bz5lAABIAAHyAABWBz_hBz-RAAAsAAAoAACeB0YZB0VbB0MRB0FfAABCB0HpAAHoB0JLAAASB0LlAACuAAGuB0UhB0PfAABCB0RlAABMB0TLAAASAAGuAABWB0XLAAASAAGqB0chB0bRAAAsAAAoAACeAACmAACGB2xJB18jB07TB0kpAAE2B0mLAAASB0olAABIB06VB0rfAAAUB05bB0uXAAAcB00ZB0xRAAAmB0zhAAA8AAA-B04hB03RAAAsAABiAAD4AAB0AABUB09lAABIB0_LAAASB1nbB1CpAAE2B1WhB1FZAAA8B1VVB1MXB1JRAACoB1LdAAB6AAFWB1UnB1PRAABWB1TdB1SfAABCAABiAAA0AABSAABUB1mRB1hZB1aXAACOB1gVB1fnB1edAAAoAAHmAABSAABUB1ldB1kfAABCAAD4AAAyAAGmB17nB1qpAAEOB16VB1zhB1uRAABWB1yZB1xfAAE8AAB0AACMB15ZB14RB13dAAAoAAA4AAGmAABMAABUAABSB2aTB1_LAAASB2ZlB2CpAAGiB2YdB2XVB2GXAAAcB2IfAAAUB2SZB2LRAAAoB2NbAAAqB2RhB2QnAACeAACGAAA-B2WhB2VRAAFKAABiAAD4AAFIAAAwAABOB2ulB2dpAAGiB2tVB2sXB2nZB2mdB2jRAAAoB2lhAAB2AAAsAAAwB2rdB2qnAAB-AACGAAAwAABwAACmB2wLAAASAABOAAAWB-UNB8fJB6SjB5LTB3iLB25VAAAaB27lAADOB3NbB2-dAAA4B3GZB3BRAAAgB3DhAADCB3FnAACEAABWB3InAACEB3MRB3LhAAAsAACeAAAoB3PnAACEB3hdB3chB3TfAAH6B3VRAAAsB3XXAABsB3bZB3apAAAyAAB0AABiB3gRB3fZAAHAAABMAABWAAHyB4SpB3lVAAAaB3nlAAGiB39bB30RB3rZAAHoB3tXAABwB3vhAAAsB3xdAADyB3znAACEAACeB32dAADyB38ZB35hAAD0B37nAACEAABWAAAoB4HRB4AhAAAsB4GZB4DXAABwB4FfAAE6AABqAABMB4PZB4KnAACEB4OhB4NdAAAyAAHyAABWB4RXAABwAACWB5KlB4nfB4WnAACEB4eZB4ZRAAD-B4bhAAD8B4dVAAAaAABWB4gdAAEIB4mhB4jVAAAaB4lRAAAsAAAoAAAyB4vRB4qhAAAsB4uZB4tbAACuAABqAAD4B5BXB4ynAAB-B40dAABsB48ZB43VAAAaB47bB46hAABMAABWAABqB5AhB4_VAAAaAAAoAAAyB5JZB5EnAACEB5IhB5HbAABMAABqAAA-AABiAABmB5NnAACEB5rdB5WbB5RLAAA4B5TpAADyB5VXAAB6AAGKB5clB5ZLAADOB5bfAAEIAABqB5qVB5jRB5gZAAAoB5ihAAFqAABMB5lpAACQB5pLB5oXAAFSAAGKAABmAACmB6LZB6KVB57bB5wpAACQB56XB5zLAAFSB51RAACOB55hB54lAABMAABmAACAAAGKB6JlB5-LAADOB6IXB6BpAACQB6HfB6ERAABiB6GhAAD8AACAAABqAAGKAAHyAACmB6RRB6QhB6PVAAFqAACmAACeAAFWB7eTB7DdB6sLB6XbAAA4B6blB6anAABSAACGB6dVAAAaB6lRB6gZAAHAB6kpB6jnAAGoAACGAAFIB6rhB6qpB6pZAAAyAAEuAAFIAABQB6-pB6vbAADyB63ZB6yhAAAyB60RAAHAB62VAAAaAABQB65lAAGiB67XAABsB69VAAAaAAH0B7AXAABsB7CVAAAaAAFIB7dpB7GlAAGiB7cbB7TZB7KVAAAaB7MhAAD0B7SRB7PLAAAgB7RXAACOAAH0AABQB7VVAAAaB7bRB7ahB7ZnAAG2AACGAAFMAAAoAAFcAAAwB8KpB8JnB7ilAAGUB70bB7ldAADyB7tZB7sVB7pRAAGIB7rhAAD0AAAsAACmB7zRB7yVB7xhAABWAAFMAACmAAFWB8IdB7_ZB74hAAAyB76LAAGoB7-VB79RAAAoAAAsAACmB8HRB8CLAAGoB8GVB8FhAABWAABMAACmAACuAAFcAACGB8eVB8ddB8cXB8PbAAB6B8TlB8SnAAB-AACGB8ZRB8WZAAAoB8YLAAFSAABmB8bLAAFSAABmAABwAAAwAACmB9rpB8ilAAGiB80bB8pXB8mdAAB6B8ofAABCAAH8B8zTB8ujB8tVAADmAAEMB8ynB8xLAAGoAADOAACGAABAB9OLB9JXB84VAAFSB9IfB9BZB88dAAH6B9AjB8_TAABwAACmAAFcB9DdAAH6B9HjB9GTAABwAACmAAFcAAHuB9NTB9MnAAGoAADeAABAB9qjB9XTB9SVAADmB9WfB9VXAABwAAEMAABqB9pVB9oXB9hRB9gdB9dZAAAoB9fhAAA-AABMAAGqB9nZB9mhB9ldAAAyAAGqAAGwAAAgAABAAACmAADOB-TVB-SnB-FLB9-dB9xlAABSB9zbAAA4B97ZB92RAAAoB94XAAFSB96hAACeAAA-B99fAAH6AAB0B-EjB-BTAACCB-DXAAFSAABAAAAwB-RlB-IfAAEKB-QdB-LXAAB-B-PTB-OjAACCAAE2AABAAAH8AABmAAF6AAHwCAUpB_7XB_UfB-ZlAAGiB-bbAABCB-5jB-eTAABwB-qZB-hhAAD4B-jRAABiB-pLB-onB-nJAAHQAAAWAACAAAGmB-0LB-vRB-uhAAA-AABMB-znB-yJAAHQAAAWAAHSB-4RB-3hAAA-AABMAACMB_TLB_IZB_HdB--RAAA0B_AhAAAyB_GVB_FJB_ETAAEiAAAsAAAWAABQAAFcB_MRB_LhAAA-AABMB_STB_RVB_QJAAEiAAAWAAEuAACuAABOB_6JB_XlAAGiB_bbB_adAAB6AAB8B_5LB_ijB_fTAABwB_hnAAHQAAEaB_4dB_vZB_uVB_nRAAAoB_tnB_qhAAAyB_sTAAEiAAAsAACGAAAMB_3hB_yRAAA-B_2TB_1VAAEiAAAMAACuAABMAAB8AABqAAAWCATTCASnCARVCAAlAAGUCACjAACCCAQdCAJZCAGhAAAyCAIRAAAoAAEkCALbAADyCAPRCAOhAABWAABMAAEmAABuAAAKAAEWAAB4CA0JCAzjCAynCAxVCAwdCAhlCAcbAAHyCAeTAACCCAgXAAB-AAB4CAvLCAkbAAHUCAmXAAHQCAqhCApTAACCAAB4CAuZCAtRAAAoAAA-AABMAABmAAHWAAAYAABGAACaAAAWCI5jCFSJCDfTCCqPCBTVCA8NAAAaCA-pAAAeCBSLCBBfAAAUCBPbCBElAADOCBGXAAAcCBKZCBJnAACCAAEeCBOhCBNRAAAsAABiAAD4CBRlAADOAAB0AAAICBxnCBWNAACECBwLCBrbCBafAABqCBcpAAEOCBkZCBfRAAAgCBhhAADCCBjlAADOAAF2CBqhCBnRAAAsCBpdAAHUAAAoAAD4CBtpAAEOCBvfAAFiAAFwAAAICCNRCB0hAAAsCB8ZCB5bCB4lAACuAAEeCB7fAAE-AAFwCCMbCB_pAAE2CCLdCCGNCCDXAABACCFfAAB8AAD4CCKLCCJfAABqAAD4AAAIAAAyAAEgCCjbCCilCCRLAADOCCTXAABACCXZCCWhAABMAABWCChdCCapAAE2CCghCCfNCCefAAB8AABiAAAIAAA-AAAoAAEeCCpZCCofCCnhAAE8AABWAAFwAACkCDANCCtVAAAaCC5LCC0bCCxlAADOCCznAACEAAEeCC2lAADOCC4nAACEAAEeCC_fCC-pCC9XAABwAAAOAAC2AAAQCDeLCDPbCDKnCDFVAACCCDHdAAHUCDJfAAHaAAAMCDOpCDNXAABwAAEWAABGCDdfCDWpCDTXAABwCDVVAADmAAAKCDcdCDbnCDaVAACCAAAYAABGAAA2AAFAAAAICEjnCDiNAACECEEPCEDLCD8bCDnfAABqCDppAAEOCDzZCDshAADCCDulAADOCDyRCDxXAACWAABcAAGCCD1dAAHUCD7RCD6hCD5XAACoAAHmAAAyAAFWCD-pAAEOCEAfAAFiCEClAADOAAB0AAAICEiLCEbdCEIbAAHUCEaVCERZCEMRAAAoCEOhAACeCEQlAADOAAGCCEZRCEYXCEVhAABWCEXlAADOAABMAAB4AADwAACmCEhXCEgbCEffAAHaAAB8AAA2AABuAAAICFRVCFCNCErPCEopAAAYCEqXAAAKAAGKCFBlCEuLAADOCEybCExpAACQAAGcCFAfCE7RCE6dCE3ZAAAoCE5hAAFqAAEgAAA2CE_ZCE-pAACQAAGcAADwAABqAAEeCFIPCFHLCFGlAADOAAEeAAAICFQXCFPLCFOfCFNlAADOAAEeAAEaAAAIAAB4AACmCHSTCHRNCGePCFpVCFYpAAAYCFoLCFbfAAAMCFdlAADcCFnbCFiZCFhnAACCAAEeCFmhCFlnAACCAAEeAAD4AAB0AAAGCF7dCF0nCFtfAAB8CFvpAABGCFzbCFyLAAA4AAAGAAFwCF6LCF3bAAA4CF5fAAB8AAFwAAAGCGdbCGQnCGPLCGIZCGBRAACKCGDfAABqCGFlAABSCGHhAACIAAF2CGKpAABGCGOhCGNRAAAsAAAoAAAyAAAGCGclCGXZCGURAACuCGWhAABMAABWCGbRCGahAAAsAACeAAAoAAEeAAA2CHQLCGlVCGilAADcCGknAACCAAEeCG_bCG6nCGpdAAA4CGzZCGyfCGtRAACKCGvhAACICGxlAABSAAF2AAHuCG5fCG4pCG3XAABwAAEMAAHwAAHuCG-XCG9pAABwAAF6AADeCHPfCHOXCHFZCHEpAABwAAHwCHNdCHIlAABYCHMhCHLpAABwAAHwAABMAAA2AAEMAAFwAAAGAAAWCI4VCI3NCHuPCHlnCHidCHZpAAAYCHbXAAAKCHdfAAAMCHhlCHgLAABSAAAGAABcCHkXAAAKAAHmCHpdCHoXAAAKAAGKCHtbCHsXAAAKAAGKAAA2CI2LCIRnCICdCHzlAABSCH7RCH2ZAAAoCH4bAAA4CH6hAABWAABMCH9bAAA4CIBZCIAhAACeAAGCAADwCIQbCIJRCIGhAABWCIIfAAFOAAH8CIPZCIMhAACICIOlAABSAAGCAAFWAAA2CI1XCIiRCIddCIWZAAAoCIYbAAA4CIclCIbhAABKAAEgAAEeCIhbCIgfAAFOAAH8AAA2CIsbCIlfAAFOCIrhCIqlCIpZAABMAAE-AAEeAACACI0ZCIzfCIyhCIxpAAD4AAF6AACAAAF4AADwAABAAAAGAAAWAACmCNbnCLaNCJZPCJQVCJNdCJApAAAYCJCXAAAKCJEfAAAMCJMTCJLbCJILAAA4CJKJAAAaAAAGAAH2AABwCJPpAAAYAAAwCJUdCJTpAABGAAFICJYTCJXpAABGAAAwAACmCKXVCJ6dCJfLCJelAABSAABaCJ5JCJiTAAAaCJqZCJppCJmhAAAyCJoRAAAoAAAsAAFUCJ0RCJzpCJuhAABWCJybCJxlAAHyAABaAADuAAFUCJ4bCJ3lAAHyAABaAADwAAAGCKWbCJ_LCJ-lAABSAABaCKVpCKUJCKLhCKERAABWCKIZCKHfAAD4AAFmCKKTAAAaAAFWCKTZCKOTAAAaCKSlCKRfAAB0AAFmAABaAAFMAAAGAAAwAAA2CLZTCK0LCKjdCKgJCKdbAAA4CKflAABSAABaCKilAABSAABaCKzbCKuJCKphCKolAABSAABaCKtZCKsRAAAgAABQAAFMCKypCKxlAABSAABaAAAwAAA2CLYpCLXJCLIdCK9hCK6ZAAAyCK8XAABsAAAOCLHlCLAbAAHyCLGfCLFRCLEXAABsAAAOAABQAAAQAABaCLWfCLVlCLQZCLNhAAD4CLPbAAB0AAA2CLURCLThAAG2AAFMAAAoAABaAAAQAAAGAAC2AACmCMeVCMHdCMGlCLzZCLghAACeCLiRAAAoCLqPCLpJCLoTCLnLAAHiAAAIAAAsAAAWCLypCLxJCLwTCLvLAAHiAAAIAAAsAAAWAACaCL1bAAHyCMFhCL4RAABWCMETCL_PCL-JCL9LAAHiAAAIAAAWCMDLCMCJAAHiAAAWAAAIAADwAADuAABaCMdbCMWPCMVlCMUJCMPTCMOpAAAeAAAwCMTpCMSLAABmAAAIAAAwAAAWAABaCMcpCMblCMafAAB0AAB8AABaAAAwAAA2CM8PCM7TCM6JCMpbCMolCMnpCMmLAABmAAAIAAFIAABaCM5dCMyZCMxfCMuRAAE-CMwhAACeAABQAAFwCM4LCM3lCM2pAABmAAFIAABaAAAIAAA2AAAWAACmCNaJCNZLCNYpCNXTCNGbCNFlCNEXAABkAAAKAABaCNWfCNPZCNKhAAD4CNOXCNNRAABiAABQAAAKCNVRCNUhCNTXAAA-AAAKAADuAACkAAAMAACmAAAYAAAIAAAWAACGChIVCXfNCO2PCNhpAAAYCO1dCO0nCNlfAAAMCNnXAAAKCOPTCN8bCNrjAACCCNtLAAA4CNzZCNwlAAHyCNyJAAAaAADOCN7hCN6BCN3DAACgCN5RAABWAABiAAAuAAD4COOlCN_jAACCCOHhCOCRAABWCOGDCOFBAACsAAAuAABCCONZCOMBCOLDAACsAABCAAAuAAD4AAB0COhZCOWbCOThAACeCOVRAAAoAAA-COglCOZhAACeCOfBCOejCOdDAABaAABCAABwAACSAAB0COzjCOqbCOllAAHyCOpBCOoDAAFsAAGiAACSCOyDCOxRCOwlCOvBAABaAACSAAB0AABiAABCAABwAABEAAHECUqnCSFdCQULCPbJCO8TAAAaCO-bAAA4CPAlAABSCPCjAACECPQZCPJpCPGhAAAyCPIRAAAoAAAsCPPBCPMRAAAoCPODAAAGAAGiAAAuCPWDCPVRCPUhAABWAABMAACuCPaRCPZhAABWAABMAACuCPdlAABSCPfbAAA4CP9ZCP0pCPjhAAAyCPrTCPmjAACCCPqDCPpBAABgAAA6AABICPtRAAAoCPzDCPyBCPxjAAGMAAAsAAA6AAFKCP8jCP3RAAAoCP5TAACCCP7hAACeAAGAAAE2CQJjCQATAACCCQERCQDhAABWAABMCQIDCQHBAAGMAAA6AAAmCQTDCQOTCQNBAABgAAA6CQSRCQRhAABWAABMAACuAABICREJCQXjAACECQZTAAAaCQrBCQqDCQdbAACYCQjZCQgRAAAoCQihAACeAAAsCQllAAGsCQpRCQohAABWAABMAACuAAASCQzZCQypCQvhAAAyCQxRAAAoAAAsAAAuCRDDCQ8RCQ3hAABWCQ7bCQ6lAAHyAADWAADUCRChCRBbCRAlAAHyAADWAADSAAAsAAASCRmjCRHTAACCCRXRCRWXCRLZAAAoCRVDCRUBCRPbAAFsCRRhAABWCRTlAABaAABMAAA6AAASAABACRlBCRcbCRbDAAFsAAASCRkZCRfhAACeCRjlCRiDAABaAAASAAGwAAAgAAA6CSElCR3ZCRqhAACeCRsRAAAoCR2pCRvbAAHyCR1DCR0TCRzBAACsAAA6AAAsAAASAAE2CR5bAAHyCSDhCR8RAABWCSCTCSBDCSABAACsAAA6AAASAAAgAADCAADOCTjLCSyJCSJjAACECSxpCSMlAABSCSiDCSPBAAAGCSRTAAAaCShXCSaRCSVhAAA-CSZZCSYbAADYAAFcAAFMCSgZCSfbCSefAAFOAAAEAAFcAAFWAAACCSwbCSpZCSmRAADYCSofAAFOAAAECSvhCSsRAABWCSuTAAAaAAE0AAE4AAA2AAHECTipCS9TCS2jAACCCS4lAABSCS8DCS7BAABgAAA6AABICThXCTgfCTBlAABSCTPhCTERAAA-CTGbAAFOCTODCTNBCTKZAAD4CTMjAAGMAACuAAA6AAA2CTbDCTaBCTTbAAFOCTZZCTWRAABiCTYjAAGMAAAsAABMAAA6CTfZCTeRAABiAAFKAAE4AAAEAAACAAHECUpDCUMBCTxJCTwpCTpjAACECTrlAAGsCTvbCTufAAHIAAAEAADIAAHECULpCT4TCT1jAACCCT3lAACsAADOCUKXCUJfCUIbCUDhCT-RAAA-CUAjAAH2CUClAAB0AADOCUFjAAH2CUHlAAB0AADOAADIAAAEAAACAAHECUoJCUPjAACECUnpCUSTAAAaCUmXCUdRCUWhAAA-CUcbCUbfCUaZAABiAAFMAAAEAADICUlZCUkbCUjhCUifAAD4AAAEAAAsAADIAAFWAAACAAAuAAA6AAASCXepCVpJCVWdCUvTAAAaCVLBCVGDCUzbAACYCU1lAAHKCU9ZCU4RAAAoCU6hAAAyCU8jAACQAAAsCU_jAACQCVFRCVEXCVDhAAA-AABMAACUAACuCVKlCVJLAABUAAASAAEeCVVXCVSRCVPZAAAoCVRjAACQAACGCVUjAACQAACGAACSCViDCVfBCVaLAAAGCVebCVdfAAHIAAAEAADICVhjAACQAACGCVobCVnlCVmLAABUAAASAAEeAAA2CXdBCXYDCWJTCVujAADmCVwLAABgCV2bCV1XCV0fAAByAAFiAACUCWIdCWHfCWCZCV7RAAAoCV9hAAAyCWBXCWAlAABcAADOAACUCWGXCWFlAABcAADOAACUAABqAADICXXXCW4fCWhbCWWhCWPZAAD4CWRLAAFOCWTjAAH2CWVlAAB0AADOCWgRCWZZAABiCWbLAAFOCWdjAAH2CWflAAB0AADOAAGQCWvRCWkZAABiCWmhAAA-CWulCWpLAABUCWtdCWsjAABaAADCAACeAABMCW3hCWyZAAD4CW2lCW1LAABUAAAgAAGOAAGQCXGRCXFdCW8ZAAAoCXEjCW_bAAH4CXBlAABaCXDhAAA-AABMAAFiAAAECXWhCXNbCXMjCXLZAADuAAE-AAFiCXVLCXQlAABUCXUZCXTdAAAyAAAEAAE-AABqAAF-AABACXclCXbLAABUAAASAAEeAAA6AABECfhnCdWdCZpjCXkTAACCCZoPCYRJCXopAAEOCX-bCXrLAAHUCX9DCXuBAAFsCX2RCXxZAAAoCXzhAABWCX1fAAFiAAD4CX8hCX5ZAACeCX7fAAFiAAECAAGgAAAICYAfAAFiCYQDCYHRCYEZAAAoCYGhAABWAAD4CYLBCYKlAABaAAB0CYPZCYOhAACeAAGgAAECAABCCZnBCY4DCYVbAAFsCYnLCYeZCYZhAACeCYbRAAAoCYdpAAFUAAHOCYgpAAFUCYifAAFkCYmRCYlhAABWAAD4AAEACYxRCYqZAAAoCYwfCYthAABWCYvlAABaAABMAAHgCY3ZCY0hAACeCY2lAABaAAGwAAAgCZQRCY7ZAAAoCZFbCY-lAAHyCZAhAABWCZEfCZDLAABqAAAIAAD8CZHhAABWCZPfCZOlCZNLCZMpAABmAAD0AAAIAABMAABCCZcZCZThAACeCZblCZWbAAHyCZaLCZZpAABmAAHOAAAIAAGyCZmbCZflAAHyCZlhCZkfCZjLAABqAAAIAAEAAAGyAADsAAAWAADACdVPCbyJCaDTCZ4LCZvbAAAiCZxpAAAeCZzfAAAUCZ3DCZ2lAAHiAAB0AABCCaCDCZ_BCZ8bAACgCZ-fAAAUAAHgCaBpAAAeAAAuAAAICaJZCaGhAACeCaIRAAAoAAAsCbJBCaoDCaVbCaOfAAFgCaQXAAHeCaURCaThAABWAAFCAABiCadfCaYlAAGWCacRCabhAABWAABMAACuCajRCaghAABWCaiLAAAGAAHgCanpCamLAAAGAAHgAAE6Ca0bCarlAAHyCavfCauLAABqAAAICazRCayhAABWAAD8AAD-CbARCa3hAABWCa_fCa-pCa9LCa8lAABmAABMAAAIAAD0AABCCbIfCbHpCbGlCbFLAABmAAAIAACuAAHoAABCCbfRCbMhAABWCbUbCbPlAAHyCbTfCbSLAABqAABOAAEECbeDCbdfCbcLCbbpCbalAABmAABMAAAuAAFQAAEEAADuCbxfCbmbCbjlAAHyCblLAABqAABOCbwDCbvhCbuLCbtpCbslAABmAACuAAAuAACMAAAsAADwAAECCcUZCcTpCb2hAAAyCcElCb5bAAHyCb7LAABmCcDDCb-RAAAoCcCTCcBBAACsAAAWAAAsAAAICcSLCcHRAAAoCcRDCcQBCcPTCcMbAACgCcOfAAGaAAHYAAAsAAAWAAD6AADOAAD2Cc8lCcXbAAHyCcvhCcaRAABWCckTCcjBCceDAACsCciLCchpAABmAAD2AAAIAAAWCcuBCctfCcsDCcrpCcqLAABmAAAgAAD2AADsAAEAAAAWCc7DCc6BCczTAACsCc5fCc4pCc3LAABmAADCAAD2AAEGAAAWAADqCdUDCdTBCdKfCdJLCdCTAAGaCdEbAABqCdIRCdHhAABWAABMAACuAADOCdSbCdNTAACgCdRRCdQhAABWAAEGAAEAAAHYAAAWAAD6AADACfgPCeLJCdcTCdbpAAAeAAHECeKpCdfjAAEOCd3LCd2XCd1fCdsRCdlhAAA-CdnbAABqCdplAABmCdrZAABiAABMCdulAABmCdyZCdxhAAD4AAAsCd0bAABqAACuAAAEAAACCeJbCeIXCeHfCd8lAAB0CeCRCd_hAAA-CeBZAABiAAHCCeGZCeFhAAD4AAAsAAHqAAAEAAACAAA4AAHECffBCfIDCeZTCeQjAACCCeYfCeXpCeUlAACsCeWLAAGaAADOAAD2AAAECfHpCewLCevfCeejAAFUCeuXCepRCeihAAA-CekbAABqCemZAABiCeolAABmAABMCetZCeshAAD4AAAsAAHAAAACAAAECfGXCfFfCe8RCe1hAAA-Ce7bCe4lAAB0Ce6ZAABiAAHCAAA4CfEZCfDbCfAhAAD4CfCjAAH2AAAsAAA4AAHAAAAEAAACAAHECfebCfdpCfcfCfNlAAB0CfbjCfQTAACCCfaXCfXRCfUhAAA-CfWLAABqAAAICfZLAABqAAAIAAACAAD6AAAEAAHEAAA2AAAWAADAChHPCgyDCglBCgkpCfrTCfoJAAAeCfqjAADmAACECgDjCfuLAAFUCf8dCfxbAAH4Cf5ZCf0RAAAoCf2hAAAyCf4JAAE2AAG2Cf7lAABaAABSCgCbCgBXCgAfAAH2AAAEAAACAAA4CgHLCgGJAAAGAACECgbdCgaJCgPZCgMRAAAoCgOhAAAyAAAsCgTbCgSXAAHeAACUCgZRCgYhCgXXAAA-AACUAACIAACKAACECgjbCgiXCghlCggfAAB0AAAEAABSAAACAAA4AABECgxJCgqTCgppAAAeAABECgwXCgvjCgupAAE2AABEAACGAACSAAAWChGlChFpChCJCg3TAAAeCg9bCg8XCg7LAABmAAAIAACUChBXChALAABmAAAIAACUChELAABmAAAIAABEAAEeAADACjYPCjXpCjWfCjVXCiQNChPnAABGChRdAABuChzTChUjAABwChkbChXlAAB0ChdRChaZAABiChchAAA-AACeChjhChgJAABAChiLAABqAADOAABWChylChthChoRAAA-ChsDChrBAABcAACGAAA2ChxZChwRAABiAABWAACeAAHyCiPjCiGbCh3lAAB0Ch_hCh6ZAAD4Ch-BCh9DAAH2AAEeAACmCiFRCiEDCiDBAAH2AACmAAEeAABWCiODCiNBCiKLAAFUCiMJAAE2AAAiAACmAAA2AACCCiuJCiTjAAE2CiVTAABACinlCiYbAAB0CieZCibhAAD4CidRAABiAAAsCimBCihLAABmCilRCikhAAA-AADaAADYAACmCitBCisLCirDAAAGAACqAADcAACmCjILCjHTCiyjAABwCi0lAABmCjGDCi_RCi4ZAABiCi-BCi7bAABqCi9hAAA-AABMAAAWCjFhCjCZAAD4CjEbAABqAAHcAAFqAAD6AAAaCjUTCjLjAABwCjTlCjObAAB0CjSBCjRDAABcAAAIAAAWAADOAAAaAAAAAADgAADiCnONCmJJClUDCkxBCkWdCj7nCjgLAAAGCjibAACYCjklAAGsCj6pCjzZCjyfCjphAAAyCjxXCjsRAAA0CjuTAABsCjwjAACEAAAsAAAAAABqCj5XCj2TAABsCj4jAACEAADMAAAAAABmCkVpCkUXCj_TAABsCkTjCkCbAACYCkELAAAGCkSfCkLZCkIRAAA0CkKhAAAyAABWCkRRCkOhAAA-CkQlAABaAABMAADGAABqAACCAAAAAABECkwpCkvXCkufCkhTCkclAABcCkebAAByCkgLAAAGAADICknjCkkLAAAGCkmbAAH2AADICkrlCkqnAAGsAACCCktLAAAGAADMAAAEAAAAAADiCk5jCk4TCk3XCk2pAABwAADiAAAAAACmClTTClSpClRXCk-dAABsClQfClLhClCRAAA-ClGbClFZAAD4AAAoClKlClJLAABkAADIAAFcClPZClORAABiAABQAAFMAAAEAAAAAAAuAACmCmIpCmHfCmGXClpTCloLClblAABkClhZCleRAABiClghAAD4AAF2CljbAABoClnhClmRAAA-AACkAABMAAASCmBlClsbAAB0Cl4ZCl3dClwhAAAyClyRAAA0Cl2jCl1nAACEAABWAAAsAAA2CmARCl_LCl8jAADOCl-hAAA-AACiAAASAACkCmFjCmEnAACEAAEeAACqAAAAAADgAADiCnNBCmqDCmpTCmopCmnXCmQjAABwCmmfCmTlAABcCmdZCmWRAABiCmYhAAD4CmcLCmbnAABeAABWAADOCmfbAAByCmlLCmkRCmjhAAA-AABMAAHsAADOAADgAAAAAADiAAAkCnMTCnLpCnKfCnJXCm8ZCmxhAAD4CmzRAABiCm7lCm6LCm3bAAB0Cm5nAABSAABWAAASAAF2CnCbCm_lAAB0CnBjAABwAABICnIRCnFhAAA-CnHjAABwAAA8AACkAAAAAADgAADiAAAkAAA6AADA"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0223
