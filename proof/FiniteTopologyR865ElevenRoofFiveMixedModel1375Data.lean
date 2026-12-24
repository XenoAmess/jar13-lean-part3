module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1375

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1792, 1984, 448, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [130], [68], [132], [513], [257], [258], [514], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨49206, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨77, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨792, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨846, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨50504, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296264, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542024, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787784, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2376, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨2566, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨1331, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨543280, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨63656, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨555176, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50515, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨309416, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12952, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨771, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨59928, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43544, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨551448, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197272, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨656736, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨626688, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨38112, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26136, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1320, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨2309, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨12672, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨14494, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨27678, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨222336, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨37253, ⟨[(1,6), (4,6), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨208896, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨655365, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590213, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨14536, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨86, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨49197, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51496, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨21168, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542288, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657664, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788048, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨428288, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55424, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592000, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362624, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303144, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨24616, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨671784, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393256, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨196992, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨696320, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50694, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394496, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨329952, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨198856, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394776, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨328832, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨395616, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨342368, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨26976, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨219488, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨22752, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨340008, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217128, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨364544, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨610304, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨57349, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57427, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26115, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2334, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨57416, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2387, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨57374, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50437, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789035, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786477, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12931, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14469, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨197251, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨198789, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨328363, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨329901, ⟨[(1,6), (4,6), (1,7), (3,7), (0,8), (4,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨604416, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨235776, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543016, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨308357, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13541, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨540726, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨308424, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395574, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨394032, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨37584, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296523, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37579, ⟨[(1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26934, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨25392, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨3126, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨41032, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197800, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨417792, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨246984, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50763, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨342326, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨426056, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340784, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨37320, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341248, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨361168, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341507, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨360904, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394755, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨343045, ⟨[(1,6), (4,6), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨396293, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨340019, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨393267, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨197326, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨361094, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨361163, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53894, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37510, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543027, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24627, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨548869, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨354437, ⟨[(1,6), (4,6), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨328368, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352899, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨329910, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨197811, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨352640, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨328115, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨551168, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨786486, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20904, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨328104, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨541982, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917576, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545224, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59907, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428547, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602184, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590280, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨218368, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨414080, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨548936, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606632, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨41043, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541486, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541957, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨542214, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨246995, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788776, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426067, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1638, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨40965, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42595, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197861, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13491, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨1579, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨13480, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨38070, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨308382, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426014, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨246942, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42542, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨40990, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21163, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨13006, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨304384, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨2635, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨787717, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787974, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549638, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656134, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542035, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545488, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545157, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787795, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1381, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨428568, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789040, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨360837, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58118, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41734, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42294, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656694, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14547, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨198867, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨50462, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49966, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296222, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨607360, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨673024, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨655432, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨425989, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨852688, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨918352, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨852435, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917587, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426832, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360915, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3117, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨852614, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426758, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51507, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨672560, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨606896, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨590470, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671795, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨606643, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨58192, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨236584, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨546944, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393317, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨395875, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨396371, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨27653, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨27731, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨24677, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨37278, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27235, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨27720, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨396360, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨220232, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨20915, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨249928, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233544, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42336, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41808, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396318, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨53715, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44072, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198814, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨37331, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨234848, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BOkdAnBRAKEbADLfAAOHAAHNAACyAAJLAAB8AALXAABqAANVAABGAAEsAAQXAABqAASVAABGACklABPNAAWLAAAEAAwBAAZFAACqAAfJAAcDAACsAAeTAAHMAAAaAAnhAAiZAABuAAmDAAlTAAAsAABgAADmAApjAADsAAvPAAuDAAtTAAAsAABgAADmAADqAA4TAAzJAAHMAA3FAA2DAAGSAAAAAAG4ABEhAA7ZAABuABDDAA-jAADsABCFABBJAABaAABgAAG4AAFiABGjAADsABOPABNDABMFABLJAABaAABgAAG4AAFiAADqAB7FABSBAACqABmTABVDAAGSABXjAADsABfhABaZAABuABeJABdLAADkAAEsAAAAABlPABkJABjLAADkAAEsAAAAAACOABwhABpZAABuABvDABuJABtLAAACAAEsAAAuAAF4AByjAADsAB6PAB5DAB4JAB3LAAACAAEsAAAuAAF4AACOAB9jAADsACRhACAZAABuACQBACJDACETAAAsACIJACHLAAEYAAEsAAAuACPJACOLACNTAADkAAAaAAEsAABaAAAGACjPACiBACbDACWTAAAsACaJACZLAAEYAAEsAAAuAChJACgLACfTAADkAAAaAAEsAABaAAAGAACOADGNAC1FACoBAACqACuTACrDAAGSACtJAAHMAAAAACwLAAAEAC0jACznAACEAAAWAACAAC3LAAAEAC_JAC-BAC7DAACsAC9TAAHMAAAaAAG4ADFDADEjADDnAACEAAAWAACAAADmADKjADJnAACEAAAWAAHkAGBnAE6LADPHAAB8ADRXAAEqADTVAABGAENlADwJADXTAADkADfDADaBAAEYADcNAAAQADeFAADUAAAGADhNAAAQADpZADkhAABuADoBADnFAAEaAAAaAAF4ADvPADuBADtFAAEaAAAaAAF4AAB0ADyNAAAQAEEPAD1hAAEmAD9BAD4FAAEaAD8DAD7TAAAsAAAuAABaAEDDAEAjAADsAECZAABEAAHsAAAAAEMTAEHjAADsAELhAEKZAABuAAB0AACOAAAuAE3jAEyPAEdBAESFAABSAEYJAEVTAADkAEXDAAEYAAAaAEaZAABEAEchAACCAACmAEpTAEgJAADkAEihAACCAEoDAElFAAF-AEnNAACiAAAGAAAAAErNAACiAExDAEuZAABEAEwhAACCAACmAADeAE2hAE1ZAABQAAB0AAB4AE5NAACiAAD0AE8VAABGAE-XAAEqAGANAFBHAAFGAFRlAFKPAFFhAAEmAFHjAADsAFJZAABEAAHOAFMjAADsAFQhAFPZAABuAAB0AADqAF_jAFmhAFVZAABQAFjFAFYBAABSAFeDAFbTAAF-AFdJAABaAAAmAFiJAFhPAACCAAB0AAAAAFlPAACCAAB0AF-PAF1FAFqBAABSAFwTAFtDAAF-AFvZAABEAACmAF0JAFzDAABaAAFiAAAmAF5TAF4ZAABEAACmAF9JAF8ZAABEAACmAAAmAAB4AACAAAEsAIHlAGEVAABGAGgLAGTZAGIPAABEAGKjAADsAGMhAABuAGSXAGPNAACYAGRHAAB8AAGoAAB2AGVjAADsAGXHAAB8AGfNAGaXAACYAGePAGdhAAEmAAA6AAB0AAGoAGmPAGjZAABEAGlhAAEmAAA6AICXAHZNAHCTAGrHAAAYAGtjAADsAG5BAGwDAAAsAG4hAGzFAABCAG1JAAAuAG3ZAABuAAFmAADqAHBhAHAFAG9DAAAaAG_JAAAuAAAAAABSAADqAHEHAAAYAHWhAHVJAHOBAHJDAAC0AHLZAABuAHNFAABCAAEUAHQjAADsAHUDAHTFAABaAABSAAFiAABgAHYjAADsAADqAIBZAHcjAADsAHyFAHxHAHoJAHhDAACwAHjBAABCAHlTAAAIAHnhAABuAADCAHwTAHrBAABCAHtDAAAaAHvhAABuAAEkAABgAAGoAIABAH_HAH6DAH3JAAAAAH5TAAAsAABgAH-TAH9JAAAIAABaAAFYAAGoAABSAAA8AIGhAIFZAABuAAB0AAB2AI_LAIKVAABGAI-XAINNAACYAIPHAAB8AI9jAIyhAIjBAIUPAACCAIcTAIXDAAAsAIZFAABCAIbJAADkAABaAIiJAIfDAAEYAIhFAABCAAF8AABsAIrTAImJAADkAIqDAIpFAAAaAAAGAAAAAIxDAIwJAIvFAADiAAAGAABsAADeAI4TAI3ZAI2PAABEAACSAAA6AI8PAI7ZAABEAAA6AACSAAD0AAAWAKDNAKAXAJDHAAAYAJdBAJGVAABGAJWTAJJDAAAsAJRhAJQjAJNFAABCAJPJAAAuAAEuAACAAJVZAJUPAABEAACSAAA6AJcJAJZDAAC0AJbFAABCAAF8AABgAJ_jAJuhAJhVAABGAJpDAJoFAJlJAABaAJnTAAAaAABgAAC8AJtJAJsTAAAuAAFiAAAAAJ-ZAJxPAABEAJ5TAJ4FAJ1DAAAaAJ3JAAAuAAAAAAC8AJ9DAJ8VAABGAACSAADGAAA6AACAAKCVAABGAAAWAAAQAWmHAM1LALQnAKJNAACiAKLXAADOAKNjAAB-AK5FAKUDAKRJAADUAKTTAAFMAAAuAKmBAKbPAKYhAABUAKaZAAEwAABQAKdVAABAAKjhAKgZAACoAKifAABcAAB0AKllAAC8AACSAKsPAKphAAFIAKrZAAEwAABQAK0JAKvTAAAIAKzZAKyhAACoAADCAAC-AK4ZAK3hAACoAAGcAAGaAK_PAK8hAAFIAK-ZAAEwAABQALLBALGTALDDAAAsALFJAAAIAABaALKDALJJAAAAAAAuAAAaALPZALOhAACoAADEAADAAMAfALTNAAAEALVXAABeALXVAABAAL_lALgPALbZAAEwALdjAACAALfhAAEyAABQAL-hALjZAABuALxFALmBAABcALsDALpJAAACALrTAAGgAAAuALwJALvTAAAIAAC-AAGaAL9BAL4JAL1DAAAAAL3TAAAIAAAaAL8DAL7TAAAsAAAuAABaAADAAAB2AAAWAM0jAMDlAACAAMrhAMGVAABAAMIPAACCAMqXAMLNAAAYAMdFAMWJAMPDAACwAMRBAABCAMTTAAAIAMVZAACkAAC-AMcTAMZBAABCAMbDAAAaAAFKAABsAMpBAMkTAMhDAAAsAMjJAAAIAABaAMoDAMnJAAAAAABsAAF8AAFaAAAWAMvPAMuZAAEwAAA6AMzXAMyVAABAAACSAAB2AACEAPZNANMVAM5nAAASAM7fAAAMANLjAM-XAAAYANEhANBPAACCANDZAAFCAAB0ANGlAACKANKPANJZAABWAAA6AAB2AACEANOXAAAYANuPANXnANSZAAE4ANUjAAGoANWhAAFAAABQANhfANglANbZAAD4ANdjAAD0ANfhAAEAAABQAAAWANtlANsjANlhAACCANpFANoZAAFEAAA6ANrZAAFEAAA6AACEAAAWAO4lAN9jANynAAE2AN0fAAD0AN8ZAN5FAN4hAABuAAB2AN7hAABuAAB2AAB0AObZAOAhAABuAOOFAODBAAAGAOJDAOGJAABaAOITAAAKAABgAONJAOMTAAAIAADCAAEkAOaBAOVDAOSJAAAAAOUTAAAsAABgAOZTAOYJAAAIAADmAAAaAADEAOrFAOeBAAAGAOkDAOhJAABaAOjTAAAKAABgAOqhAOpJAOoTAAAIAAC-AAFgAABQAO3BAOyDAOvJAAAAAOxTAAAsAABgAO2TAO1JAAAIAADmAAAaAADAAPYhAPXnAO8ZAACoAPKFAO_BAAAGAPFDAPCTAAAKAPEJAABaAABgAPJTAPIJAAAIAAFgAAC-APWBAPRDAPOJAAAAAPQTAAAsAABgAPVJAPUTAAAIAAAaAADmAADAAAAWAACSASlVARelAPdjAACKAQlFAQEnAPhBAAFOAPpDAPkTAAFQAPmXAAAWAPoJAAE0AAAuAP1hAPsZAABuAPuPAACSAPwXAAAWAP0JAPzTAAAIAAC-AAGaAP3XAAAWAP_JAP-ZAP7PAABWAP9TAAAIAADCAABQAQDPAQCZAABWAABQAAGcAQkfAQHXAABkAQZhAQKZAABuAQQDAQNJAAGeAQPTAACIAAAuAQSBAAC4AQUPAACSAQYJAQXTAAAIAAC-AAGaAQfDAQcJAAGeAQeTAACIAAAuAQjPAQiZAABWAABQAAB2AACEARHhAQoZAABuAQqPAACSAQ6XAQtfAABkAQ5BAQ0DAQxJAAAAAQzTAAAsAADcAQ4JAQ3TAAAIAAEUAABaAAFaARGBARBTAQ-DAAAsARAJAAAIAABaARFDAREJAAAAAAAuAAAaAADAARNXARKfAABkARMnAAAWAACEARZBARUTARRDAAAsARTJAAAIAABaARYDARXJAAAAAAAuAAAaARdPARcZAABWAABQAADEASknASjfAR-FARjBAAC4ARrDARmTAACIARoXAABkARqJAAE0AAAuARtXAABkAR3hARwZAAA6ARyPAAGkAR2JAR1TAAAIAAC-AAGaAR5jAAGmAR9JAR8TAAAIAAHUAAEKASAXAABkASShASDZAAA6ASFPAAGkASRBASMDASJJAAAAASLTAAAsAAAuASQJASPTAAAIAAAaAABaAADAASiPASVjAAGmAShBAScDASZJAAAAASbTAAAsAAAuASgJASfTAAAIAAAaAABaAAHSAACMAACgAAAQAWlXAU4fATLPASqZAAByASwjAStlAABwASvnAABoAAAQAS6FAS5hAS0BAABCAS2lAAB4AS4nAAB2AAAQAABQAS-lAS9hAAB4AABQATKBATFDATCJAAAAATETAAAsAABgATJJATITAAAIAAFYAABaAAHSAUHlATOjAABwATshATRZAABuATfBATYDATVJAAAAATXTAAAsAABgATaFAABCATeJATdTAAAIAAFYAABaATrFATmDATjJAACwATlTAAAaAABgATqJATpTAAAIAAC-AAFgAADSAT6BATzDATwJAAAAATyTAAAsAABgAT1FAABCAT5TAT4JAAAIAABaAAFYAUGFAUBDAT-JAACwAUATAAAaAABgAUFJAUETAAAIAADCAAEkAAFeAUhTAUWFAULDAAAaAUVnAUUhAUPZAAA6AURBAABCAUTJAAAIAAFgAACSAAAQAUcBAUZDAAAsAUbJAAAIAABaAUgjAUfnAABoAAAQAAHSAU3JAUsDAUlBAAAAAUnFAACwAUrjAUqnAABoAAAQAAHSAU2FAUvBAABCAU1hAU0ZAUznAAA6AAAQAAC-AACSAAFYAABgAWklAVzZAVYnAU9hAABuAVLBAVAFAABCAVGDAVDJAAAAAVFTAAAsAABgAVKJAVJTAAAIAAFYAABaAVTDAVSFAVPTAAAaAVRJAACwAABgAAFaAVXJAVWTAAAIAAFcAAFKAVmFAVbBAABCAVhDAVeJAACwAVgTAAAaAABgAVlJAVkTAAAIAAFcAAFKAVyBAVtTAVqDAAAsAVsJAAAIAABaAVxDAVwJAAAAAABgAAFYAAFaAWDFAV2BAABCAV8DAV5TAAAaAV7JAACwAABgAWCPAWBJAWATAAAIAAFcAAFKAAA8AWjPAWWjAWPTAWIhAACCAWOBAWLDAAAsAWNJAAAIAABaAAFaAWVDAWShAACCAWUnAABoAAA6AAFYAWiBAWdDAWaJAAAAAWcTAAAsAABgAWhJAWgTAAAIAAFYAABaAAFaAAA8AACgAAEsAjUfAb9ZAZAPAWrXAAByAWtVAABWAX1lAWwhAABuAXQNAWzLAAAEAXBBAW2FAABOAW8JAW5DAAH0AW7TAADcAAAaAXADAW_TAAAsAABgAADmAXJTAXEJAADcAXIFAXHDAAESAAAAAAG4AXPDAXOFAXNJAABaAABgAAG4AAFiAXiFAXTBAABOAXbTAXWDAAESAXaJAXZLAABiAAEsAAAAAXhDAXgJAXfLAAACAAEsAAAuAAF4AX0LAXtJAXmjAAFEAXsBAXpDAAHoAXrTAABiAAAaAAAGAXzDAXyBAXxTAAAsAAAuAAAGAABaAAEsAY_nAYWFAX5BAABOAYDTAX8DAAESAYCJAX_LAABiAYBNAADcAAEsAAAAAYLLAYGNAAAEAYKDAYJJAAACAAAuAAF4AYVjAYOhAAA6AYUDAYTJAYSNAABaAAEsAABgAAFiAACAAYsLAYZNAAAEAYjJAYchAAA6AYiBAYfDAAHoAYhTAABiAAAaAAAGAYrDAYmhAAA6AYqBAYpTAAAsAAAuAAAGAABaAY-NAY1JAY0BAYxDAAH0AYzTAADcAAAaAAG4AY9DAY4hAAA6AY8BAY7TAAAsAABgAAG4AADmAAEsAAAWAZYhAZDlAABuAZFnAAA6AZRNAZILAAAEAZMVAZLjAAFCAACAAZQXAZPjAADMAACAAAAWAZXjAZUXAADMAZWVAAFCAAAWAAE2AaujAallAZcXAABwAZ-NAZfLAAAEAZhVAACKAZvFAZkBAAGqAZqTAZnDAAG8AZpJAAG0AAAAAZuDAZtJAABaAABgAAFiAZ3TAZyJAAG0AZ2BAZ1DAAAsAADmAAG4AZ9DAZ8BAZ7JAAFWAABgAAG4AAAaAaSFAaBVAACKAaDBAAGqAaLTAaGDAAG8AaKJAaJLAADaAAEsAAAAAaRDAaQJAaPLAAACAAEsAAAuAAF4AaUVAACKAakLAadTAaYJAADaAacBAabDAAAsAABaAAAGAajDAaiBAahJAAEKAAAuAAAGAAAaAAEsAapnAaoVAAGmAACSAatXAasVAABkAACSAAB2AbcNAaxLAAAEAbbVAbIBAa_JAa2DAAAkAa4XAABkAa-nAa7FAAC4Aa9TAABmAAAaAAB2AbBFAAC4AbDXAABkAbHDAbGTAAAsAAA2AAH4AbSTAbLJAACGAbRDAbOFAACIAbQXAABkAADEAAAAAbaDAbVXAABkAbZFAbYJAABaAAA2AADEAADCAADqAb8XAbfVAABkAb7LAbuJAbjTAAG-AbpDAbmFAAACAboBAAHAAAAGAbtFAbsBAABCAADCAAEMAb6TAb1BAbyDAAAsAb0FAABCAABaAb5FAb4DAAAaAAAAAAAGAAA2AADqAACOAfXNAcALAAAEAdsVAc1lAcEjAACKAcaBAcHFAAC4AcPJAcKDAAAkAcMTAACGAcOXAABkAAAaAcZhAcSPAACSAcUXAABkAcYDAcXTAAAsAAAqAABIAABQAcoTAcdJAACGAcnDAcgFAACIAciXAABkAcmPAclhAACSAABQAADAAAAAAcsPAcrhAACSAABQAcuXAABkAc0DAczFAcyJAABaAAAqAADAAAC-AdPBAc4FAAC4AdCJAc7DAAAkAc9TAACGAdBhAdAXAABkAAAaAACeAdOhAdNjAdGnAAGmAdMDAdJTAAAsAdLPAACCAAAqAAEuAACAAACeAdrjAdSnAAGmAdeJAdVTAACGAddFAdYDAABaAdcPAdbXAABkAAC6AAC-AAC8AdqDAdhXAABkAdlPAdkhAACCAACeAdpFAdoTAACIAAAqAAC8AAAAAACAAewlAevPAeOhAdxXAAB4Ad_TAd0JAAD8Ad6FAd3DAAEOAd5BAAGQAAAAAd-BAd9DAAAsAADmAAG4AeHBAeCFAAGQAeGDAeFJAAG2AABgAAAaAeNDAeMFAeLJAABaAABgAAG4AAFiAeujAeRXAABwAefBAeUFAAGqAeaJAeXDAAFWAeZTAAG0AAAaAeeDAedTAAAsAABgAADmAenTAeiJAAG0AemDAelFAAG8AAG4AAAAAetDAesFAerJAABaAABgAAG4AAFiAABQAAFkAfWhAe3BAe2PAe1jAACCAACAAAFkAfJDAfCFAe7JAABaAfBTAfAPAe_jAACCAACAAAFkAABgAfIXAfHjAfGPAACCAAFkAACAAAG4AfVJAfUTAfNXAAAuAfTFAfSPAfRjAACCAACAAAFkAAG4AAFiAAAAAACeAg3XAgKjAfbnAABoAfdlAABwAgJLAfyFAfhVAABkAfxhAfkBAABCAfsJAfnDAAACAfpPAACCAfrTAAG-AAC-AfwTAfvDAAAaAAAAAABsAAE-Af6TAf1JAAG-Af5BAf4DAAAsAABaAAAGAgEDAf_JAf-BAAHAAAAGAgDPAgCVAABkAABsAAAqAgIPAgHVAABkAAF8AAF0AAAQAg2nAgNVAABkAgxLAggJAgRTAAAeAgXDAgUFAAACAgWBAAEWAAAGAgfhAgaPAAB2AgeBAgdFAABCAAF0AAC-AABQAgwhAgjPAAB2AgvTAgqBAgnDAAAsAgpFAABCAABaAguDAgtFAAAaAAAGAAAAAAAqAABQAg1PAg0hAAB2AABQAAFkAAGoAjTPAiIjAhbVAg8nAAGmAg-lAACKAhaLAhNBAhGDAhDJAAAcAhFTAAAsAAAuAhIFAAC4AhMJAhLTAABgAAAaAABaAhVDAhUFAhRJAAACAhTTAACIAAAuAAAGAhZJAhYTAABgAAF4AAAAAAAQAiHLAhwFAhrnAhkDAhhJAAACAhjTAAGAAAAuAhmBAABSAhqTAhpJAAHCAAAAAAF4AhvlAhuhAACCAAE-AAAWAh8TAh7BAh0DAAAsAh6JAh3hAACCAh5nAAHCAAE-AABaAAAGAiGDAiFBAiEJAiBhAACCAiDnAAHIAAE-AAAuAAAGAAAaAAEsAiylAixhAigFAiNVAACSAiXTAiQDAAEOAiSBAAGQAiWJAiVLAAEeAAEsAAAAAiZBAAGQAifDAieJAidLAAACAAEsAAAuAAF4AiwBAijVAACSAivLAiqJAinDAAEoAipTAAEeAAAaAiuDAitTAAAsAAAuAABaAAEsAAAGAABQAjSnAjRVAjGFAi3BAAC4Ai_DAi6TAACIAi-LAi9JAAACAAAuAACAAjFLAjEJAjDTAABgAAF4AAAAAACAAjQLAjLJAjKhAAGkAABQAjPDAjOhAAGkAABQAABaAACAAAHkAAE2AABYAnANAklLAjYnAACiAkkjAkNXAjclAACUAjoZAjfVAAEsAjhPAACcAjlFAjkhAACaAACSAjnhAACaAACSAkMhAj7BAjsFAABCAj0DAjvJAAC0AjxPAACCAjzTAAAsAAAqAj6JAj3TAAAuAj5PAACCAAEUAAFwAkLFAkEDAj_JAABaAkBTAAAaAkDPAACCAAAqAkKJAkHTAAAuAkJPAACCAAC-AAAAAAFaAAA6AkbPAkUlAkRhAACCAkTZAAFEAAA6AkaVAkXhAACCAkZZAABWAAA6AAAWAkjhAkiZAkfVAAFCAkhlAABuAAAWAAB0AAB2AACEAm_lAl8VAl5nAkqjAACKAlEPAkthAACSAk7BAkwFAAFOAk4JAkzTAABmAk1DAAGCAk3XAAAWAAAaAk6ZAABWAABQAlBJAk-TAABmAlAZAABWAABQAlDZAABWAABQAlgJAlRBAlIDAAGCAlKFAAFOAlMTAABmAlQZAlPXAAAWAAAaAAEUAlTTAABmAlbZAlWhAABuAlaFAlZDAABaAADCAAFaAlfFAleDAABaAAC-AAFaAlsFAljBAAFOAlnTAlmDAAFQAAAAAlrZAlqhAABuAAA2AAAqAl2ZAlvhAABuAl1DAl0BAlzTAAAsAAA2AAFaAAFwAl4XAAAWAAB0Al7jAACKAACEAm-XAmjZAmGnAmBPAAHQAmDhAABuAmFjAABoAADqAmijAmVBAmODAmLJAAC0AmNTAAAsAABgAmQFAABCAmUTAmTJAAAuAAFwAAFuAmdDAmcFAmZJAABaAmbTAAAaAABgAAFaAmhTAmgJAAAuAAAAAAFiAACEAm9PAmqnAmnhAAB2AmpjAABoAABQAmwBAmvhAmujAACCAACEAAA6Am8FAm3DAm0JAABaAm2TAAAaAABgAm7JAm6TAAAuAAFiAAAAAAFaAAFkAAH2AAB6AADoA7jfAuONAnFLAAAEAqbHAnIbAACyAoSjAnLlAAD0AntZAnOhAAHqAnmPAnRXAAByAnhTAnaFAnVDAAESAnXnAAGoAnZVAABWAAAWAncJAADcAneVAABWAngnAAGoAAAWAnjnAAGoAnlVAABWAAAWAnonAAGoAnsVAnrXAABkAAB2AACSAoJVAoIPAnxhAADuAoDTAn0JAACGAn8DAn3FAACIAn5XAABkAn7BAADwAABCAn-XAABkAoCFAoBBAAAGAAEIAADyAoFXAABkAoHnAAGoAADKAABEAoRhAoQPAoNXAACOAoPnAAGoAAAWAABEAAD6ApKZAo_PAoWXAAByAosTAoZVAABWAorlAochAABuAokFAofDAAESAohJAADcAojBAAAGAAAcAomJAADcAoqBAopDAADgAADmAABCAACKAo-nAovhAAA6AoxVAABWAo9JAo4BAo1DAAAAAo3FAAAGAAAaAo8DAo7FAABaAABCAAAsAABgAABoApJhApClAABuApEnAAA6ApIVApHXAABkAABoAACKAACCApyVApfTApOXAABkApenApRJAABmApZFApUDAACIApYhApXPAAGkAABEAABQApdPApchAAGkAABQAABEAABoApxhApiXAABkApoFApnPApmnAAGkAABoAABEApwBApvDApuPAptnAAGkAABoAABEAAAaAABCAABQAqalAqZPAqYhAqHTAp4XAAB4AqAFAp7DAAEOAp9JAAD8Ap_BAAAGAAAcAqCJAAD8AqGBAqFDAAEQAADmAABCAqJXAAB4AqRFAqMBAAAGAqQDAqPJAABaAABgAAAsAqXDAqWBAqVJAAAAAABgAABCAAAaAABQAABEAACKAuNVAqeXAABkAs0lArRhAqiZAABuAq4TAqlJAACGAqvFAqoDAACIAquBAqrbAACqAqtPAACSAABEAAAAAqxPAACSAq3bAq2BAq1DAACuAACwAABCAABEArEBArBbAq8FAACqArADAq_JAACsAAAIAAAaArDPAACSAABEArGPAACSArQbArPDArKjAADsArOFArNJAABaAAAIAABCAAAsAABEAsFFArsTArVDAACIArjnArYJAABmAriBArbbAACqArdjAABSArhPArgZAABWAABQAACCAAAAArrjArmbAADsArqPArpZAABWAADKAAB2AABoAr2BArvbAACqArxjAAGqAr1PAr0ZAABWAABQAACCAr8PAr7DAr6JAABaAAAIAAAsAsEjAr_bAADsAsDDAsCJAABaAAAIAAAsAACCAsVJAsITAACGAsUBAsTDAsMbAACsAsOjAAFWAsSPAsRZAABWAABQAACCAAAaAABCAspPAsoDAsfjAsabAADsAseBAsdTAAECAAAIAABCAsnBAsiZAABWAsmbAslTAACuAAAIAABQAABCAACwAszjAsyDAstbAADsAsxBAswTAAECAAAIAABCAACwAACCAuMnAtdJAs4TAABmAtKhAs7ZAAA6AtFBAtCbAs_FAACqAtBDAACsAAAaAtEPAAGkAABEAtJDAtIFAABaAABCAAAsAtWBAtRbAtOFAACqAtQDAACsAAAaAtVPAtUZAABWAACeAAEyAtcPAtbDAtaFAABaAABCAAAsAAEyAt1hAtgZAAA6AtsFAtrTAtkDAACIAtqBAtnbAACqAtpPAAGkAABEAAAAAAAIAt0DAtvPAAGkAtzbAtyjAACEAACAAABEAACwAuLPAuCFAuBTAt6DAACIAuABAt9bAACqAt_ZAABWAACeAAAAAAAIAuKDAuJjAuGbAACEAuIZAABWAACeAACAAACwAAEyAAFUAABAA2QXAuRVAABkAzBlAwyLAulHAuWbAAB6AueZAuZhAABuAubPAAByAudjAACAAACCAugjAACAAukPAujhAAB4AABQAABEAvlPAuoZAAByAvCJAurTAAAmAu3FAu0BAuvbAACqAuxjAAGqAuzhAAB4AABQAu2DAAACAAAsAvBBAvADAu7jAAEKAu9hAAB4Au_bAAEYAABQAAAKAAAGAvQFAvLBAvGbAACqAvIhAAB4AvKjAAGqAABQAvPDAvOTAAAaAAAIAAAAAvkDAvThAAB4AvbjAvWbAADsAvaBAvZTAAE8AAAIAAAGAvjnAviBAvhTAvgbAAE6AABQAAAIAAAGAAGoAABaAwJTAvoJAAAmAv4hAvrZAABuAv3bAvyBAvvFAACqAvxDAAE6AABaAv2FAv1DAAAaAAAAAAAGAABEAwIjAwBBAv8bAADsAv-FAAGqAwADAAE8AABaAwHFAwEbAADsAwGDAAAaAAAAAAAGAACCAwfhAwMZAABuAwebAwVFAwQBAACqAwUDAwTJAAACAAAIAAAsAwdDAwYjAADsAwcBAwbJAAEYAAAIAAAGAAAKAABEAwxjAwoFAwjBAAGqAwnDAwmJAAACAAAIAAAsAwwDAwrbAADsAwvBAwuJAAEKAAAIAAAGAAAKAACCAx0PAw1ZAAByAxXFAw-BAw5bAACqAw7jAAGqAw9hAAB4AABQAxWHAxLTAxCDAAAaAxKJAxFbAAAwAxHhAAB4AxJjAAGMAABQAAAcAxVDAxUJAxPbAAC2AxRhAAB4AxTjAAFqAABQAABgAAAsAABAAxzHAxsTAxhJAxcbAAAwAxejAAGMAxghAAB4AABQAxrBAxqDAxljAAE8AxnhAAB4AxpbAAE6AABQAABaAAGKAxyDAxxBAxwJAAAAAABgAAGKAAFYAABAAzAHAyfbAx4jAADsAyKFAx7BAACqAyBJAx-TAAAwAyADAAC2AAAsAyJhAyEZAABuAyIDAyHTAAAaAABgAAAcAACCAyehAydnAyOZAAA6AyWJAyRTAAAwAyVBAyUDAAAAAAFYAAGKAycDAybBAyaTAAE6AABgAAGKAABaAAA4AACCAy_ZAyihAABuAy-jAyxFAymBAAGqAysDAypJAAFqAyrTAAAaAABgAywJAyvTAAGMAAAsAAAcAy9BAy4DAy1JAAAAAy3TAAE8AABgAy8TAy7JAAGMAABaAAFYAAGKAACCAABEAABAA01nAz-LAz1PAzGZAAByAzgJAzJTAAAeAzXBAzQFAzNbAACqAzPjAABSAACKAzWjAzTDAAHIAzVHAAB-AAAKAACKAzfDAzaFAAACAzejAzdHAAB-AAAGAACKAAAsAz0jAzrFAzkBAABSAzmHAAB-AzqDAzpTAAAaAAAIAAAAAztHAAB-AzzDAzwbAACEAzyhAAB2AAD6AABaAACKAz5bAz4jAACEAACKAz9hAz8ZAAA6AABEAACSA0YPA0BZAAByA0XjA0IFA0FbAACEA0HhAAB2AAD6A0WHA0PJA0MbAACEA0OhAAB2AAD6A0VDA0SbAACEA0UhAAB2AAD6AABaAABAAACKA00hA0jBA0gbA0dFAACqA0fjAACEAACKA0iZAAA6AABEA0zHA0mZAAA6A0ybA0vJA0qTAAAwA0uDA0tFAAC2AAGKAAAsA0xjAACEAACKAABEAABAAACSA2PHA2OLA1fJA06bAAB8A1OPA09ZAAByA1FFA1ADAAACA1CBAABcA1ETAAG-AAAsA1NjA1ITAAG-A1MBA1LDAAAAAAF8AAF6AACKA1ehA1XFA1SDAAACA1UBAABcA1WTAAG-AAAsA1dBA1aDAAAAA1cTAAG-AAF8AAF6AACSA15BA1iFAABcA14TA1vPA1mZAAByA1obAAB8A1uhA1tDA1sjAADCAACKAABaAAD6A1xbAAB8A13hA12ZA11jAACkAACKAABEAACSAABsA2NDA2EPA19ZAAByA2DjA2CFA2BTAAAaAABsAAF6AACKA2MhA2LjA2IZAACkA2KbAAB8AABEAACKAACSAAGIAAAQAAAUA7iHA4rLA2UbAAB8A3WjA2XnAAB-A2ZlAACAA3VVA22PA2pTA2iDA2fZAABWA2hhAADqAADKA2kJAABgA2oBA2nFAABcAABaAAC0A2xDA2wJA2tFAAACA2vBAAAAAABCAAAuA21BA20FAABcAAAaAAAsA3IBA2_TA26DAAFiA2-ZA29hAACkAAB2AABEA3HhA3CFAABcA3GDA3FJAAAAAAAuAAAaAAB2A3UFA3PDA3MJAAACA3OTAACIAAAuA3TJA3STAABgAAAsAAC0AABCAAAWA4qnA4BhA3aZAAA6A3uFA3lDA3eJAAACA3kTA3hVAACIA3jPAAHGAABEAAAuA3nBAABcA3tPA3sJA3rTAAHEAAAsAAC0AABEA4ABA3_PA32JA3zTAAHEA31DAAAAAAAaA34VAAGkA3-DA39TA38lAADGAACKAAAuAABaAABEAABCA4ZFA4ODA4FJAAACA4NTA4IVAACIA4MPA4LZAAESAABQAACCAAAuA4QBAABcA4YPA4XTA4WJA4VZAABiAABQAAC0AAAsAACCA4pBA4oPA4nZA4iTA4fDAAFyA4hJAABiAABaA4mDA4lJAAAAAAAuAAAaAABQAACCAABCAABoA6rlA5sFA5LbA4wBAACqA44DA4zJAAC2A43TA42VAACIAAEsAAAuA46jAADsA5KVA5DhA4-ZAABuA5CJA5BTAAA-AAAsAAC0A5JPA5IJA5HTAAA-AAAsAAC0AACCAAEsA5ThA5OZAABuA5SVA5RPAACSAABEAAEsA5ljA5WBAAGqA5eDA5dVA5aTAACIA5cJAAFqAAAuAAEsA5kJA5jTA5iVAACQAAEsAAAsAAC0A5rPA5qVA5pZAABWAABQAAEsAACCA6qVA6DhA5wZAABuA5yPAACSA6CBA6BbA58TA53jAADsA55DAACuA57JAAA-AABaA6ADA5_JAAAAAAAuAAAaAABEAABCA6TjA6GbAADsA6SBA6NDA6KJAAAAA6MTAAECAAAuA6RTA6QJAACQAABaAAAaAABCA6pPA6oBA6fDA6YZAABWA6ebA6bJAAAAA6dTAACuAAAuAABQA6nTA6iZAABWA6mbA6lJAAA-AABaAABQAAAaAABCAACCAAEsA7hVA7gnA7FFA66bA6xBAACqA63DA60TAACIA62JAAC2AAAuA65jAACEAACUA7AhA69ZAAA6A6_PAAGkAABEA7EPA7DZAABWAACWAACMA7fjA7OhA7JZAAA6A7LPAAGkA7NbAACEAABEA7WJA7RbAACEA7VPA7UZAABWAACWAACMA7eDA7dPA7abAACEA7cZAABWAACWAACMAABaAACUAAAQAAEsAAAYBGblBCQbA-bHA7oLAAB8A9cVA8ZnA7sNAAFGA8QPA7vhAACSA7xXAAAWA8BTA76BA71DAACuA73JAAA-A75FAAEaAABaA78JAAA-A8ADA7_FAAFQAABCAAC0A8JBA8EFAAEaA8IDA8HJAAAAAAAuAAAaA8PDA8MZAABWA8OjAADsAADMAAAsA8SXAAAWA8YZA8VhAABuA8XjAADsAACCAAB0A8bjAADsA9bXA8-BA8fFAAHYA8xDA8iTAACuA8kNAAHiA8shA8nPAACSA8pJAAAAA8rZAABuAADcA8wPA8vZAABWAAA6AACCA83PA80ZAABWA82hAACSAAA6A89TA86JAAA-A88NAAHiAABaAAGAA9EPA9BZAABWA9DhAACSAAA6A9aFA9ZhA9QDA9JJAABKA9LNAAHiA9NTAAAaA9PZAABuAADcA9YTA9TJAAA-A9VNAAHiA9XZAABuAAH6AAAsAACCAABSAABoA9-NA9fnAAFGA9hjAADsA99XA9wBA9lFAAAGA9rDA9oTAAF4A9qJAAAAAABgA9vTA9uJAAAuAAGYAAGAA98FA93DA90JAABaA92TAAAaAABgA97JA96TAAAuAAAsAAAcAABSAABoA-QZA-BjAADsA-PnA-EhAABuA-KBA-JXA-IPAAHQAACCAAEsA-OXA-NPAAHQAACCAAEsAAA4A-aPA-TjAADsA-ZXA-YnA-XhAAB2AAH8AAA4AAEsAAA8BBZNA_inA-fLAAAQA_hVA_GPA-jhAACSA-1TA-mJAABmA-uBA-pFAAEaA-rDAACuA-tXAAAWAACwA-wXAAAWA-0DA-zFAAFQAABCAAAAA-3XAAAWA-_FA-6BAAEaA--DA-9JAABaAAAIAAAsA_FDA_CjAADsA_EZAABWAADMAAAaA_YTA_JJAABmA_PFA_MDAAFQA_OBAAEaAAAAA_VZA_ShAABuA_UjAADsAACCA_XXAAAWAAB0A_aXAAAWA_gZA_dhAABuA_fjAADsAACCAAB0AABAA_kjAADsBBYXBAjBBACLA_tPA_qZAACcA_shAACMAAA6A_7TA_wDAAHgA_yVAAEsA_6hA_1FAAHcA_3JAAAuA_5ZAABuAAHeAACCA_9FAAHcBABDBAAJAAEYAAAIAAGABAiVBAVhBAGFAAHYBAQTBAJDAACuBALPAACSBANJAAAuBAPZAABuAAHeBAUDBATJAAHaAAAIAAGABAdTBAYDAACuBAcPBAbZAABWAAA6AACCBAhPBAgZAABWAAA6AACCAABABA9TBAmJAAAuBA2hBAvLBAqPAACMBAuFBAtDAAAaAAAAAABSBA1VBA0FBAzDAAAaAAAAAABSAABABA8PBA7DBA6FAAAaAABSAAAAAACCBBXDBBOhBBHLBBCPAACMBBGFBBFJAABaAAAIAABSBBNVBBMFBBLJAABaAAAIAABSAABABBWPBBVZBBSLAACcBBUVAABWAABAAAA6AACCAAAsAABoBCPXBCIPBBjhBBeVAACSBBgnAAB2BBijAADsAAGoBCFnBBmVAAAWBCELBB1JBBqTAAAeBBwBBBtDAAEYBBvFAAEaAAAKBB0DBBzFAADUAAAGAAAsBB9FBB4BAAEaBB8DBB7TAAAaAAAIAAAABCDDBCAZAAHQBCCjAADsAAHsAABaAABABCHjAADsAAGoBCOZBCLhAABuBCNjAADsAACCAAD4AAAYBGaXBD1nBC0NBCVLAAAQBCXVAAAWBCzHBCajAAE2BCgZBCdhAABuBCfPAAHQAACCBCyPBClTBCkhAAB2AABQBCtBBCoFAAAGBCsDBCrJAAAAAABgAAGUBCxDBCwhAAB2AABQAAAsAABEAABABDiPBC3VAAAWBDhLBDOJBC7TAAAeBDDFBC-DAADUBDCHBDBBAAC8AAAsAADoBDNHBDGjAAB-BDIZAAHQBDMBBDLDAAAAAAGUAAFaAADoBDgHBDRhAAB2BDTjAAB-BDbBBDaTBDXDAAC6BDZFAAC8AABaAAHwBDfDBDeZAAHQAABQAAFKAADoAAHuBD0ZBDzHBDwLBDnjAAB-BDtTBDqJAAAeBDshAABuAACCBDvhAABuAACCBDyVAAAWAAHuAADoAABEBFnNBFmjBEtHBD6VAAHkBEKBBD9LAACABEDDBEAJAAAABECTAAF4AABgBEFFAAAGBEJTBEIJAAAuAAGWAAGUBEcPBENhAACOBEPLAACABEXDBEWFBETJAABaBEVTAAAaAABgAAFaBEbJBEaTAAAuAAAsAAAcBEsZBErFBEgLAACABEmDBEjJAABaBElTAAAaAABgBEqJBEpTAAAuAAAsAAAcAAFaAABEBFRFBE8LBExBAAHSBE3JBE0TAAAuBE2DAABaAAAsBE7TBE6DAAAaAAAAAAAIBFQVBE_BAAEGBFFTBFCDAAAaBFEJAAAuAAAABFLZBFKDBFJJAABaAAAIAAAsBFPDBFOJAABaAAAIAAAsAABABFhDBFgBBFZLBFWJAAEKBFYTAAHUAAAIBFfVBFcJAAHWBFeTAAECAAAIAABAAAFaBFlTBFkJAAAuAAFwAAGUAACEBGZHBGYjBFrLAACABGXVBGEBBF9TBFwDAAECBF2PBFzhAACSBF1ZAABWAAA6BF8ZBF5FAAEGBF7JAACQAABaAABEBF_FAAEGBGDDBGCJAAAAAAHwAAGUBGWFBGLJBGIDAAHyBGKTAACQAAAsBGRZBGQDBGPTAAAaAAHwAAFKBGVDBGUTAAAaAAHwAAFKAAFaAAHuAACEAADoAABqBMbNBKaXBI_VBGgLAAEsBIEHBGjbAAHiBHXhBGqPBGnnAAB2BGpjAACOAACEBHCFBG3TBGuDAAAaBGynBGxZAACoAABEBG2jBG1ZAAHmAABEAACEBG5BAAAGBHBZBG8jAAHmBHADBG_JAABaAADaAAAsAABEBHWBBHNTBHGJAAAuBHMZBHJnAACoBHLDAAF4AAEuAABEBHVDBHUZBHRjAAHmBHTJAAAAAADaAABEAAGUAAFaBIDZBHwFBHlTBHcDAAAaBHePAABWBHkjBHhBAAAGBHjJAAAuAAEoAACCBHnPAABWBHvjBHqBAAAGBHuDBHtJAABaAAEeAAAsAACCBHyPAABWBICBBH9TBH2JAAAuBH8jBH5DAAF4BH7nAAGoAAEuAACCBIBDBIAJAAAAAAEeAAEOAAFaAACmBIcPBILnBIIhAAB2BIKZAABWAACmBIbbBIUBBIPZAABWBIThBISjAABMAACAAAA6BIajBIXZAABWBIZhAABMAAA6AACAAAB6BI-hBI9bBIsFBIhBAAHYBInJBIkTAAAuBImDAABaAAAsBIrDBIqTAAAaAAAIAAAABI8jBIvZAABQBI7BBI2JBIzTAAAuBI1DAAHaAAEUBI6DBI5TAACuAAAIAAHeAABOAACAAAB6AAEyBKZbBJ4HBJDnAAFGBJdFBJGBAAAGBJYhBJXjBJKPAACOBJMLAAB8BJSDBJPJAABaBJRTAAAaAABgBJWJBJVTAAAuAAAsAAAcAACKBJcZBJbPAABYAACSAAA6BJ3BBJmDBJhTAAF4BJjJAAAABJlLAAB8AABgBJ2TBJvZBJqPAABYBJujBJthAABQAACSAACKBJ1hBJyJAAAuBJ0LAAB8AAEuAAA6AAF8AAF6BKYLBJ7nAACiBKLFBJ-BAAHcBKETBKBJAAAuBKDDAAAaAAAABKKjBKJDBKIJAABaAAAIAAAsAACKBKXBBKSDBKPJAAEYBKRTAAHgAAAIBKWTBKVJAAAuAAGiAAF8AAF6AABAAAF2BMajBMZbBLonBKfHAAFGBLJFBKiBAABSBK2hBKlZAABQBKtDBKoJAABaBKsTBKrPAAHGAAB0AAAIBK1JBKyVBKxPAABMAAB0BK0LAACiAABAAAAABK4LAACiBLIPBLBJBLAVBK9TAABmBK_DAABaAAAsAABABLHTBLGVBLFDAAFQAAAAAABAAAAIAAB4BLjPBLgVBLNhAABMBLVTBLQJAABmBLUBBLTDAACuAACwAABCBLfDBLeJBLdBBLaLAACiBLcZAABWAACmAABCAAAIAAAaBLiLAACiAABABLnhBLmZAABQAAB0AAB4BMMhBLxLBLwVBLtPAABMBLvZAABQAAB0AAAWBMLVBL6TBL1PAABMBL5HBL4ZAABQAAB0AAFUBMKJBMDFBL-DAABaBMCBBMBHAAAGAAFUAAAsBMJBBMGPAABMBMIZAABQAAB0AABCAAAmAAAWBMYPBMTLBMSZBMRVAABWAAAWAAA6BMXVBMWZAABWAAA6AAAWAAB2AABqAABwBOPHBOOLBMfbAAB8BNXjBMqhBMnPBMknAAB-BMmVAADqAAF2BMpZAACkAABEBMwPBMvZBMuVAABWAAF2AACmBNWZBNVXBNGFBM9JBM8VBM3DAADmBM5BAAG4BM7TAABgAAAsAACSBNFTBNEVBNBBAAG4BNDDAAAaAAFKAACSAAD8BNUBBNPTBNOVBNLJAABgBNNDAAFiAABaAACSBNTDBNSJAAAAAAD8AAEOAAFaAABqAABEBONXBNyTBNxVBNwnBNdJAAAeBNjPBNgZAABWBNihAAB2AABQBNrBBNmDAAFiBNqZBNpFAAG4AABaAABEBNvDBNuFAAAaAAFaAAFKAACEAACKBOMJBOHFBOGVBN_ZBN-nBN5PAABWBN7DAADUBN9BAAG4AAAsAACEBOFhBOCDAADmBOEBAAG4AAAsAABQAACKBOLBBOKDAAAAAAGUAAFaAAG0AABqAACgBOjjBOiVBObPBOabBOVhAABMBOZXBOYZAABWAACmAAAYAADoBOhhBOgbBOfZAABQAAD4AADoAAEAAAAOAAD0B2IRBhnfBWwlBQxNBO-HBOrjAAD0BOtVAAAOBO1PBOwhAAEABOybAADoBO0ZAAD4AABQBO3bAADoBO9hBO6XAAAYBO8ZAACmAABWAABMBPALAACgBQwbBP5jBPEXAABqBPgTBPHJAAG0BPNFBPKBAAFaBPMDAAGUAAAABPPVAACKBPXZBPShAABQBPWDBPVBAAAsAAG4AADmBPZnAACEBPfPBPeDBPdBAAAsAAG4AADUAABWBPiVAACKBPknAACEBP4JBPzPBPsBBPpDAAFKBPrFAAFaAAAaBPyDBPvZAABEBPxFAABaAAG4AAFiBP3ZBP2hAABQAAB2AABWAAAeBQnhBQiPBP9ZAABEBP_XAABqBQPFBQCBAAFaBQITBQFDAAEOBQHJAAD8AAAABQKVAACSBQOJBQNDAABaAAFiAABgBQZJBQSTAAD8BQUVAACSBQYBBQXDAAFKAAAaAAG4BQbVAACSBQhDBQgBBQfTAAAsAABgAAG4AADmBQkZAACmBQmVAAF2AABWBQrPBQqZAABEAACkBQvnBQuVAAF2AADqAAB-AAB8BSzXBQ0jAABwBQ2bAABqBRonBRFhBQ6PAAB2BRALBQ9VAAAWBQ_ZAAA6AABWBRCZAAA6BREVAAAWAABWBRhLBRIVAAAWBRaTBRLJAAAmBRTFBROBAABCBRSPBRRZAAB0AABQAABMBRZDBRWBAAAsBRYHAAFUAAAGAABaBRgPBRdHAAFUBRfZAAB0AABQAABMBRjVAAAWBRnPBRmZAAB0AABQAABMBSyHBSJFBRwPBRthAAB4BRvZAAB0AABQBR0VBRzLAABAAACiBSIhBSBTBR4DAAAaBR6JAAAIBR8BAABCBSALBR_ZAACmAABWAACiBSHJBSEBAABCBSGDAACwAACuAABmAABMBSxBBSehBSdLBSOPAAB4BSWJBSRTAAAIBSTVAABABSVDAAAAAAFQBSYVAABABScTBSbDAAAsAABaAABmAACiBSwZBSpDBSiJAAAABSmVBSlLAABAAACiBSoPAAB0AABMBSvJBSsTAAAIBSuPAAB0AAHGAABaAABQAABSAAFGBUPVBS2bAAF2BTYHBS5LAABABTXnBTIFBS9BAAF6BTDDBTATAAF8BTCJAAGiAAAuBTHJBTGTAAAIAAHgAAEYBTWBBTRTBTMjAACKBTODAAAsBTQJAAAIAABaBTVJBTUDAAAAAAAaAAAuAAHcAACiBUOnBT1FBTcBAAF6BTuDBTfTAAF8BTnZBTihAAA6BTmJBTlLAAEuAAB8AAAuBTtPBTqjAACKBTshAACSAABQAABYBT0TBTzJBTyLAABgAAB8AAAAAAF4BUNBBT8hBT5ZAAA6BT7PAACSAABYBT-jAACKBUMPBULLBUGDBUDJAAAcBUFTAAAsAAAuBUKJBUJTAABgAAAaAABaAAB8AACOAAAGAAFGBWvLBVMHBU1PBUUhAAEyBUWbAAB6BUoFBUZjAACABUnZBUcBAABOBUiJBUfDAAHeBUhTAAAIAACuBUmTBUlDAAEUAAHaAAAuAABQBU0BBUvJBUsDAAAABUuTAAAIAAAaBUzTBUyDAAAsAABaAAAuAAHYBVHnBU4bAAB6BVABBU7jAACABU_ZBU-hAAA6AABMAABWBVGZBVDhAAA6BVFjAACAAABMAABWBVLhBVKZAACmAABWAAB2BWubBV7hBVQZAACmBVkFBVjPBVUBAAFaBVaTBVXDAAEOBVZJAAEeAAAABViJBVdjAACCBVhDBVgnAAEuAAGoAAF4AAAuAABWBVwTBVvPBVojAACCBVuBBVrDAAAsBVtJAAEeAABaAAAGAABWBV6DBV5PBV0jAACCBV4BBV3JAAEoAAAuAAAGAABWAAAaBWpPBWSFBV_BAAFaBWJTBWCDAAGUBWEZAABEBWIjBWHJAADaAAAAAAHmBWRJBWMZAABEBWQnBWPDAAEuAAF4AACoAAAuBWeTBWdBBWWZAABEBWcjBWZDAAAsBWbJAADaAABaAAHmAAAGBWoDBWlnBWijAACEBWkZAABEAAHmBWnZAABEAACoAAAaBWtnBWsjAACEAACOAAB2AAHiAAEsBa8bBWzXAABqBZZnBXoNBW3HAADoBW5jAACEBXnLBW8VAAHuBXQBBW_FAAFaBXLJBXGZBXDDAAFKBXFTAAHwAAAaBXIDAAFKBXKTAAHwAAAaBXPDBXOTAAAsAACQAAHyBXYTBXXFBXUDAAGUBXWJAAHwAAAAAAEGBXmDBXhPBXcZAABEBXgFBXfJAABaAACQAAEGBXlhBXkZAAA6AABWAACSAAECAACABXqjAACEBYkHBYBFBXyDBXvTAAGUBXxJAAFwAAAuBX0BAAFaBX8LBX3VAABABX7JBX6TAAAIAAECAAHWBYAJBX_TAAAIAAHUAAEKBYXLBYEVAABABYWBBYRTBYMZBYJDAAAsBYLJAAAIAABaBYODAAAsBYQJAAAIAABaBYVDBYUJAAAAAAAuAAAaAAEGBYjBBYeJBYbTAAAIBYdDAAAAAAAaBYiTBYhDAAAsAABaAAAuAAHSBZYVBZJBBY4PBYpZAABEBYrFAAFaBY3LBYyDBYvJAAAcBYxTAAAsAAAuBY2JBY1TAABgAAAaAABaAACABZIhBZHLBZADBY9JAAAcBY_TAAAsAAAuBZCFAAFaBZGJBZFTAABgAAAaAABaAACAAACOBZXLBZSDBZRFBZOTAAGUBZQJAAGWAAAuAAAGBZWJBZVTAABgAAF4AAAAAACAAAHkBabNBZuPBZdZAABEBZfHAADoBZjLBZiVAAHuAAAWBZtjBZoTBZnhAACCAABuBZsJBZrhAACCAABuAAAeAAB-BaaVBZxLAAHuBaFJBZ0HAADoBaEhBaDjBZ8BBZ5DAAFKBZ7ZAABQAAHQBZ-TAAHwBaCDBaBFAABaAAC8AAC6AAB-AAB2BaZTBaSFBaJHAADoBaRjBaQZBaNBAAFaBaPDAAGUAAAAAAHQAAB-BaYDBaVHAADoBaXBAAAsAAC8AADUAAAeAAAWBa7LBa6VBafHAABABa5jBa0ZBajPAABEBaxTBaqBBanDAAAsBaphAABQAAB2BawFBatDAAGUBavJAABgAAAAAAAGBazhAABQAAB2Ba4hBa3PAACCAAHQAABuAAE2AAAWAAAQBeyHBb1NBbAXAAAYBbIPBbDZAAD4BbHhBbGjAACCAADsAABuBbuhBbNnBbMjAAGoAADsBbtVBbQLAABABbgJBbZFBbUDAABaBbYZBbXjAAHsAADsAAHQBbfBBbcDAAAABbeTAAAIAAAaAAEaBbsTBbnBBbkDAAAsBbmFAAAGAADUBbrDBbqFAAAKAAEaAAEYAAAeAAAWBb0VBbznBbyjAAGoAADsAAB2AACSBdtnBdsjBb5XAABoBcvBBcWTBb9DAAAsBcHhBcAPAACCBcCZAAA6BcGLBcFVAABAAABWAACcBcPLBcKVAABABcMFAABSBcOJAAAIAABaBcVPBcSFAABSBcUJAAAIAABaAACMBcuJBcfhBcaPAACCBccDAAAABceFAABSAAAaBcnLBciVAABABckFAABSBcmDAAAAAAAaBctPBcqFAABSBcsDAAAAAAAaAACMAAAuBdRLBcyVAABABdAhBc5TBc2PAACCBc4ZAAA6AABWBc_DBc8PAACCBc-ZAAA6AABWAACuBdQFBdHTBdEDAAGABdGJAAAIAAHaBdPDBdOPBdNJBdMZAAHeAABuAAAuAACSAACuAAHYBdnPBdaTBdZFBdWDAAGABdYJAAAIAAEYAAHcBdmDBdlVBdehAACCBdkFBdjJBdiZAAHeAABuAAAuAAHcAAEsAAHgBdrZBdqhAAA6AACMAACcAADsBexLBdwVAABABeMPBd7TBd6XBd1ZAAB0Bd5hBd4jAACCAADsAABuAAAWBeLJBeGFBeBZBeAXAAB0AAAWBeFhBeEjAACCAADsAABuBeKDBeJBAAAAAAEaAAFQAABmBewhBefTBeeXBeXFBeSDAAAaBeWjBeVZAADMAABWAADsBedBBeaDAAAsBecJAAAIAABaAAEaAAAWBevJBeoBBenXBekDAAAABemFAABCAAFQAAAWBeuFBetDBesXAACwAAAWAACuAAEaAABmAACSAAAQBhmLBfzVBfSNBfBZBe4PAAA8BfAjBe7XAAEsBe9nAAA4Be_hAAH8AAB2AADsBfRjBfEnAAA4BfQhBfLBBfIXAAEsBfKPAACCAAHQBfNXAAEsBfPPAACCAAHQAABuAADsBfynBfxjBfWXAABoBfkBBfZFAABSBffDBfcJAAAcBfeTAAAsAAAuBfjJBfiTAABgAAAaAABaBfwFBfrDBfoTAAGABfqJAAGYAAAuBfvTBfuJAABgAAAAAAF4AAAGAADsAAFGBg3nBg2jBf3XAABoBgVBBgQPBf7FAABSBf9hAACCBgHDBgATAAAsBgGJBgFNBgEZAAH6AABuAAHiAAA-BgPJBgONBgNTBgMZAADcAABuAAAaAAHiAABKBgUZBgThAAA6AACSAABWBg1FBgkDBgfPBgaTAAGABgeJBgdNAABaAAHiAAA-BgjZBgihAAA6AACSAABWBg0TBgzNBgshBgpPAACCBgrZAAA6AABWBgyPBgxJBgwZAADcAABuAAAAAACSAAHiAACuAAHYAADsBhlNBhCPBhBXBg8ZAAB0BhAhBg_jAACCAADsAABuAAAWBhkhBhjXBhUTBhNBBhIDAAAsBhMZBhLjAADMAADsAABWBhTFBhQDAAAaBhSJAAAuAAAAAAEaBhcBBhbJBhYDAAC0BhaFAABCAAFQAAA-BhiDBhhJBhgFAABaAAEaAAA-AACuAAAWAACSAAFGAAB8Bu9NBm8XBhrHAAAYBkjLBiklBhvVAAEsBhxnAAAQBiNFBh0jAACUBiGhBh_JBh4DAABaBh6PAACMBh-bBh9ZAACWAABWAACEBiFbBiCPAACMBiEZAACWAABWAACEBiMZBiLPBiKbAABEAACEAAGkAAA6BiZbBiUhBiRPAACMBiTZAACWAABWBiYZBiXPAABEAAGkAAA6BijBBieDBidjAACUAACEBiiTBihJAAAuAAC2AACIAACqBjkFBinVAAEsBjPhBjAjBirPAACCBitBAABCBi3DBiwTAAAaBi2ZBizbAABQBi1JAABaAAA-AABWBi_ZBi6bAABQBi-JBi9TAAAuAACuAAAAAABWBjObBjDBAABCBjJDBjGTAAAaBjIJAABaAACQBjNJBjMTAAAuAAECAAAAAADsBjjZBjiPBjTBAABCBjVbAABEBjbTBjYDAAAaBjaJAAAuAAAABjhjBjgDBjfJAABaAAA-AACuAADsAACSAABuBkGbBj_hBjujBjpPAACCBjrVAAEsBjtZAABQAABWBj-BBj3DBjyJAAC0Bj0TAAAsBj2VAAEsAACQBj5VAAEsBj9TBj8JAAAuAAFqAACIAAGqBkFZBkCVAAEsBkEPAABEAACSAABuBkiBBkbDBkajBkLVAAEsBkThBkOPAACCBkQJAAC0BkSTAAAsAAA-BkZZBkWJAAC0BkYTAAAsAAA-AABuAADsBkhJBkeTAAAuBkgVAAEsAACIAAC2AACqBm7bBl6jBknnAABoBlRhBk6FBkrBAABCBktPAACCBkvZAABQBk1TBkyDAAAaBk0JAAAuAAAABk5DBk4JAABaAABiAAFyBlGDBlFBBk-PAACCBlATAAAsBlCJAAC0BlEZAABQAABiAABcBlQJBlJTAAAuBlPVBlMPAACCBlOZAABQAAESAACIAAACBl5ZBlmFBlVBAABCBlXPAABEBlhJBlgVBlbDAABaBldTAAAuBlflAACKAADGAAGkBllTBlkDAAAaAAAAAAHEBlwDBlvBBlqPAABEBlsJAAC0BluTAAAsAAHEAABcBl4JBlzTAAAuBl3VBl2PAABEAAHGAACIAAACAAA6Bm6nBm5lBl-VAAAWBmePBmNBBmCFAABCBmIDBmFJAAC0BmHTAAAsAABgBmMJBmLTAAAuAACIAAACBmXTBmQhAAB2BmWFBmTDAAAaBmVJAAAuAAAAAABcBmdDBmaZAABEBmchAAB2AACkAAFiBmsTBmlDBmiBAAAsBmkFAAAaAABcBmnJAAAuBmrFBmqBAABCAAAAAAACBm0DBmzJBmwBAAC0BmyFAABaAABcAABgBm4ZBm3hAADKAADqAABWAACAAAB-AAB8Bu8VBqNlBoanBnBHAAAUBnDLAAAQBnzJBnaBBnHDAAGIBnRPBnKhAACSBnMjAACKBnQZBnPbAABEAAB8AACkBnZZBnUjAACKBnWFAAF6BnYTAABsAAAaAAByBnyFBndTAABsBnnPBnmbBnhhAACSBnjZAABEBnljAACKAACkAAB8BnxZBnwbBnrhAAD6BntDAABaBnvjAACKAADCAAB8AAByAABcBoZbBoGPBn3hAACSBn_FBn6BAAF6Bn-DBn9TAAF8AAG-AAAABoFDBoEBBoDTAAAsAAG-AABcAAACBoYZBoRFBoKjAACKBoQTBoNBAAF6BoPDAAF8AAAAAAG-BoXDBoWBBoVTAAAsAAG-AABcAAACAAByAAB8BpSLBo5PBoehAACSBowBBohHAABABovZBokbAABEBooJBonjAACKAACEBouTBorDAAAsBotFAAGKAAC2AAAwAAA6Bo0bBozZAABEAAA6Bo4FBo3jAACKAACEAACqBpRZBo8jAACKBpMFBo_HAABABpHJBpCDAABaBpGbBpFhAAD6AAB2AACEBpLbBpKhAAD6AAB2AACEBpQbBpPhAAD6AAB2AACEAAByBpcPBpZbBpWhAACSBpYZAABEAAA6BpbjAACKAACEBqMZBpzJBpgjAACKBpqFBppHBpkDAABaBpobBpnhAAD6AAB2AACEAAB-BpyBBpxHBpuDAAAABpwTAAAIAAAaAAB-AABSBqLTBp-BBp3DAAAsBp9FBp6jAACKBp8HAAAGAAB-AAACBqGFBqBjAACKBqFDBqEHAAAKAAB-AAHIBqKbBqJjAACKAABSAACqAAAeAAByBsdLBrcPBqRHAABABqzbBqUZAABEBqyhBqXjAACCBqlFBqaBAAGKBqgDBqdTAAFYBqfJAABaAAGMBqkJBqjTAABgAAE8AAAABqxBBqsDBqpJAAAcBqrTAAAsAAGMBqwJBqvTAABgAAAaAAFqAAGqAABuBrbjBrKFBq3hAACCBq5nAAA4BrJZBrCJBq9DAABaBq_BAAGKBrBTAABgAAE6BrITBrFBAAGKBrHDAAFYAAAAAAAwAAA6BraBBrVJBrOhAACCBrUZBrRDAAAcBrTTAABgAAAaAABuBrZTBrYDAAAsAAC2AAAwAACqAADsBscZBr7FBrgHAABABroTBrjDAAFYBrlBAAGKBrnJAABgAAAABr0JBrrBAAGKBrtDAABaBrzjBryhBrxbAABQAAE6AAB4AAE8Br6bBr5jBr4hAABQAAB4AAGMAAAwBsVBBr-HAABABsKTBsBDAAAsBsDJAABgBsJbBsIhBsHjAABQAAFqAAB4AAC2BsUDBsNJAAAcBsTbBsShBsRjAABQAAGMAAB4AAAwAAAaBsbbBsajBsZhAABQAAB4AAGqAACqAAByBurHBtsPBtJTBs0hBsjjAACCBstFBsmDAAAKBssbBspBAAAGBsrJAAAIAAEKAADsBszBBswDAAAsBsyJAAAIAAACAAGqBtIZBs3bAABEBtBFBs6DAAAKBtAjBs9BAAAGBs_JAAAIAAEYAADsBtHBBtEDAAAsBtGJAAAIAAACAACqAABuBtrJBtchBtNjAACCBtVBBtQFAAAGBtUbBtTDAAAAAAAaAADsBtbbBtaFBtZDAABaAAE8AAGqAADsBtqZBtfbAABEBtlBBtiFAAAGBtkDAAAAAAAaBtpFBtoDAABaAAE6AACqAABuAAAmBuqZBuRJBuEFBtxDAABaBuDhBt8jBt1nAAGoBt3BAAAGBt5TAAAIBt7bAABQAAE6BuCbBt_BAAAGBuBTAAAIAAE8AADsAAB4BuKBBuHDAAAABuJTAAAIAAAaBuQbBuPhBuOjAABQAAGqAAB4AACqBupTBueFBuVBAAAGBuXDAAAKBudjBuchBubbAABQAAEYAAB4AAEKBuiBBuhDAAAsAAACBuobBunjBumhAABQAAB4AAGqAACqAAAmAAByBu7bBu0ZBuzjBuwPAABEBuyhAABQAAB4AACABu6hBu5PBu4jAACCAACAAAByAABuAAB6AABkB2HLByyHBvBVAABAByxXBwclBvFnAAFUBv1JBvehBvJPAAEyBvTFBvMDAACwBvOjAACABvSbBvRZAACeAABWAACEBvVTAAAIBvdDBvYBAAAABvcbBvbZAACeAABWAACqAACIBv0ZBvpFBviDAACwBvoPBvlbAABEBvnjAACAAACEAAGkBvrTAAAIBvzDBvuBAAAABvybBvxPAABEAAGkAACqAACIAAA6BwbTBwKhBv_BBv6PAAEyBv8DAAAsBv-FAABCAABaBwFbBwCPAAEyBwEZAACeAABWBwJFBwIDAAAaAACsAACqBwaZBwRBBwODAAAsBwQFAABCAABaBwVbBwUPAABEAAGkBwZFBwYDAAAaAACsAACqAAA6AABmByAhBxNFBw-JBwrPBwijAACCBwkDAACwBwqbBwnBAABCBwpTAAAIAAECAADsBwtDAACwBw3jBwwBAABCBw2ZBwzbAABQBw1TAAAIAACuAABWBw9bBw6BAABCBw8TAAAIAAECAADsBxMTBxBBAABCBxDDAAAaBxLbBxKjBxHPAACCBxJZAABQAABWAAFWAACsAACGBxnTBxeBBxZPBxSjAACCBxYbBxVDAAAsBxXJAAAIAABaAADsBxbDAAAsBxdJAAAIAABaBxmbBxljBxiPAACCBxkZAABQAABWAAGqAACqBx_DBxynBxrjAABoBxxbBxuPAAB2BxwZAADKAABWAADsBx-JBx1BAAAABx9bBx8jBx5PAACCBx7ZAABQAABWAABSAACqAABmAACIBywZBybTByQBByPPByGbAABEByIDAAAsByOjByLFAABCByNJAAAIAABaAADsAACSByUbByTPAABEAACSByaFByXDAAAaByZJAAAIAACsAACqByvJBymFBylPBygbAABEByiBAABCBykDAACwAACuAACSByuDBypBAAAABytbBysPAABEAACSAACqAACIAACGAABuAABkB2GbB09jB0GZBzfVBy4lAACKBy6PAABEBy8hAABQBzOTBzNXBzGFBzBDAAAaBzDBAABCBzFJAABgAAAABzMBBzJDAAAsBzLJAABgAABaAAAGAAB4BzeXBzXFBzWJBzTBAABCBzVDAADmAAEQAAD8BzdDBzcJBzbBAAAcAAAGAAD8AAEOAAB4BzzTBzihAABQBzyXBztFBzmBAABCBzoDAAAaBzqPAABEBzsnAABoAAGkBzvPAABEBzxnAABoAAGkAABkB0FXBz2nAABoB0EJBz9FBz6PAABEBz8hAABQAAGkB0DDB0AhAABQB0CPAABEAAGkAACIAABmAABkB0SPB0JhAACCB0RlB0QnB0NVAACKB0PXAABoAABkAAA6AABuB08XB0nTB0WnAABoB0mhB0lVB0aJAABgB0gBB0dDAAAsB0fFAABCAABaB0kDB0jFAAAaAAAGAAAAAABWAAA6B07VB0qlAACKB06hB0zFB0yJB0vBAABCB0xDAADmAADgAADcB05DB04JB03BAAAcAAAGAADcAAESAABuAABWAAByB2FlB1kZB1JVB1ChAAD6B1EPAABEB1IXB1HnAAAWAAGoAACOB1LPAABEB1jhB1STB1RXB1QnAADKAAGoAABkB1iJB1bDB1aXB1XFAADyB1ZBAAEIAAAGAABkB1hFB1gXB1fBAABCAADwAABkAACIAACGAADuB2EhB1tPB1snB1pVAACSB1rXAAB2AABkAAGoB2DXB10TB1znB1yVAAAWAABWAAGoB18FB17JB16VB15nAAAWAAGoAABWAADcB2CDB2BnB2AVAAAWAABWAAGoAAESAAByAAHqAAD0AACyAAAECTGbCGlHB54fB2NNAADoB4pLB2QlAAB6B3UVB2TXAAH2B2vZB2WPAAFkB2qnB2lBB2aFAAFaB2gDB2dJAAAAB2fTAAFiAAAuB2kJB2jTAABgAAAaAABaB2nhAAA6B2pjAACEAACCB2uhB2tjAABQAABoAAB2B3NnB2yjAACEB3ABB25DB22TAAFiB24JAAAAAAAuB27FAAFaB2_JB2-TAABgAAAaAABaB3IDB3HFB3ETAAFuB3GJAAFwAAAuAABCB3MJB3LTAABgAAAsAAC0B3TPB3ShB3RjAADqAABoAABuAAHQB3YnB3XjAACEAACKB4ojB4PPB30JB3pFB3gZB3fXAAB0AAAWB3ohB3jDAAFwB3lBAAFaB3nTAAA2AAAsAABuB3zBB3wTB3tZAAAqB3vhAAA2AABuB3yDAAAAAAFQAAFOB4EBB4DTB38ZB35FAAFaB37DAAC-AABaB4ChB3_FAAFaB4BDAADCAABaAABuAABmB4ODB4NFB4MTB4JZAAEUB4LXAAAaAAAWAABmAAFOAAGCB4nhB4aBB4VJB4UZAABQAABWB4ZTB4YZAABQAABWAABmB4mFB4fJB4eZAABQAABWB4lTB4kDB4jXAAAaAAAWAAGCAABmAAFOAACSAACKB53nB4sjAACEB5EXB43PB4whAAB2B4yZAAB0B42VB41lAAAWAABuAAFCB4_lB46VAAAWB4-hB49ZAAA6AABWAACCB5DhB5CZAAA6AAFEAACCB52lB5rZB5IhAAA6B5aBB5LFAAFaB5TDB5OJAAAAB5STB5RPAAC-AACCAAAuB5ZJB5YTB5XPAAAqAACCAAAaAABaB5qFB5jDB5eJAAFwB5iTB5hPAAEUAACCAAAuB5pJB5oPB5nTAAAqAAAsAACCAAC0AABCB51VB50PB5xFB5whAACSAACaB5zhAACSAACaAACcAAEsAACUAACiCBQZB93NB8YXB59PAABYB7JjB6glB6BnAAE2B6DVAAHkB6PFB6GLAACAB6MJB6JDAABaB6LhAABQAAGkB6OhAABQAAGkB6fBB6YDB6TLAACAB6VJAAAAB6XTAAF4AABgB6eTB6bLAACAB6dJAAAuAAACAACIAAC4B6ihAABQB60FB6lBAAAGB6zVB6oLAAEsB6uJB6rDAABaB6tTAAAuAAAsB6yDB6xTAAAaAAEeAAEoAACSB7IVB6_TB6-BB65DAAF4B67JAAAuB69LAAEsAAACAAGQB7HDB7GBB7DJAAAAB7FLAAEsAAEeAAGQAAEOAACSB73VB7MLAAEsB7kFB7ZTB7QDAAAaB7SBAAAGB7UJAAAuB7YhB7XnAAE-AAHIAACCB7bBAAAGB7jDB7eJAABaB7ihB7hnAAE-AAHCAACCAAAsB7qnB7nlAAAWB7phAAE-AACCB7yDB7xBB7uTAAF4B7wJAAAAAAHCAABSB72JB71TAAAuAAGAAAACB8XnB8WlB77LAAAQB8JBB8CDB7_JAAAAB8BTAAF4AABgB8EFAAAGB8IJB8HTAAAuAACIAAACB8RDB8QFB8NJAABaB8PTAAAaAABgAAC4B8VJB8UTAAAuAAAsAAAcAACKAAGmB9GjB8bnAAGoB9FVB8iLB8fPAAFkB8hhAABQAAB2B80JB8lhAABQB8zPB8oTAAAqB8uBB8rDAAAAB8tFAAAGAAAaB8yDB8xFAABaAABCAAAsAAB2B9ETB8_DB84hAABQB8-PB87BAAC-B89FAAF0AABCAAB2B9DFB9CBAAAGAAEWAAACAAAeAABkB92nB91lB9KLAAAQB9iFB9bTB9SDB9PPAAF0B9RVAAF8AABkB9YJB9VPAAAqB9XVAABsAABkB9aBAAAGAAHAB9hJB9eBAAAGB9gDAABaAAAsAAG-B90VB9lhAAE-B9zBB9sJB9pTAABsB9rDAAAAAAAaB9yDB9xPB9wTAAC-AAG-AACCAAACAABCAABkAABwAABoCBPLB_kVB-hlB98hAACeB-cBB-LDB-AJAAAAB-CTAAFiB-KXB-FFAAG4B-HPAAFkB-JjAACAAACCAAAuB-TFB-OXAAG4B-QjAACAB-SPAAFkAACCB-bJB-WTAABgB-YPAAFkB-ajAACAAACCAABaB-ePAAFkB-gjAACAAACCB-jPAAFkB_FhB-mjAABQB_EXB-3BB-wTB-rDAAFiB-tFAAG4B-vJAABgAABaB-2JB-zDAAAAB-1FAAG4AAG8AAG0B_DFB--JB-7DAADmB-9TAABgAAAsB_CDB_BTAAAaAAG0AAFWAAGqAABwB_jXB_WTB_PBB_KDAAFiB_MFAAG4B_OJAABgAABaB_VFB_SDAAAaB_UJAABgAAG2AAGQB_iJB_dFB_aBAAG4B_cDAADmAAAsB_hDB_gBAAAAAAGQAAEOAAD8AAB4CAclCADBB_ojAACACACnB_3JB_sDAAAAB_2XB_zPB_wFAAC8B_yTAAAqAACIB_1hAACeAACCAABkCABTB_6FAAC8CAADB_9PAAC-B__XAAC6AABkAABaAACGAAGmCAbFCASJCAHhAACeCAJjAACACARnCAMDAAEuCAQTCAPPAAAqAACCAAAsAAGmCAaDCAZTCAWhAACeCAYXAAAaAABkAACGAAAkAAC4CBOjCA5BCAsTCApPCAoXCAjDAAC-CAlFAADACAnJAAAqAABaAABkCArhAABQAACSCA4JCAvDAAAACA3FCA2XCAzPAADACA1hAABQAACSAABkAACIAACGCBNFCBGJCA9hAABQCBFPCBEXCBBDAABICBDTAAAqAAAsAABkAACSCBMDCBLTCBKXAAAaAABkAACGAAAkAAC4AACKAAAECEOPCD3hCCijCB1NCBWXAACOCB0VCBZLAADqCBnJCBcTAAA2CBiBCBfFAAAGCBhDAAAAAAAaCBmDCBlFAABaAABCAAAsCBzTCBuDCBrFAAEMCBtBAADCAABCCByFCBxBAAAGAAHAAAACAAG-AABkCChLCB4VAADqCCMBCCDTCB8DAADCCCCXCB_FAADECCBJAAA2AABaAABkCCLJCCGDAAAACCKFCCJXAADEAABkAACIAACGCCWJCCVFCCUXCCRDAAH4CCTTAAA2AAAsAABkAAC4CCgDCCfXCCanAAB2CCeFCCdTAAAaAABmAAC4AABkAAAkAAAECCslCCpnCCmXAAB2CCoVAACSAABkCCrVAACSAAGmCD2XCDVNCDCFCDBVCCyLAAEsCC6TCC1DAAAaCC3BAAAGCC5JAAAuAAEKCDAJCC9BAAAGCC_DAABaAAAsAADaAACKCDUVCDTBCDMTCDHDAAF4CDJJAAAuCDLLAAEsAAACCDSDCDPJAAAACDRLAAEsAADaAAG8AAGqAACKCD1LCD0VCDnFCDgTCDbDAAAaCDdBAAG4CDfJAABgAAFWCDmJCDjBAAG4CDlDAADmAAAsAAG0CDzBCDuTCDrDAAFiCDtJAABgAABaCDyDCDxJAAAAAAG0AAG8AAGqAACKAAAEAABwCENlCEMnCEBNCD8jAAE2CEAXCD_VAAAWAAFCAADMCELLCEIVCEFXAAAWCEHjAACAAADMCEKjAACAAAFCAAAEAAA6AABuCGkXCGjVCFclCETnAAAWCE9FCEoLCEXNAAEsCEhJCEaDAADmCEghCEdBAAG4CEfTAABgAAAsAAA6CEjBAAG4CEnDCEmTAAAaAADcAAH0CE8NCEzJCEsDAABaCEyhCEvBAAAGCExTAAAuAAAsAAA6CE7hCE2BAAAGCE6DCE5TAAAaAABiAAHoAAA6AAAECFbBCFSTCFLLCFCjAACACFKhCFFDAAFiCFHJAABgCFJNAAEsAABaAAA6CFRNCFODAAF4CFQJAAAuAAACAAAECFaDCFVJAAAACFZLCFYNAAEsAADcAABiAAESAABOCGihCGDNCFyFCFhLAAEsCFpJCFkDAABaCFmBAAAGCFoTAAAuAAAsCFxjCFsBAAAGCFwDCFvTAAAaAABiAAHoAAFECGCBCF7TCF2DAAF4CF4JAAAuCF6LAAEsAAACCGBDCF-JAAAACGALAAEsAABiAAESAABOCGhLCGUBCGNTCGIDAAFiCGKFAAG4CGMJAABgAABaCGTJCGQFAAG4CGSDAAAAAAESAADcCGgFCGbJCGYDAADmCGaTAABgAAAsCGfDCGeTAAAaAADcAAH0AABOAAAEAABuAABWAAByCQXLCN0NCKpVCGqXAAEsCIYfCGtlAACgCHfZCHQFCGxPAAA8CG_jCG0BAAFaCG6DCG3JAABaCG5TAAFYAAAICG-JCG9TAABgAAAsAAAACHHTCHCDAAFYCHGhCHFnAAA6AABoAACCCHPhCHKBAAFaCHODCHNJAABaAAAIAAAsAACCCHeBCHZDCHUPAAA8CHWJAAFKCHYTAAFcAAAICHdTCHcJAABgAACwAAAaAABCCH7nCHuFCHjBAAFaCHpTCHmDAAFYCHoJAABgAAAACHtDCHsJAABaAAAIAAAsCH6BCH1DCHyJAAFKCH0TAAFcAAAICH5JCH4TAABgAAAaAACwAABCCIXhCIKBCIDDCIAJAAFKCICTAAFcAAAICIFFAAFaCIJTCIIJAABgAACwAAAaCIWFCIRDCIOJAABaCIQTAAFYAAAICIVJCIUTAABgAAAsAAAAAABCAABuCKGPCJLlCIyTCIdJAABgCIpDCIgFAAFYCIoBCIjhAACSCIlZAAC-CInnAAAQAAA6AABCCIxBCIwFCItjAAHSCIvnAAAQAABoAACwAAAACI-FCI5BCI2jAAHSCI4nAAAQAABoCI9DCI8JAABaAAAIAAAsCJKDCJBnAAAQCJDhAACSCJJZCJIBCJHJAAFgAAAIAABCAAA6AAAaCKFjCJohCJbBCJQFAAFeCJWDCJTJAAEkCJVTAADCAAAICJaJCJZTAABgAAAaAACwCJjDCJiFCJfTAAFYCJhJAABaAAAIAABCCJnJCJmTAABgAAAsAAAACKEZCJ3BCJsFAADSCJyDCJvJAAFgCJxTAAC-AAAICJ2JCJ1TAABgAAAaAACwCJ_DCJ-FCJ7JAABaCJ9TAAFYAAAIAABCCKDJCKCTAABgAAAsAAAAAABuAABwCKoZCKjjCKaFCKXlCKMBAAHSCKSDCKPJAABaCKRTAAFYAAAICKWJCKVTAABgAAAsAAAACKZhAABQAAB4CKchAABQCKiBCKhlCKgnAAAQAAB2AAB4AABCCKnlCKmnAAAQAABoAABwAAByCLxlCKsnAAAQCKufAACgCLUFCLTXCLChCKzPAACMCLBjCK2BAAHSCK8DCK5JAABaCK7TAAAaAAAICLAJCK_TAAAuAAAsAAAAAAGmCLSZCLRPCLGBAADACLMDCLJJAABaCLLTAAAaAAAICLQJCLPTAAAuAAAsAAAAAAGkAAA6AABkCLwBCLpDCLoXCLfhCLejCLbJAAEKCLdTAAHUAAAIAAGmCLnZCLmPCLjJAAGaCLlTAAC-AAAIAAGkAAA6AABkCLvTCLuXCLtJAAAuAAE0AABkAACIAAC4CNzjCMsFCMLhCMGXCL7BCL4PAADECL6ZAABQAABWCMBTCL-DAAAaCMAJAAAuAAAACMFDCMEJAABaAAAIAAAsCMKfCMJnAACEAAAWAABkCMrZCMqPCMbXCMQBAADACMWTCMTDAAAaCMVJAAAuAAAACMaDCMZJAABaAAAIAAAsCMpfCMeBAAFaCMkDCMhJAABaCMjTAAEUAAAICMoJCMnTAADcAAAsAAAAAABkAACSAABuCNOnCMvfAACECNNXCM8hCM3DCM0PAAB2CM2ZAABQAABWCM7JCM6TAAAuAACIAAGeCNMZCNHDCNGBCNFPCNCJAAGaCNETAAC-AAAIAACSAAC4CNLJCNKTAAAuAACIAAGeAABuAABkCNyBCNrDCNghCNfXCNYJCNVPAAGcCNXZAABQAABWCNaZAABQCNePCNdTAADCAAAIAABWAAAWCNqZCNpPCNoXCNlJAAGaCNnTAAC-AAAIAAAWAACSAABuCNxTCNwXCNvJAAAuAAE0AAAWAAFQAAFOAACKCQCVCQBXCPiPCOZlCN6hAACSCN8nAAAWCOYZCOLFCOABAADACOGDCODJAADmCOFTAAAaAAAICOKJCOJTAABgAAAsAAAACOXBCOSDCOPTAAC-CORJAAFgAAAICOWTCOVJAABgAABaAAAKAAAGAACoCPVjCO4ZCOpFCOeBAADACOkDCOhTAAAaCOjJAADmAAAICOoJCOnTAABgAAAsAAAACO3BCOyDCOthAABQCOvJAAFgCOxTAAC-AAAICO2JCO1TAABgAAAKAABaAAAGCPUhCPHFCO8BAADECPCDCO_TAAAaCPBJAADmAAAICPGJCPFTAABgAAAsAAAACPTBCPODCPLJAAEkCPNTAADCAAAICPSJCPRTAABgAAAKAABaAAAGAABuCPhnCPgfCPZZAAB0CPdFCPchAAB2AABuCPfhAAB2AABuAAD0AAE2CP6nCPxfCPmlAAAWCPojAACECPwhCPtFCPsZAAA6AAFECPvZAAA6AAFEAACCCPzlAAAWCP5ZCP4jCP3hAABQAAEAAAD0AAD4CQAZCP_jCP-hAABQAAFAAAGoAAE4AAAYCQWnCQVfCQGjAACECQUXCQPhCQOlCQLPAAB2CQNZAAA6AABWAACKCQTPCQSZAAB0AAFCAACCAAAYAAAMAAASCR9nCROfCQbjAACECRNlCQmhCQjPCQgXAAB2CQiVAACSAABACQlZAAA6AAEwCRMVCRLPCQqXAAAWCRKNCQ5FCQuBAAFaCQ0TCQxDAAF8CQzJAABsAAAACQ4DCQ3JAABaAAAIAAAsCRBJCQ8TAABsCRABCQ_DAAFKAAAaAABCCRJDCRIBCRHTCRGZAAC-AACkAAAIAABCAACwAAAYAACCAABAAACACR8NCR7XCR6VCRTlAAAWCRzPCRWhAAB2CRyZCRlFCRaBAADACRgJCRdDAABaCRfTAAAuAAAsCRkDCRjTAAAaAAAIAAAACRxBCRsDCRpJAAGaCRrTAAC-AAAICRwJCRvTAAAuAAGgAAACAABcAABuCR5ZCR4jCR3hAABQAAEyAACAAAEwAABAAABeAAAECTFNCTEXCTDjCSYFCSTPCSIBCSFZAADACSHhAADEAACoCSOTCSLDAAAaCSNJAAAuAAAACSSDCSRJAABaAAAIAAAsCSXhCSWZAABQAAEwAAFICS-DCStBCSoPCShJCSeZAAGaCSghAAGcAACoCSnTCSkZAAC-CSmhAADCAACoAAAICSshCSrZAABQAAEwAAFICS5PCS4VCSzhCSylAACSAAC8CS3ZCS2fAAB0AABcAACoAABACS9hCS8ZAABQAAEwAABUCTCJCTBTAAAuAAFMAADUAAB-AADOAACiCaAfCXLnCVGlCUPLCTMNAAAQCTQXCTPVAAAWAABGCUOHCT1BCTUjAACACTmhCTXZAAA6CTlPCTeTCTbDAADGCTdVAACSAABGCTgFAAC8CTkDCTjJAAAAAAAuAAAaAABECT0VCTtDCTqJAAAACTsTAAFiAAAuCTvFAAC8CTzJCTyTAABgAAAaAABaAABGCUNVCT-TCT5JAABgCT9DCT8FAAF8AABCAAC0CUMDCUFhCUCZAAA6CUEPAACSAABECUHjAACACULFCUKJAAEuAAAuAABCAAAsAABGAAAYCVFVCUSXAAAWCVENCVDHCUWjAAD0CUihCUdTCUaPAACSCUcZAAA6AABECUfZAAA6CUhPAACSAABECUyBCUrTCUmDAADeCUoJAABsCUqFAAAGAADiCUxJCUuDAAAACUwFAAAGAAAaAADkCVCPCU7TCU2JAABsCU6DCU5FAAF8AABCAAEYCVBDCVAFCU_JAABaAADkAABCAAAsAACCAAB8AACYAABGCXKVCWvLCWqPCVPXCVMhAAB2CVOZAAB0AABuCV5NCVSZAAA8CV4jCVjFCVWBAABSCVYHAAGoCVeDCVbTAAFYCVdJAABaAAAICViJCVhTAABgAAAsAAAACVlHAAGoCVvJCVoTAABgCVuBCVtDCVshAAEkAABuAAAaAABCCV3DCV2BCV1TCV0hAADCAABuAAAIAABCAACwAADsCWRTCWQHCV_hCV-jAADqAADsCWBJAABgCWJBCWIjCWFDAAFiCWHFAABSAABaAADsCWPDCWOZCWNFAAEUAABCAABuAAC0AAAYCWpHCWojCWdBCWWhAADqCWYFAABSCWcDCWbJAAAAAAAuAAAaCWnDCWghAADqCWmFCWlJCWkZAAFmAABuAAAuAABCAAAsAADsAAAYCWuZCWthAAA6AAEmAABECW9ZCW8jCW7HCW0NAAGoCW6XCW3PAAB0CW5hAAA6AAEmAACYAAB8AADsCXJPCXIjCXHhCXCXAAB2CXGNCXFHAAGoAAB8AACYAABuAADsAABEAABGCYTLCYSVCYRXCXQNAAEsCYQHCYBlCXUjAACACXuhCXXPAAB4CXhFCXeTCXbJAAAmCXdZAACmAABECXgZAACmAABECXtBCXoTCXlJAAAmCXnDAAFiAABaCXsDCXrZAACmAABEAAF-AABSCYAZCXzFCXyPAAB0AACCCX_BCX6DCX3JAAAACX5PAAB0AACCCX-TCX9JAAAmAABaAAF-AABSAABQCYJPCYIjCYFhAADqCYHZAAB0AABuAADsCYPhCYOjCYNZAAHOAABEAADsAAEmAAFGAAEqAABGCZ_HCZ-XCZ9VCZElCYbjCYaNAAD0AACiCYhPCYehAAB4CYgZAAB0AABQCY3BCYsTCYrNCYmDAADeCYqZCYphAACmAACCAABEAACiCY2JCY1hCYwDAAAACY0FCYzNAAAGAACiAAF-AACCAADkCZDFCY-JCY9ZCY8hAACmAACCAABECZCTCZBDAAAaAAEYAADkAABSCZiJCZhNCZQPCZJTAAAuCZPjCZMhAACOCZOZAAB0AABuAADsCZghCZZBCZUDAAAACZYjCZXZAAHsAABEAADsCZfFCZcDAABaCZeTAAAuAAAsAAEaAAEmAAAQCZ8TCZ1DCZ0NCZtZCZoPAAB0CZqBAAF4CZsFAAAaAAEaCZzhCZwBAAF4CZyFAAAaAAEaAABuAAAQCZ7BCZ6NCZ5FAAAGAADUAAAQAAEYAADkAABGAAEqAAB8Cc-HCc9XCc8VCarlCaKNCaHjAAHkCaJnAAAWAACECacFCabLCaUJCaPDAADmCaRjAACACaTnAAAWAACECaWBAAG4CaaDCaZTAAAaAAHMAACsAAAECaqBCalTCakLCahjAACACajnAAAWAACEAAAECapDCaoJAAAAAAHMAAGSAACqCcBNCbWFCbVjCbChCaxPAACOCazBAAAGCa7DCa2JAABaCa4LAAEsCa6TAAAaAADkCbBTCa-JAAAuCbALAAEsAAEYAAAsCbUZCbFBAAAGCbNDCbIJAABaCbKLAAEsCbMTAAAaAADkCbTTCbQJAAAuCbSLAAEsAAEYAAAsAABuAADsCcABCbtTCbkhCbjjCbcPAACOCbeDAAF4CbgJAAAuCbiLAAEsAAACAADsCbsZCbnDAAF4CbpJAAAuCbrLAAEsAAACAABuCb_DCb-jCb3hCbyPAACOCb0JAAAACb2LAAEsAADkCb9ZCb6JAAAACb8LAAEsAADkAABuAADsAAGSAACqCc7LCciBCcbTCcQhCcPjCcIPAADqCcKDAAFiCcMFAAG4CcOJAABgAABaAADsCcaZCcTDAAFiCcZjCcWFAAG4CcYJAABgAABaAADsAABuCchJCceFAAG4CcgDAAAAAAGSAAHMCc6FCc1JCcuhCctjCcoPAADqCcqDAADmCcsTAABgAAAsAADsCc0ZCcxDAADmCczTAABgAAAsAABuCc5DCc4TAAAaAAHMAACsAACqAAAEAABGAABqCdGNCdFLCdEXCdDVAAEsAABGAABqAAB8AACy"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1375
