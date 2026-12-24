module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0078

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1664, 1856, 1984, 2016, 2016, 1920, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 129, 132, 168, 176, 258, 260, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 144, 160, 272, 288, 528, 544, 1040, 1056], [66], [132], [129], [68], [258], [513], [514], [260], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨204, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨234, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨771, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨869, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨1632, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨1285, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨13648, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨12505, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,9), (1,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22096, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨36944, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨13461, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨24579, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨40965, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨25952, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨42240, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49158, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨1542, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨405504, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨827398, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨655408, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨394032, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨692230, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨787200, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37008, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨3084, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36918, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨1001, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1190, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨394576, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨393301, ⟨[(1,6), (3,6), (0,7), (3,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨393433, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393369, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49248, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨1572960, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨1310725, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨20528, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨3594, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38970, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2373, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨395600, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨34828, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨32908, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98316, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨869632, ⟨[(3,5), (4,5), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨32934, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨1417, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨811008, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787808, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨25344, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨21465, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (1,8), (2,8), (0,9), (2,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23120, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨69712, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨1696, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨50688, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨20698, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2720, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨3337, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1379, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨49312, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨13274, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13104, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨20566, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨27145, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (2,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨106505, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13142, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨14672, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨51210, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21333, ⟨[(1,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨41123, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨35077, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨2154, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22618, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49925, ⟨[(1,6), (3,6), (1,8), (2,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨35334, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨41734, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨12339, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨1674, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12373, ⟨[(1,6), (3,6), (0,7), (3,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2570, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107274, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨114698, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50435, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨1443, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨2313, ⟨[(1,6), (4,6), (1,8), (4,8)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115465, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,9), (3,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2630, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨73797, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨51712, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨26729, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430854, ⟨[(2,6), (3,6), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨680153, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (1,9), (2,9), (0,10), (2,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43264, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨24677, ⟨[(1,6), (3,6), (2,7), (3,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨467024, ⟨[(3,5), (4,5), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨737360, ⟨[(3,5), (4,5), (0,7), (3,7), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨82016, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨2138890, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2359365, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨67082, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨496394, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨680021, ⟨[(1,6), (3,6), (0,7), (3,7), (1,9), (2,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨757770, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨675840, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨102458, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82080, ⟨[(2,7), (4,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨394070, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨655446, ⟨[(2,6), (3,6), (0,7), (3,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨394202, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25765, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨655578, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656976, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨658000, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨869381, ⟨[(3,5), (4,5), (1,6), (3,6), (2,9), (4,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨835589, ⟨[(1,6), (3,6), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨430085, ⟨[(1,6), (3,6), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨463877, ⟨[(3,5), (4,5), (1,6), (3,6), (0,9), (4,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨82950, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨697168, ⟨[(0,7), (3,7), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656345, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (1,8), (2,8), (0,10), (2,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413699, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨786435, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨66825, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103225, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (1,8), (2,8), (0,9), (3,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81990, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨2360325, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨69776, ⟨[(0,7), (4,7), (0,9), (4,9)], [129]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41824, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨41888, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨668416, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨393267, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨74757, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨1164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨431360, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨432384, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨693760, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨694784, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨417840, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨443216, ⟨[(0,7), (3,7), (1,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨860230, ⟨[(3,5), (4,5), (2,6), (3,6), (1,9), (4,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨861190, ⟨[(3,5), (4,5), (2,6), (3,6), (1,9), (4,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨725062, ⟨[(3,5), (4,5), (2,6), (3,6), (0,9), (4,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨667651, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨726022, ⟨[(3,5), (4,5), (2,6), (3,6), (0,9), (4,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨2147081, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,9), (3,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2621510, ⟨[(3,5), (4,5), (2,6), (3,6), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨414464, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨70710, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,9), (4,9)], [68]⟩⟩,
  .edge ⟨468022, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (1,9), (4,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨681109, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (1,9), (2,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨75008, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨870656, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨26016, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨65642, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨495625, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76032, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨836864, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1114124, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1312000, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3145740, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2360576, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨704592, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨704656, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨443696, ⟨[(0,7), (2,7), (1,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1179728, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2228304, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨1228848, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨442421, ⟨[(1,6), (3,6), (0,7), (2,7), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨15674, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1216512, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2670592, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨1622016, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨2400256, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨2265088, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨1351680, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨798768, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨670986, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51459, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨2361600, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨1313024, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨442515, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨1179792, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2621536, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656787, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (1,8), (3,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨657040, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨696467, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨42499, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1575424, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1574400, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨2622976, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨75267, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,9), (4,9)], [66]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1654784, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨83456, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨84480, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨84227, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨726275, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨41097, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43017, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨837641, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨835721, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨668934, ⟨[(2,6), (3,6), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨395353, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨432137, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13622, ⟨[(2,6), (3,6), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨49290, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨73827, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨24809, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656534, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨788806, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨787718, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨26117, ⟨[(1,6), (3,6), (2,8), (3,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨787850, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789770, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573002, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396857, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (2,8), (3,8), (0,10), (1,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1193216, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨1572870, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨464387, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨726528, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1337354, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (2,9), (1,10), (3,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1384448, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1335302, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨415369, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2433024, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨37685, ⟨[(1,6), (3,6), (0,7), (2,7), (1,8), (2,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨1310857, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨419930, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21654, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨788105, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417289, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26249, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,9), (2,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1597577, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (2,9), (2,10), (3,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13712, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨27914, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3276858, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38448, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨25994, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25862, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨417878, ⟨[(2,6), (3,6), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [68]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1179702, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨3297290, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (2,9), (0,10), (3,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1200134, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨1181232, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1201664, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨1180469, ⟨[(1,6), (3,6), (0,7), (2,7), (1,8), (2,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨1200901, ⟨[(1,6), (3,6), (1,8), (2,8), (0,9), (2,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨1597445, ⟨[(1,6), (3,6), (1,9), (2,9), (2,10), (3,10)], [66]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573637, ⟨[(1,6), (3,6), (1,8), (2,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨415237, ⟨[(1,6), (3,6), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨27205, ⟨[(3,5), (4,5), (1,6), (3,6), (2,8), (4,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨419408, ⟨[(0,7), (3,7), (2,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1376265, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2138121, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 144, 160, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BbofAh3dAM8FAAFDAAAgAErBABAHAAJbAAAaAAxRAAWlAANVAAAKAAPXAABSAARTAACSAATnAADmAAVpAABGAAF4AAYTAACSAAaXAABSAAcPAABUAAehAABWAAwpAAvLAAinAAFYAAoJAAljAAFOAAnZAABIAAAkAAsjAArZAAFUAAD-AAuNAABCAAC-AABwAAG6AA5lAA0PAABUAA2hAABWAA4XAABSAAE4AA7hAABWAA_VAA-XAAAyAAE4AAEuAB6TABDRAACSABFVAABsABzlABIbAAAaABcLABLnAADmABTJABOZAABIABQjAAFQABSXAACyAAFiABVNAABCABbZABYjAADoABaPAAB2AADeAAAMABenAADmABwNABnJABiZAAASABkjAAA8ABmXAACyAAFiABvjABqZAADoABuPABtXAACyAAFSAACeAAAoAByXAACyAACOAB1XAACyAB5nAB4pAAFYAAE-AAGqADmVAB9bAAAaACxlACARAAAKACCnAADmACWLACFNAABCACNjACIZAADoACKJAAFQACMPAAB2AAB4ACTJACQPAAB2ACSpAABGAAGsACVPAAB2AADeACiNACdjACaZAADoACcJAAA8AAB6AChJACgZAAASAAEEAAAoACwPACvXACqZACnjAADoACpJAAAwAAAoACuJACtpAABGAABEAAB6AACOAAACADNLADKnAC1NAABCADBjAC4JAAAoAC6ZAADQADAhAC9RAAAKAC_PAAB2AAB4AABoADFJADEZAABIAAAkADJhADIpAAFYAAFKAAC-ADMRAAAKAAAuADjnADiXADRRAAAKADbjADYJADVNAAFEADXPAAFGAAACADaZAADQAAB6ADhJADgZADfPAAAwAACeAAAkAAAqAACgADlRAAAKAAAuAEInADzLADqNAABCADslAADmADupAAFYADyRADxXAACMAABKAAE-AEHNAD2lAADmAEGXAD5RAABOAEDJAD8jAAFEAD-bAAAaAEChAEBZAAASAAAkAADIAEFpAAFYAAE-AABKAAAIAEULAETXAEMRAACMAESlAEPbAAAaAERPAAB2AACaAAAuAABKAEqNAEpXAEYRAABOAEolAEbbAAAaAEnPAEiJAEfZAAASAEhjAAA8AAEEAEmjAElZAADoAAB6AAAoAABqAAAuAABKAAAIAIlHAFIVAEvTAABsAFHRAE8lAEzbAAAeAE1nAAE6AE3XAAAyAE5PAABUAE7pAAE-AAF4AE-PAABUAFAbAAAeAFChAABWAFGnAFFpAAFYAAG6AAD0AAAEAGknAF7LAFMpAAFYAFOPAABUAF0RAFnJAFSNAABCAFgbAFVlAABeAFXXAABSAFZZAABIAFbTAABiAFdhAABWAFfjAAAoAAG0AFihAABWAFmlAFlTAAAuAAF-AAG6AFphAABWAFvbAFujAFtZAADQAAD-AAFsAFzjAFyZAADQAAD-AAFsAF6lAF3bAABeAF5hAABWAAEuAAE-AGhTAF-XAABSAGYRAGBpAAFYAGDbAABiAGRJAGONAGHjAAFEAGJPAAAAAGLhAABWAGNlAAAuAAG6AGQhAABWAAGcAGVjAGUZAADQAACYAGXlAAAuAAEGAGapAAFYAGglAGdbAABeAGfhAABWAAEuAAE-AGjPAABUAABqAH6TAHRLAGoPAABUAGqhAABWAHCRAGtbAABiAHBlAGwXAABSAG2JAGzjAAAqAG1ZAABIAAEeAHAZAG5jAAEmAG7NAABCAG_pAG-rAAFAAAFMAAFKAAD-AAD0AHQlAHPbAHKJAHHjAAEUAHJZAABIAAGIAHOjAHNZAAAkAAD-AAFwAAEuAAD0AHvRAHUXAABSAHWbAABiAHiZAHfNAHaJAAASAHejAHdlAAEmAAD0AAAoAHhhAABWAAGcAHuJAHrNAHqjAHnpAAFKAHplAAEWAAD0AAEeAHthAABWAAGcAACYAH5lAHyhAABWAH4bAH3NAH2PAAAAAACoAAB0AAEuAAD0AIULAH9hAABWAITRAISpAILjAICJAAFOAIKlAIFXAABSAIHPAABUAIJZAAFUAAD-AAD0AIRZAIOJAABIAIQNAABCAADgAAG2AAF6AAAEAIkRAIjpAIYhAABWAIcjAIbPAABUAABqAIiJAIhbAIglAAFeAAD0AAF-AAAoAAF6AAAEAKpTAJiLAIpVAABsAJfRAJGnAItbAABiAI5jAIwJAAAoAIyXAACyAI0ZAADQAI2NAABCAI4PAAB2AAAOAI7NAABCAI9lAAAuAJDJAJApAAFYAJCPAAB2AAHEAJFPAAB2AAA-AJIbAABiAJelAJLXAACyAJVjAJOJAAAqAJQZAAEmAJSPAAB2AJUNAABCAAAOAJXPAAB2AJZNAABCAJdJAJcZAABIAAEeAADeAAD0AJhXAACyAAByAKEnAJlVAABsAKBRAJoXAACyAJqlAAAuAJ2jAJ1NAJuJAAFEAJwZAADQAJypAAFYAJ0bAABiAACYAACOAKAJAJ_NAJ6ZAAASAJ8pAAFYAJ-bAABiAAAkAACOAAEGAKDXAACyAAByAKeNAKVRAKUlAKJbAABiAKPJAKMZAAASAKOjAAEWAAEeAKTjAKSZAAEmAACYAAAoAAD0AKXVAABsAKdlAKcPAKbXAACyAAByAABcAAD0AKmRAKhbAABiAKllAKkXAACyAACOAAD0AKoVAABsAAB0AL7VAL6RALXlAKubAAAeAKwnAAE6ALGLAK7jAK0JAAFIAK2ZAAEMAK4PAAB2AK6NAABCAAAOAK9NAABCALDJALAPAAB2ALCpAAE-AAGsALFPAAB2AADeALSNALNjALKJAAA6ALMZAAEMAACYALRJALQZAAASAAEeAAAoALWXALVpAAE-AABEAACOALjLALabAAAeALinALdpAAFYALhhALgPAAB2AAHEAAG6AAD0AL5nALmbAAAeAL4PALzJALqjAAFGALuhALtZAAAwAAAkALyNALxZAAASAAAkAAE0AL3jAL2ZAADQAACYAAEGAACeAAD0AAAEAM7RAMILAMFnAMEhAMBNAABCAMDPAAB2AACaAADIAMHPAAB2AACaAMgnAMfPAMeXAMdhAMOlAAEwAMWJAMRZAAAwAMTjAAFGAMVbAAC6AAAkAMcjAMZZAADQAMbbAAC6AACYAAEGAADIAABKAABqAM6PAM5XAM4hAMvJAMmZAAAwAMobAAC6AMuNAMtjAMspAAFKAAF6AAEeAAAIAM3jAMybAAC6AM2ZAM1lAAEOAAD0AACYAAAoAADIAABKAABqAAAEAW6VAM_TAABsAQHRANCbAAAeAOAlANFnAAE6AN3DANiHANJBAACmANdLANMNAABCANOPAAB2ANWJANRZAABIANTpAAE-ANVXAACGAAF4ANcZANZjAAEMANbpAAE-AAFKAACcANfXAACGANhpAAE-AAF4ANkpAAE-ANyNANnLAABCANxXANujANrZAAEMANtrAAFCAAFAANwrAAFCAAFAAAF4AN2LAN1PAAB2AAAAAABEAN7NAN6pAAE-AAGyAN_LAN-pAAE-AAGyAAAUAO4DAODBAACmAOXNAOGLAABCAOWpAOPjAOKJAAFKAOMnAAFYAOOZAAFUAAFgAORnAAFYAOVJAOUZAAASAAAkAAAoAABGAO3pAOyJAOjPAOcjAAFsAOihAOfHAACkAOhZAAAwAAAkAACwAOlnAAFYAOxHAOsLAOpZAABIAOrhAACkAACwAOwrAOvXAACGAABwAADGAAAAAO2jAO1ZAAFUAACcAAA8AABGAPsNAPTpAO8LAABCAO-nAAFYAPEJAPBZAAASAPDjAAFKAAAkAPSBAPNHAPIXAAByAPMZAPLjAAFUAAAoAAFgAPRZAPQjAAFUAAAoAAFgAAD0APrnAPWLAABCAPeJAPdhAPaZAAASAPcjAADAAAAkAAG6APkHAPjBAPihAAD2AAG6AABGAPqjAPphAPorAAFWAAFAAAE8AAHgAAGyAP8nAP7LAPwpAAFYAP6BAP1HAP0hAAD2AAG6AP5hAP4PAAB2AAAAAAE8AABGAAAUAQGLAQFBAQEhAQBHAAD2AQDPAAB2AAAAAAEYAAD0AAAUAUHnAR6NAQLLAABCAQNpAAFYARBJAQwHAQRjAAFEAQnlAQcBAQVbAABeAQXDAAD0AQZPAAGQAQbXAAGOAABwAQmDAQfZAAASAQhbAABeAQjXAACGAQlPAAGaAABwAAAEAQpZAAASAQvbAQuBAQtXAAGMAAFoAABGAAAkAQyjAAFEAQ2lAQ1rAAFWAAFAARABAQ_XAQ6ZAAASAQ-bAQ9rAAFWAAFAAAAkAAFoAABGARnlARWHARNBARGbAABeARIDAAD0ARMjARLZAADQAAB6AAHgARVDARQbAABeARUjARTZAADQAAB6AAHqAAAEARgDARZbAABeARbBAAD0ARfjAReZAADQAAB6AAHqARmjARjbAABeARlZAADQAAB6AAHgAR5jAR0HARzBARubARtXAAGMAAFoARyXARxZAADQAAB6AAFoAABGAR4BAR3rAAFWAAFAAABGAAAqATmBASzHASEbAR_lAABeASBDAAAYASDXAAGMAACuASUDASHlAAD0ASJhAACkASPJASMPAAGaASOXAACGAAE4ASTjASSZAADQAABoAAC-ASqJASdPASYjAAFGASalAAGQAScLAAB2AAAUASpXASgpAAFYASilAAGOASoLASlZAABIASnjAAAoAAAkAAAUAACuASyZAStjAADQASxlASwpAAFYAAFKAADWAACCATTDAS2pAAFYAS4lAAD0ATGJATFPAS8bAAAYATEhAS_ZAAAwATBLAAB2ATDrAAFWAAFAAAE8AAAAATSjATJZAADQATRhATQPATNLAAB2ATPbAAAYAAB6AAAAAABoAAFKATlLATaJATXpAAFYATZPAAB2AAAAATcpAAFYATkjATfZAADQATjhATiPAAB2AAAAAABoAAFKAAAUAUGLAT3JATqpAAFYAT2lATtPAAB2ATvbAABeAT1HAT0DATzhAACkAACwAAAEAAAAAABGAUBlAT6bAABeAUAZAT9jAADQAT_pAAFYAAFKAACcAUFjAUEpAAFYAABGAAA8AAAGAVHNAUKLAABCAUapAUZlAUObAAFeAUUJAURZAAASAUTjAAFKAAEEAUYZAUXjAAFUAAAoAAB6AAAuAVGlAVFDAUuHAUnJAUgZAAASAUmBAUjbAAAYAUlXAACGAAF4AAHwAUtBAUqbAAAYAUsXAACGAAF4AAHwAU8JAUxZAAASAU7BAU0bAAAYAU6XAU5jAU4rAAFMAAFAAAEEAAF4AAHwAVEjAVDBAVAbAAAYAVCZAADyAAB6AAHwAAAoAAGyAAAuAWjDAWCBAVpHAVMbAAAYAVolAVXjAVQZAADyAVSPAAGaAVUXAACGAVWhAACkAAE4AVhJAVaPAAGaAVcXAACGAVgLAVfhAACkAAE4AABwAVnLAVkPAAB2AVmXAACGAADiAAAoAAAuAVtLAVsPAAB2AAAAAWBpAWAlAVxbAAAYAV5jAV0ZAADyAV4JAV3PAAFqAAAAAAB6AV_JAV-PAV9ZAAAwAAEEAAAAAAAoAAAuAABEAWipAWhLAWSJAWHPAAB2AWRHAWQlAWLbAAFeAWNZAABIAWPXAACGAABOAAAuAAAAAWglAWVbAAFeAWfZAWcHAWZPAAB2AWbXAACGAABOAWePAAB2AAAAAACcAAAuAAAGAAHwAW5LAW4lAW3pAWobAAFeAWyJAWrPAAB2AWxBAWuZAABIAWwjAAFOAAEEAAAEAW2ZAW1jAAFUAADYAACCAAGyAAAuAAAUAe-HAZvDAXsBAW_bAAAYAXBXAACGAXDPAAGaAXFhAACkAXrRAXITAAAEAXcnAXbLAXQjAXNJAAAoAXPZAADQAAD-AXSNAABCAXYJAXVlAAD0AXXZAABIAAAkAXalAAD0AAC-AABqAXqLAXljAXkpAXhJAAFOAXjZAAFUAAD-AAF4AXpJAXoZAABIAAG2AAFyAABqAAEuAYyLAXvNAABCAXxPAAB2AYTJAYClAX_bAX2XAACGAX4nAABeAX-RAX7TAABiAX9pAAFeAAF4AAAKAYBhAACkAACwAYSRAYFhAACkAYRbAYITAABiAYQrAYPpAYMjAAFOAYOZAABIAADqAABGAADGAACwAAAKAYvbAYilAYXXAACGAYZnAABeAYdTAYcRAABiAAAKAYhjAYgpAAFeAAF4AADgAYuRAYlTAABiAYtjAYsrAYpZAAFcAYrhAACkAABoAADGAAA8AAAKAYxhAACkAACwAY8TAY1XAACGAY7RAY4bAABiAY6hAACkAAEIAAAKAZOnAY_pAAFYAZNlAZCbAABeAZIJAZHNAZGPAAGaAABqAAAIAZMRAZLPAAGaAABqAAAKAABGAZuNAZtpAZiJAZTZAAASAZdlAZWbAAFeAZcRAZZXAACGAZbPAAGaAABqAAAKAZfjAAFKAZhhAACkAADqAZolAZlbAAFeAZnPAAGaAABqAZsRAZrPAAGaAABqAAAKAAF6AAAIAcVnAbqBAaJbAZ0lAABeAaALAZ3NAABCAZ5XAAGMAZ9RAZ8TAABiAAAiAZ_pAAFYAAE-AaITAaDXAAB-AaFRAABiAaHpAAFYAAE-AAAiAbFLAaMNAABCAaqlAaPXAAGOAaRPAAB2AafJAaeTAaVRAAAuAadhAaYpAAFYAaaZAABIAacjAAAoAAGwAAEuAAAiAalZAaijAADQAakpAAFYAAFKAapRAaoTAAAuAAAiAAAMAa8RAa7TAauhAACsAa0jAaxZAADQAazJAAAoAABoAa6JAa3XAACqAa5rAAEiAAHAAAC-AAAiAbAJAa_pAAFYAAE-AbEjAbDZAADQAAAMAAA6AbpTAbYRAbJlAAAuAbLhAACsAbTJAbQjAbPNAAFEAAAUAbSrAAEiAAHAAbXjAbWZAADQAAEoAAEqAbmlAbbXAACyAbfJAbePAAGQAAA4AblZAbipAAFYAbkjAADQAAHgAAGYAbopAAFYAAE-AAAiAcALAbtNAABCAb1lAbwbAABeAb0RAbzTAAAuAAAiAAAKAb_RAb-TAb5bAABiAb9hAb8pAAFYAABGAACwAAAiAAAKAcURAcTTAcElAAAuAcGbAABiAcShAcPJAcONAcLjAADAAcNZAAASAAAkAAAUAcRpAAFYAABGAAEIAAAiAAAKAe9TAeMBAczbAcaRAABiAcylAcvLAcePAAB2AcghAACAAcojAcjXAAB-AclJAAEUAcnZAAAkAAD-AcuJAcrXAAB-ActZAABIAAEgAAGgAcxpAAFeAAGyAAGkAdlRAdMLAc3hAACsAdLlAdCjAc7JAAAqAc9XAACqAc_ZAAEmAdBNAABCAABoAdENAABCAdKJAdHXAACqAdJZAABIAAEcAADYAAEaAdkNAdbJAdQZAAASAdYlAdTjAAEWAdVXAACqAdXhAACsAAEgAdahAACsAAEaAddhAACsAdjjAdilAdhZAAEmAAEoAAEaAAAoAAAUAeLlAd6LAd5hAdqPAAB2AdsNAABCAd0jAdvZAAE2AdzJAdypAAFOAAGyAAAMAd4JAd3ZAABIAAGSAADYAAEuAeEJAeDNAd-ZAAASAeCjAeBPAAA-AAA4AAGSAAAUAeKZAeJjAeIhAAE2AAEuAAAoAAGYAAGkAe8lAerLAeSbAeRRAABiAAAKAeUNAABCAegZAefhAeYJAABIAeejAebXAACyAedRAAEmAAAKAADYAACwAeqhAepJAekXAACyAeoRAenjAAAqAAEeAAAKAACcAACwAe7NAe6RAevbAABiAe1JAeyZAAASAe0jAAEWAAEeAe5ZAe4jAAEmAAAoAACYAAAKAAAUAAD0AAAiAh2PAfBLAAB2Af9nAf8XAfFpAAFYAfdRAfITAACyAfchAfTJAfMlAAEwAfOZAAAwAfSBAfRDAAFkAAAiAABGAfVlAAEwAfbjAfaBAfZDAAFkAAAiAABGAAHmAAE8Af7BAfqJAfhjAAFGAfphAfkZAAAwAfolAfnbAABeAAGwAAE-AAE8Af2jAftZAADQAf1hAfwTAACyAf0bAfzlAABeAAE-AAB6AAE8Af6DAf5lAAD0AAE-AAHgAAAKAAAyAhPDAgcRAgbXAgCTAACyAgapAgFlAAFoAgHBAAFkAgZNAgQJAgLZAAASAgNjAAFKAgPbAAC6AAAkAgSbAAC6AgYZAgXrAgWjAAFUAAAoAAD8AAFgAAAIAAF6AAAyAhOBAg5lAggbAAAYAgwJAgjZAAAwAgrpAgmjAAFqAgqTAgpXAACyAAAyAAEEAgvTAguXAACyAAAyAAF6Ag0TAgzXAACyAAAyAg4jAg3ZAADyAAB6AAAoAhNpAhEJAhDNAg-ZAAASAhAjAAFKAhCbAAAYAAAkAABgAhMjAhLrAhIZAAFUAhKbAAAYAAFgAAFCAAAoAAE-AAAKAh1NAh0TAhlRAhYJAhVZAAASAhXXAACyAAAyAhkpAhbbAABiAhflAheXAACyAAAyAhjZAhijAAFUAAAoAAFgAAGyAhzlAhsJAhpZAAASAhrXAACyAAAyAhwbAhvpAAFeAAGyAhyXAACyAAAyAAGkAAAiAAAUAAEKA8HbAr2FAh7BAAAaAlhRAh-VAAAeAkOTAiBDAACWAjDlAiEXAAC6AiiLAiPZAiIJAAB6AiKpAAFeAiMjAAAkAiONAAEAAAFKAiRpAAFeAiTnAAAuAiVPAAECAiZJAiYjAAAqAADQAibNAAEAAihjAighAifHAABWAABuAABoAADQAioHAilhAABWAinPAABUAADUAjCNAi1ZAisjAAAkAiuJAAASAiwpAAFeAi0PAiznAAAuAAAoAACeAjBJAi-jAi5pAAFKAi7nAAAuAi9hAAC-AAGAAjAnAAAuAADQAABIAACOAjjHAjGXAABSAjIPAABUAjKhAABWAjiLAjZZAjYnAjPjAAEEAjRNAAEAAjTJAAB6AjXpAjWrAAFAAAFMAAFKAAD0AjhnAjcNAAEAAjgJAjfjAAAoAADyAABoAAD0AADUAj3LAj2nAjnNAAEAAjvjAjqZAAEEAjsJAAAoAjuPAAECAABuAjzJAjyZAAB6AADyAj1PAAECAAA-AAD0AkHNAkAJAj7ZAAASAj_jAj-nAADuAAD0AADyAkGjAkFZAkEnAAEEAAD0AABIAAEGAkNPAkMhAkLXAAC6AACOAADCAAACAlghAkRHAABWAkblAkUXAAC6AkaDAkXnAAAmAkZpAAFeAAF4AABKAldDAlGnAkzNAkqZAkhJAAASAkjjAAAsAklLAAAUAkpPAkoXAAC6AAGuAABAAksLAAAUAkwjAkvJAADYAABIAkyXAAC6AAHMAk9JAk8LAk3ZAAA0Ak5jAAAoAk7XAAC6AAHMAAAIAlBjAlAZAAAsAAAQAlFPAlEXAAC6AAGUAAA-AlcPAlPJAlKZAAAwAlOjAlNpAAFsAAF6AADQAlRLAABaAlbjAlaNAlVXAAC6AlZpAlYZAAFUAABIAAF4AAAIAAAoAAHKAlfXAAC6AABKAAGCAmhHAl6DAllPAABUAlnhAABWAlpXAABSAlxnAlwLAltpAAGyAlvlAAAmAAFoAADUAl5TAl4lAl3LAl2pAAFeAAGAAADUAAEwAAGEAmSlAl9hAABWAl_PAABUAmRLAmQTAmDpAAFeAmLJAmKnAmHZAAFgAmJXAABSAAGGAAGAAmPjAmOZAAAkAAD-AAFsAAAEAADUAmYVAmVXAAAyAmXhAABWAAGGAmahAABWAmgnAmfTAmeXAABSAAGGAAAEAABYAo5DAn4lAmlnAAAmAnPLAnGVAmpTAAAiAmzZAmsJAAA0AmujAAAkAmwNAAAUAmypAAFeAAFKAm_hAm2pAAFeAm4PAAA4Am-jAm7JAAEqAm9NAAAUAABkAADQAnBPAAA4AnFJAnEpAAFeAAGAAAD-AnKTAnJXAACUAAByAnOhAnNpAAFeAAF6AAD2AnZTAnUhAnTXAACUAACqAnYNAnXXAACUAACqAADCAnzVAnuhAndpAAFeAntNAnmJAnhZAAASAnlXAnkjAAC-AADQAACqAnsjAnrXAnqZAAAkAABIAACqAAAoAABEAnyNAnxpAAFeAAGAAADCAn3hAn2pAAFeAAF6AAD2AokVAn7TAAAiAojnAoOLAn_NAAAUAoFJAoCPAAA4AoEpAAGyAAHEAoLjAoIZAAAsAoKPAAA4AABkAoNPAAA4AAA-AoYjAoRZAAAsAoXJAoUNAADYAoWPAAGgAAA2AABIAoiJAohXAogZAodNAAASAofPAAAwAAA2AAEmAACqAAAqAAAuAo4XAonTAACUAo3nAosLAorpAAGyAAE-Ao2PAozZAowJAAAwAoyjAAAsAAAqAo1pAAGyAAE-AABcAAAuAAByArBlAp-hAp9TAo-pAAFeApkPApPZApCJAAAwApEjAAAkApGrAAFaApOLApNNApKVAAAIApMXAABwAAByAAFKAAHWApRrAAFaApVLApUXAABwAACqApjjApaNApZJAAC-AABIApiXAphnApgJApfVAAFyAAB0AABIAABEAACOAAHiAp8LApzjApoZAAAkApqrAAFaApyVAptNAAAIApxJApwnAAAoAAGsAABuAABcAp7JAp4ZAp3VAAHYAABcAp6rAAFaAAHiAAFsAACeAAAEArAVAqfLAqeTAqXnAqMZAqFjAAAkAqHJAAFgAqJpAAFeAqLNAAAIAAFKAqOpAAFeAqUJAqRrAAFaAqTjAAAoAAHiAqWNAAAIAABoAqbZAqapAAFeAAGAAqdpAAFeAAGAAAAEAq_NAq-XAqvZAqkjAAAkAquPAqnJAAASAqppAAFeAqtnAqsrAAFaAAHWAAAoAACeAqxpAAFeAq9PAq8nAq1rAAFaAq7JAq6TAq5jAADgAAHiAAAEAABIAAGAAACeAACqAADCAAD2ArrVArqTArpnArWLArRjArIJAAAoArQXArLZAAEQArNPAABqArPpAAF4AAHEAACqArTpAAF6ArVPAABqAAHEArgjArZZAAEQArfJArcNAADgArePAAFyAAACAABIAroJArnXArmPArlZAAAwAADyAACeAACqAAEGAAD0AAAEAr1TAr0XArzPArynArxpAAF4AAE-AAD0AABcAAByAAAEA0oVAr5RAAAeAvRTAteDAslHAr-BAAF2AsELAsBNAAAIAsDXAABKAABOAsSnAsHpAAF6AsJXAABKAsRlAsMhAADIAsQNAsPPAACaAADUAABOAABGAsUhAADIAskNAsXXAABKAsjlAseZAsbjAAAkAsdJAAASAAAoAsiJAshpAAFeAAGAAABIAAEwAADCAtXpAsonAAF6As0LAsrBAAF2AstlAAFeAsvNAAAIAszXAsyPAABqAAAAAABOAs2lAAFeAtCNAs9JAs6ZAAASAs8jAAFKAADQAtBZAtAjAAFUAAAoAABIAtEBAAF2AtOjAtNXAtIZAAFUAtMJAtLPAAFsAAAAAABIAABOAtWJAtVXAtUPAtTZAAAwAADQAAAAAABOAAAoAtZBAAF2AtdlAtcrAAFaAAFAAABGAuWNAt5pAtinAAF6AtklAAFeAtqJAtnZAAASAtpjAAFKAADQAtsLAAAIAt4BAtzHAtyZAtxjAAFUAAAoAABIAt3ZAt2jAAFUAAAoAABIAAD0AuVnAuCjAt9JAADgAt_ZAAEQAuBLAAAIAABIAuELAAAIAuQHAuLBAuKJAuJZAAASAAHkAAHgAuPJAuOZAAASAAHkAAHgAuUJAuTZAAASAAHkAAHgAAGyAu6nAu5LAuapAAF6AugZAudjAAEQAufJAAHYAAFKAu4JAuvBAusHAulPAABqAunrAAF8AupXAAGMAurhAACAAAD6AuurAAF8AAFAAu3lAuyrAAFaAu2HAu1jAAAoAAHkAAFAAABGAAB8AAAUAvQLAvPpAu-lAAFeAvIJAvHBAvCPAABqAvGHAvFXAAGMAAGiAAAAAAD0AvOjAvNXAvMZAAFUAAB8AAGiAADYAAGyAAAUAxRlAvUpAAFeAwIBAvtHAvYhAACAAveNAvbPAAGKAvdXAAGMAAGEAvsDAvrLAvmJAvjPAACKAvlnAAD0AAGAAvqjAvpZAAAkAABoAAFKAADCAAD6AvzDAvyhAvxrAAFaAAFAAAE8Av3NAv2rAAFaAAFAAwHLAwGnAwBJAv8ZAAFgAwAhAv_rAAFaAAFAAAD6AwFZAwEjAAAkAAFKAAB8AAGyAAAUAw0NAwznAwcZAwNJAAASAwPrAAFaAwbHAwaDAwXLAwUPAAACAwWjAAAkAAFsAwZjAAAkAAHqAAAEAAFAAwyjAwfrAAFaAwxHAwwDAwpLAwkPAAACAwmhAAE0AwoJAAAoAAD-AwvJAwsPAADeAwuhAAC-AADUAABIAAAEAAFAAAHsAAHwAxQDAxPLAxKJAw_ZAw8HAw7nAAFgAAHwAw-nAAFgAAHwAxJnAxEHAxDjAAAoAAHsAxIXAxHrAAFaAAFAAABOAAHwAxOjAxNZAAAkAACIAAFKAAAGAAAEAzzBAywXAxVHAAGMAyBNAxsZAxZJAAASAxhpAxeLAxdnAABEAAAuAxgjAAFUAAAqAxrnAxmLAxlrAAFuAAFAAxqjAxprAAFcAAFAAAAqAAAuAyAjAx1pAxwJAAFKAx0LAxznAABEAAAuAABIAx_nAx6LAx5rAAFuAAFAAx-JAx9rAAFMAAFAAABIAAAuAAEmAyZDAyOjAyNnAyGZAAEeAyMPAyJJAAF0AyLLAACKAABIAAAAAAAuAyUJAyTZAySPAAAwAAAAAAEmAyYLAyXPAACKAAAAAAAqAyvLAyojAynnAyeJAAAoAymZAyhpAAFUAylhAykrAAFcAAFAAAD6AAB8AAAuAyuJAytZAysPAAAwAAAAAAEmAADWAAAUAzYNAzXnAzALAy9HAy6DAy3PAAACAy5hAACAAAGEAy8rAAFuAAFmAy_pAABEAAFoAzMJAzLPAzEZAAASAzGHAAGKAzKjAzJpAAFKAAFoAAEmAABwAzQHAzPPAAGKAABwAzWjAzVZAzUpAAFUAAFoAABIAAAqAAAuAzyDAzxnAzsJAzjPAzeHAAGKAzgZAAAwAzijAAF0AAEmAzrLAzqHAznZAACYAzpjAAAoAAEmAAAAAABwAzwjAzvZAAEeAABmAABQAAAuAACuA0NNA0MpA0BjAz4JAAFKA0ADAz9LAz8nAABEAAAuAz_ZAAFUAABIAAAEA0LDA0GLA0FnAABEAAAuA0KJA0JZAAASAAEmAAAqAAAEAABGA0nDA0mpA0hJA0gLA0fXA0YZA0VPAAAwA0XHAABMAAAAA0ejA0bPAAFsA0dnAAAoAAAuAAEmAABOAAAGA0ljA0kZAAFUAACIAAA8AABGAAAEA5YDA31HA1QBA0thAACAA1PTA0wRAAAEA1GlA0zPAAGKA09ZA02jAAAkA08LA05JAACYA07pAAFeAAFsAADUA1FJA1ELA1BnAAD0A1DjAAEGAADQAADUAAD-A1IXAACgA1OnA1LPAAGKA1NrAAH6AAFCAABYAAGCA2klA19TA18RA1VXAACgA1pLA1YhAACiA1aPAACeA1iJA1djAAAqA1fnAAAuA1hZAAB6AADQA1oZA1ljAAAkA1npAAFeAAFsAAD-A1rhAACiA1tnAAAuA17NA10ZA1xJAAASA1zjAAAkAAAoA16JA15jA14pAAFKAAGAAADQAABIAADCAAAKA2jhA2ApAAFeA2WLA2JZA2EJAADSA2GjAAAkA2INAAE0AAFKA2LNAAE0A2VRA2OXAAC6A2UJA2TnA2SjAAAoAAHoAAF4AAAQAAAKA2iNA2dJA2aZAAASA2cjAAC-AAHoA2hjA2gZAAAkAABIAAHmAAAIAAGCA30RA3HTA2uLA2pNAAEAA2rXAACgA2trAADEAADGA2whAACiA3GnA2_ZA20jAAEEA2-NA23XAACgA29PA26JAAASA28pAAGsAABGAADUAADCA3FJA3ENA3DjAADuAADqAADCAABIAADkA3zhA3gNA3LLAAE0A3XZA3OJAAASA3WpA3RjAAFUA3VPA3UnAAGsAAAoAABqAABGA3fjA3aXAAC6A3epA3dJAAFKAABIAABGAAHyA3sJA3rLA3kZAADSA3qjA3ppA3orAAHWAADGAABGAAHyAAAIA3yjA3xZA3wrAAFcAADGAAAQAAA8AAGCAAAKA4FlA36RA35XAAC6AAAyA4EBA39pAAFeA3_nAAD0A4DhA4CrAAFaAAFAAAE8AAAKA4hRA4UTA4JBAAAEA4TpA4ONA4NXAAC6AAAyA4SPA4RXAAC6AAAyAAAAAABGA4ghA4fPA4cZA4ZJAAAwA4bXAAC6AAAyA4eXAAC6AAAyAAEKAAGCA5XBA5WpA5BnA4qLA4nNAABEA4pPAACKAAAAA5APA41JA4ujAAFsA4wZAAAwA40TA4zXAAF4AAAyAAEmA4_ZA44jAAEeA4-NA49TA48XAAF4AAAyAAAqAAA6AABIAAEKA5VTA5UPA5FLAACKA5NJA5MNA5JZAAASA5LjAAFKAADQAABgA5TNA5SZA5RjAAFUAAAoAABIAABgAAEKAAAuAAE-AAAKA8GTA6LlA6KhA5dpAAFeA5_HA5gBAACAA5-RA5vZA5oJA5lNAAASA5nLAAB6AAAUA5qjAAAkA5uLA5tNAAEAAAFKAAHgA55LA54jA5zJAAAqA51XAAC6A53NAAEAAAB8AAHkA59JA58nAAAuAAGyAABIAAAKA6JPA6GZA6DJAAAwA6FrAAFaAAFAA6IrAAFaAAFAAAEKAADsA7nRA7KNA6PLAAEAA6zJA6SZAAASA6kjA6VpAAFKA6dHA6cBA6ZXAACqA6bPAAGKAAA4AABGA6jPA6ihA6hXAAC6AAAyAADsAAA4A6yBA6rHA6oXAACqA6qhAACAAADsA6xPA6wpA6vXAAC6AAAyAAHkAAA4AADyA7JPA7CBA63HAAGKA67pA66XAAC6AAAyA7BjA7AhA6_XAAC6AAAyAADsAAHgA7IjA7HZA7GnAAEEAAD0AABIAAEGAAA4A7mhA7hHA7OBAACAA7ajA7ZnA7SZAAEEA7YLA7VXAAC6A7XJAAAoAAB8AAAUAAD0A7gJA7fZA7eLAAB6AAAUAADyAAA8A7lPA7kXAAC6AAAyAAAAAADsA8FBA8EnA7tHA7shAACAAADsA79NA78pA7xLAABEA77PA74JA71ZAAASA73XAAF4AAAyA76XAAF4AAAyAAA4AAE-A8DLA8CpA8BXAAF4AAAyAAE-AAAUAAGkAAAKAAAiBH9FA92HA8LhAABWA8rVA8OXAAAyA8QPAABUA8klA8jRA8iTA8VnAAAuA8hLA8YBAAAKA8ejA8bJAAAqA8dZAAEMAAD-A8gDAAAiAAAYAADUAAGEAAE4A8qnA8pTA8opAAF6AAG6AAGEAABeA91RA90TA8vXAABSA9RlA8yPAABUA9QLA81nAAAuA8_jA84JAAAqA8-ZA87BAADoA89DAAC2AAAYAAD-A9JJA9EBA9DZAAHCAADQA9IDA9HZAAA0AADQAAAYA9PNA9MBAAAGA9ODAAAUAAAYAADAAADUA9vLA9aDA9VPAABUA9ZpA9YnAAGyAABeAAG6A9unA9fNA9eBAAAGAAAYA9nJA9ijAAAoA9mBA9lZAAHCAAAkAAAYA9tjA9sZA9rpAAFUAAG6AABoAAC-AABeA9znA9yPAABUAADUAABeAAGCAAEuBDmDBAxTA_EnA97VAAAiA-rRA-ONA9_XAACUA-BLAAAUA-DlAAAuA-JjA-GZAAAsA-IJAADYAABIA-NJA-MZAAASAAAkAAEUA-QlAAAuA-SpAAGyA-UBAAAEA-ijA-hhA-YZAAAsA-cLA-bPAABaAAHEA-gPA-fXAACUAAC0AAGeAAG6A-qJA-phA-oPA-nZAAAwAAAkAAHEAAG6AAFKA-1NA-uXAACUA-0BA-xlAAD0A-zpAAGyAAE-AAByA-3XAACUA_DBA-6lAAD0A--JA-9pAAGyAAE-A_CjA_BZAAAsAAAMAAA6AAByA_-LA_HVAAAiA_lRA_klA_LBAAAEA_XjA_OJAAAqA_QXAACUA_SZAAC2A_UPAABaA_WNAAAUAAAOA_ZNAAAUA_hJA_cPAABaA_eXAACUA_gZAAA0AADQA_jPAABaAAC4AABeA_9lA_6BA_zZA_qJAAA0A_sjAADoA_uNAAAUA_yhA_xpAABGAAFKAADAA_1NAAAUA_5JA_4jAAEGAADQAAAMA_8XAACUAAByAABeBAwlBAdRBACBAAAEBAQNBAJjBAGJAADWBAIZAAC2AABIBALXAACUBAPJBAOZAAASAADQAAAoBAYjBATZAAC2BAXpBAWXAACUAAC0AABEBAcJBAbXAACUAAC0AAAoBAtNBAqBBAlZBAijAADoBAkJAAASAAAoBApJBAojAAA8AADQAABIBAsXAACUAACqBAvVAAAiAAAcAABeBDlRBCalBBPVBA2BAAAKBA4nAAGkBA-LBA7pAAE-BA9PAAA4AAHQBBOXBBBpAAE-BBNNBBIjBBFJAAA6BBHZAAEMAABIBBMJBBLZAAASAADQAAAoAABEAAB-BBtnBBYNBBTXAAGiBBVLAAAUBBXBAAD0AAB-BBsLBBjZBBcjAAAsBBeBAAD0BBgJAAA0BBipAAGyAAFKBBrJBBmBAAD0BBopAAGyBBqPAABaAAHOAAAQAAAIBCBLBCApBB5jBByJAAHgBB0XAAFoBB2ZAAFUBB4NAAAUAAAQBB7NAAAUBB_JBB-ZAAA0AADQAADgAAF6BCZNBCMXBCJjBCGBAABOBCIpAAFoAAF6BCLpAAFoAAF6BCYpBCXPBCUJBCRZAAASBCTjAAFKAADQBCWBAABGAAB-AABqAAF4AAAIBDknBC3LBCeNAAAUBCsjBChZAAAsBCjJAAAoBCrhBCoBBCnVAAAKAAAQBCqPAABaAAAOAABoBCwJBCvZAAA0AAAkBC0BBCzVAAAKAAH2BC2PAABaAAA-BDNjBC-NBC7ZAAAsBC9JAADYAABIBDMhBDBZAAAsBDFBBDEVAAAKAAAIBDLPBDKJBDJVAAGgAAAIAABIAAGeAADCBDjJBDahBDZZBDSNAAASBDUPAAAwBDYBBDXVAAAKAAAIAAGeAAAkBDeBBDdVAAAKAAGCBDiPBDhpAAGyAAG6AADUAAEUAABeAABiBH8BBEvRBEelBDrVAAAKBEbTBEENBDvXAABOBD3JBDyjAAA8BD0ZAAASBD2nAAAuAADQBD5LAAAGBD7pAABGBEDPBECZBD_jAADoBEBnAAAuAAAoAABIAACeBEWLBEHpAABGBEPJBEKZAAHCBEMnAAAuBEOjAAAqAADQBEVjBESZAADoBEUXAACMAACQAAFKBEYnAAAuBEapAABGAABEBEdXAACMAABKBEgXAACMBEuTBEnLBEmpBElnAAHwAABeAAG4BEtNBEsnBErpAAHwAAG4AABeAACOAACgBGpVBF6lBF5TBFOLBE9ZBE2jAADoBE4JAAHYBE6NAAAIBE8pAABGAAFKBE_NAAAIBFLJBFCpAABGBFInBFFrAAD8BFHjAAAoAAHiBFKPAABqAAGsBFNPAABqAABuBFeNBFVjBFSZAADoBFUJAAA8AABIBFXpAABGBFZrAADGBFdJBFcZAAASAAHiAAHWBF4hBFpZBFijAADoBFoPBFlJAAAwBFnpAABGAAFKAAACBF3JBF0nBFtpAABGBFzPBFwrAAD8BFyjAAFyAAHiAAACBF2pAABGAABEAABIAADCAABiBGoTBGnnBGSLBF_pAAF6BGRXBGKjBGDZAAEQBGFJAAAoBGHPAABqBGJNAAAIAABuBGMNAAAIBGQJBGPZAAHYAAAkAAFKAAFoBGcjBGVZAAEQBGbJBGYNAADgBGaPAAFyAAACAABIBGmJBGjhBGiZBGhPAAAwAACeAAAkBGlpAAF6AAG6AAEUAABeAABiBH7TBHglBHJNBG8ZBGvJAAASBG7PBGyjAADoBG6XBG1LAABwBG3pAABGBG5rAADGAAHWAAHUAAHaBHIPBHFjBHAJAAA8BHEXBHDLAABwAABIAAHUBHHpAABGAAGwAAHaBHfLBHUZBHNjAADoBHTPBHQJAAAwBHSXAABwAAHUAAHaBHeJBHXpAABGBHdjBHcPBHbXAABwAAHUAAHaAAGwAAAMAAAcBH6XBH5PBH4hBHtZBHmJAAAwBHqjBHpnAAESAABeBHsLAABwAAEUBH3jBHwLAABwBH2JBH1NBH0pAAFKAAE-AAAcAABIAAAkAAEuAAHaAAHUAABiAAAYBSHVBL-NBI1pBIUTBIDnAAF6BIFLAAAIBITlBIIRAAE-BIOJBILjAAFKBINZAAASAADQBISZBIRjAAFUAAAoAABIAABeBI0RBIXlAAE-BIrZBIaJAAASBIoLBIlDBIiHBIfBAAB0BIhnAABEAABeBIknAABEAABeBInnAABEAABeBIqjAAFUAAEUBIvLBIunAABEAABeBIzJBIyjAAFKAAAkAABIAABiBK9lBJ-nBJdTBJAjBI7JAADgBI9ZAAEQBI_LAAAIAABIBJCLAAAIBJYDBJLHBJGRAAAuBJIPAACaBJKhAADIAADUBJNRAAAuBJXhBJUJBJRZAAASBJTrAAF8AAFABJWrAAF8AAFAAAE8BJcJBJbZAAASAAHkAAHgBJ9RBJ6HBJnDBJiLAABgBJkXAAGqBJmPAAGoAABwBJxjBJqJAAA6BJwBBJtXAAByBJvhAAD2AAGEAAAYBJ5BBJ0XAAByBJ2LAABgBJ4PAABcAABwAAAYBJ8rAAFCAAFAAABiBK8DBKNHBKGTBKDLAAAIBKFhAADIAAGABKMRBKLXBKKBAAByAAHuAAF4AABiBKjRBKYjBKRJAAA6BKXBBKULAAB0BKWZAAEMAABIAAHuBKiBBKbLAAB0BKhJBKghBKfZAAASAADQAAE8AAAoAAHuBK7TBK6hBKvZBKoJAAASBKuBBKrjAAG0BKtLAAAIAAAoAAHuBKxLAAAIBK5BBK4JBK3jBK2rAAFMAAFAAADQAABIAAHuAAE8AABiAAGyBL9nBLYTBLXDBLGHBLDLAAAIBLFhAADIAAG6BLWhBLPjBLKZAAEQBLMJAADgBLOLAAAIAABIBLRLAAAIBLVJBLUZAAASAAAkAAEUAAE8AAG8BL8hBL7DBLiLBLdHAAE0BLhBBLgRAAB0AABiAABGBLwJBLlZAAASBLvRBLuBBLpHAAD2BLtjBLsrAAFMAAFAAAAkAABGAABiBL6RBL5BBL0HAAD2BL4jBL3ZAAGIAABIAAEUAABGAABiAAG8AAG6AABeBP-DBORBBNQTBMRHBMERAAAEBMKnBMHXAABKBMJhAADIAAE4BMMhAADIBMQLBMPXAABKAAE4AADCBMznBMmjBMVZAAEQBMZJBMYPAAFyAAAABMlhBMcRAAAEBMkXBMfpAAF4BMjLBMiPAABqAAAAAABIAACEAABoBMolAAD0BMqpAAF6BMyJBMxhBMwPBMvZAAAwAAAkAAAAAAE8AAFKBM3LBM2PAABqAAAABNPhBNIjBM9ZBM8lAAG0AABeBNHlBNARAAAEBNGJBNFpBNEPAAFsAAAAAABEAABIAABeBNOJBNNZBNMPAAAwAAAAAADQAAAoAADCBOQRBNjlBNaHBNVXAAByBNXPAABcBNZhAAD2AAGEBNcpAAE-BNenAAD0BNihBNhrAAFCAAFAAAE8BN9hBNmHAAD2BNyjBNxnBNwPBNrJAAFwBNtZAAGIBNvLAACoAABIAAAAAABeBN4JBN3PBN2ZAAAwAAAkAAAABN8LBN7PAACoAAAAAAEUBOPLBOEHBOBPAABcBODXAAByAAGEBOOpBOJjBOIPAACoAAAABONJBOMPAACoAAAAAAC-AAE8AADCAABiBPRTBOoHBOXnBOWhAADIAACwBOnLBOiJBObPAABqBOhlBOeXAABKBOghAADIAACwAABeBOmjBOlhAADIAACwAADMAAC8BPApBO_LBO2JBOtjAAHmBOvnAAF6BO1lBOyRAAE-BO0PAABqAAAAAABeBO6jBO5ZAAFUAACcBO-lBO9nAAF6AADMAAA8AAC8BPQlBPPnBPOLBPJJBPGRAAAuBPIPAABqAAAABPNZBPMjAAEQAAFKAACcAAC8AAHuAABGBP9RBPelBPdXBPWpAAE-BPcnBPZHAAGqBPbrAAFCAAFAAAHuAAH0BP8hBP1JBP0pBPzLBPoZBPlHAADSBPnPAAAwAAAABPyjBPvHBPsPAACeBPunAAAoAABeBPxPAAFsAAAAAAAkAAC8AABGBP7jBP6ZBP5pAAFUAABGAACcAAA8AACwAABiBSGBBSFhBQ6HBQDRAAD2BQplBQYZBQHjAAE2BQVJBQUTBQLPAAAwBQRnBQOpAAF6BQQLAAHYAAAUBQTLAAHYAAAUAABiBQXpAAH4AAFKBQoJBQlnBQkTBQdpAAF6BQfPAAHKBQjLBQijAAAoAAHkAAAUAABiBQnpAAH4AAGyAAB8BQ5nBQ4TBQzjBQuZAAEQBQyJBQxpAAF6AAG8AAB8BQ3JBQ2pAAF6AAG8AAHeAABiAABeBRmJBRZnBRGTBRFLBRAjAAAoBRCpAAF6BREZAAHYAAHkAAAUBRYPBRJZAAAwBRXXBRSpBRRRBROlAAE-BRQjAAFsAAAkAABiBRWjBRVLAAAoAAAUAAHkAACgAAAABRlpBRkLBRfTBRePAABqAAAABRjRBRilAAE-AABeAABiAAAUAAGyBR4jBR3ZBR0nBRrTAAEQBRzXBRyRBRvlAAEMBRxpAAFUAAG8AABiAACgBR2pAAFUAAGyAAB8BSEnBSDpBR8TAAF6BSCXBSBRBSAlAAE-AAHeAABiAACgAAFKAADYAAD6AAAYBZbDBXaBBUrRBSMTAAAEBUqhBTTHBSsLBSRNAAE0BSfJBSUZAADSBSalBSXpAAH4BSZnAAD0AAF6BSenBSdjAAAoAAAkAABeBSnjBSmZBSjlAAE2BSlnAADOAABeAAAQBSrnBSqlAAD0AAH2AADgBTCnBS3ZBSwjAADOBS0JBSzPAAAwAABqBS2lAAD0AAEUBS5lAAD0BTBJBTAPBS_jBS-NAADeAAAIAAAkAABqAABIBTMJBTHZBTGNAAASAAAIBTLpBTKlAAH4AABeAAF6BTSjBTRZBTQlAAE2AABeAABIAAAoBUHnBUGPBTlJBTYZAAAwBTijBTbLAAAoBThNBTepAAFKBTgrAAFMAAFAAAAIBTklAAD0AAAkBT3NBTolAAD0BTuLBTrpAABEBTtrAAFuAAFABT2jBT1ZBTypAAFUBT0rAAFcAAFAAABIAAEUBUFZBUCjBUBXBT8lAAD0BT-pAAFUBUArAAFcAAFAAAAyBUElAAD0AAH2AAAQAAEKBUTJBUMZBULPAAAwAAEKBUSpBURjBUQPAAFsAAEKAADQAAF6BUfjBUepBUXZAAFUBUdLBUcXBUblAAFoAABeAAAyAABIAAF6BUpNBUopBUnLBUmlBUlXAAFoAAAyAABeAAAoAAF6AADgAAGCBWRlBWQhBVfHBVIZBUxjAAE2BU5LBU0JAADSBU2NAAE0BU4pAAH4AAFKBVHTBU-JBU9PAAAwAAEyBVApAAH4BVGNBVFPBVEnAAD0AAAoAAEyAAAcAABiBVSLBVLNAAE0BVRJBVOjAAEGBVQpAAH4AAGwAAAMBVeTBVdJBVWpAAH4BVcjBVbNBVaPAAA-AAEyAAAcAAGwAABIAABiBV1ZBV0PBVjJAAAwBVzTBVyXBVnnAAD0BVpLAABwBVxNBVwjBVtpAAFUBVvrAAFcAAFAAAAoAAAcAAAyAABiAAEKBWPTBWOPBWFJBWCjBV7LAAEGBWBNBV-pAAFKBWArAAFMAAFAAAAcBWEnAAD0AADQBWNNBWInAAD0BWMLBWLXAABwAAAyAABIAAAMAAEKAABiAAEuBXZhBWwZBWdJBWWNAAASBWcLBWZHAADSBWbPAAAwAAAAAAAcBWljBWknBWhHAADOBWjpAAFUAAE-AABeBWvNBWuLBWpHAAE0BWtnBWspAABEAAE-AABeAAEUAAA6BXYTBXNLBXAHBW1NAAE0BW_JBW-jBW9pBW6PAACeBW8nAAAoAABeAAE-AAAkAAAMBXMpBXLnBXENAABEBXKJBXJPBXIXAABwAAAyAAAAAAAMAABeAAE-BXXJBXWpBXVnBXUPBXTjAAFsAAAkAAEyAABeAAE-AABIAABiAAEuBZaRBZZTBYWlBYNHBX0LBXhXAACgBXjnAAAuBXzhBXqJBXnZAADSBXpjAAAqAADQBXwjBXtZAADKBXvNAAE0AACcBXyNAAE0AADMAAEIBYMNBYBJBX8jBX5ZAAASBX7PAADaAADcBX-ZAAASBYAnAAAuAADQBYDnAAAuBYLZBYKjBYHXAACgBYJhAADKAAEIAAAoAABIAAC8BYVPBYUXBYRpAAFoBYTnAAAuAAHuAAAyAAEKBZYhBY7HBYqLBYbNAAE0BYjJBYeZAADSBYinBYhjAAAoAAAkAABeBYpjBYoZBYnnAADOAABeAACcAAA8BY0JBYzNBYuZAAASBYyjBYxpAAFKAABGAAAkAAC8BY6jBY5ZBY4nAADOAABeAABIAAEUBZXPBZEJBY_ZAAAwBZDpBZCjAAFsAAAkAABGBZOjBZNpBZIZAAFUBZMLBZLXAABwAAAyAABIAABGBZWNBZVnBZULBZTpAABEAABGAAEUAABeAAA8AAEKAAEIAAGmAAAKBbnBBbmhBblRBa4HBaJZBZ0lBZjjAAE2BZrJBZmNAAASBZqTBZpLAAD4AAAUAAAiBZtpAAH4BZznBZyLBZxTAAAuAAAiAAHgAAGyBZ8JBZ3NAAASBZ7LBZ6TAAD4AAAiAAAUBaAjBZ_pAAFUAAG8BaINBaHLBaGnBaFpAABEAAG8AABeAAEUAAHeBa3TBailBaNpAAH4BabJBaajBaXNBaSXAABQBaUPAAA-BaWLAAAqAAA4BaZLAAAqAAAUAAHkBahjBagLBafnAAAuAAGyAABIAAHkBa2jBatJBasnBapNBaopAAFKAAG8BarLAAAoAAAUAABeBa1LBa0nBazNBayPAAA2AAHIAAB8AABeAABIAAAkAAAiBbkPBbjTBbUZBa9JAAAwBbFjBbEXBbBpAAFUBbDnAAESAAGyAAAyBbNpBbMXBbJnAAF4BbLlAAFoAABeAAAyBbTLBbSlBbRnAAAuAAGyAAG8AAHgBbcpBbbXBbYlAAFoBbanAAF4AABeAAAyBbijBbhlBbgnAAAuAAGyAAG8AAHkAAAiAAEKAAHcAADsAAAYCVadB7LbBvWFBlNVBd6DBbvBAAAYBbxhAADsBbzRAAHcBchHBb2PAAEKBb4TAAAiBcIZBcBpBb8jAAHkBb-lAAG8BcAnAAGyAAAuBcDXAAAyBcHlBcGnAABeAAF4AAFoBcgJBcZjBcSpBcNLAAHgBcPlAAG8BcRnAAGyAAAuBcUXAAAyBcYnBcXlAABeAAFoAAF4BcbXAAAyBcfpBcenAAGyAAESAAFUAAAwBdRZBckTAAAiBc6lBcnjAAAkBcxJBcqLAABIBcsnAABeBcuNAAB8BcwPAAHIAAA2BcznAABeBc3NBc2LAAAUAAAoBc5pAAG8AAFKBdQpBdDJBc-jAAHkBdALAABIBdCnAAGyAAAuBdFjAAHkBdJNBdILAAAUAAAqBdPXBdOPBdNLAAA4AAAqAAA-AABQAAH4BdnlBdgJBddjBdWNAAHeBdYLAAEUBdanAABeBdcpAAG8AABEBdfpAAG8AAFUBdmNBdjLAAAUBdlTAAAiAAD4AAASBd5jBdyJBdxpBdsnAAGyBduLAAHgBdwTAAAiAAAuAAH4Bd4NBd1TAAAiBd3LAAAUAAD4AAASAAE2Bf8BBd9RAAAKBd_TAAGmBfDlBeChAAEIBegHBeFPAAEKBeZJBeQjBeJNAAA8BeLnAABeBeNLAAEUBePpAABGAABEBeSpAABGBeYZBeVLAABIBeXXAAAyAABwAAFUBefZBecpAABGBeejAAAkAAFsAAAwBeyLBepJBekjAAEUBemZAABIBeonAABeAADOBerNAAC8BexZBeujAAAkBewpAABGAAFKAAASBfCNBe7JBe2jAAA8Be4ZAACcBe6nAABeAADOBfBZBe-nAABeBfAjAAAkAAAoAADSAAE0BfNHBfGPAAEKBfIXAAAyBfMpBfLnAAHuAAAuAAFoBfnLBfQNAAC8BfcJBfbnBfUZAABIBfWjAAAoBfaXBfZhAAEIAADKAACgAAAuBfijBfhZBfgnAADQAAAuAAASBfmZBflPAADcAADaAAASBf7XBf6nBfrhAAEIBf1JBfwjBfvNAADMAAE0Bf0ZBfzNAACcAAE0AADKBf5ZBf4jAADQAAAqAADSAAAuAACgBisRBhHlBgAhAAEuBgqZBgDTAABiBgPLBgGJAABIBgIpAAE-BgKnAABeBgMPAAEyBgOjAAAkAAFsBgdHBgSpAAE-BgUnAABeBgcNBgXJAAAMBgZPAAAABgbXAAAyAABwAABEBgpNBggJAAAMBgijAAAkBgkpAAE-BgoPBgnnAABeAAAoAACeAAE0Bg-JBg3jBguNAAA6BgwLAAEUBg2HBgznAABeBg1pAAE-AABEAAE0Bg5nAABeBg9HBg8pAAE-AAFUAADOBhGNBhBLAAAcBhFHBhEPAAAAAAAwAADSAAASBhJhAAEuBh7HBhmZBhNTAABiBhPPAAEKBhZJBhSNAAAMBhYnBhVLAABIBhXXAAAyAABwAAD0BhdjBhcnAADQAAD0BhlLBhgNAAAcBhkpBhjrAAFAAAFMAAFKAAEGBhoPAAEKBh6JBhrTAABiBhtXAAAyBh5nBh4LBhxNAAAcBhzjAAAoBh3pBh2rAAFAAAFcAAFUAABwAAD0AAAwBiTZBiKLBh_TAABiBiBJAABIBiJpBiEjAAGwBiGNAAAcBiIPAAEyAAA-AAH4BiSNBiNJAAAMBiRjBiQpAAGwAAH4AAEGAAE0BirjBikLBiXTAABiBihJBigpBibNAAAcBidPAAEyBifnAAAoAAD0AAH4BijPAAEyAAAwBiqJBipNBiopAAFKAAH4AAE0AADSAAE2BlMTBivhAAGCBkHHBjUnBjJJBi-jBi1NAADgBi3pAAF6Bi5LAAAoBi7lAABeBi9XAAAyAAFoBjApAAF6BjIZBjDLAABIBjFXAAAyBjHlAABeAAFoAAFUBjRZBjMpAAF6BjOjAADQBjQPAAEKAAFsBjTPAAEKAAAwBjWPAAEKBj4JBjnNBjaZAAAQBjejBjdlAAH2AAD0BjgXAAAyBjmlBjlpBjkrAAFAAAFcAAFUAAD0Bj3lBjyLBjrjAAEUBjtZAABIBjxpBjwrAAFAAAFcAAFUBj2pBj1rAAFAAAFuAABEAAD0BkGZBj9jBj8lAAAkAAD0BkFLBkANAAAIBkEpBkDrAAFAAAFMAAFKAAAoAAAwBkvLBkanBkRJBkMjAAAoBkOZAABIBkQlAABeAAE2BkXZBkUpAAF6BkWlAABeAAH4BkZNAAAIAAASBkmZBkllBkeJAABIBkgPAABqBkijAAAkBkkNAAAIAADeAAD0BkujBkrJBkqlAAEUAAD0BktPAABqAAAwAADOBlLNBk-JBk3jBk0nAADgBk2lAAH2AAD0Bk5ZAAAQBk9lBk8nAABeAADOAAE2BlKZBlFlBlCnAABeBlEjAAAkAAAoBlJpBlInAAF6AAD0AAH4AADSAAE0AAAEBrXNBnYDBlRBAAAYBlThAAD6BmfHBl0JBljjBlYnAADYBlapAAFKBliTBldXAACgBlfRAABiBlhlAAHeAAE-AAF6BllZAAB8BlpnBlopAAGyAAFUBlzTBlsXAACgBluRAABiBlylBlxpAAG8AAFUAAEMAAEQBmCnBl3pAAGyBl5LAAAUBl_TBl8RAABiBl-lAABeAAE-BmBPAAAAAABqBmWTBmFPAAAABmVZBmIXAACgBmOpBmLjAAHkBmNLAAAUAAAoBmQRAABiBmUlBmTjAAAkAAFsAAE-AAAwBmYLAAAUBmejBmdpBmcZAAHkAAHYAAF6AAAoBnXRBmylBmjnAABeBmlTAABiBmrjBmoJAAHeBmqpAAG8AAF6BmxZBmuJAAB8BmwpAAG8AAF6AAEQBnEZBm1JAAB8Bm5nBm4pAAGyAAH4Bm7TAABiBnDpBnCPBm_LAAAUBnBjAAHkAAAoAAHKAAF6BnWjBnJJBnIpAAFKAAH4BnLTAABiBnVPBnQnBnPLAAAUAAHYBnUpBnTLAAAUAAHYAAF6AAAwAAE2AAD2BpGBBoHTBncRAABiBn8lBnfhAACwBnnJBnijAAA8BnkZAACcBnmpAABGAAFUBnppAABGBnrLAAC8Bn3ZBnujAAAkBnyHBnxPAAAAAAFsBn2PBn1nAABeAAAoAACeBn7HBn6PAAAAAAAwAADSBn-XAAH0BoGpBoBnAAHuBoFHBoErAAFAAAFCAAGqAAE-BoxHBoapBoLlAABGBoNnAAHuBoPLAAC8BoVJBoSZAACcBoUjAAFKAAEQBoZRBoYPAAAAAABqAAAuBocLAAC8BomJBojjBoglAAA8BoinAADMAAF6BolZAACcAAFUBowjBovnBoqlAABeBouRBotPAAAAAABqAAE-AAF6AAHmBpDnBo0LAAC8Bo6JBo3jAADMBo5hAACwAADIBpCPBo9lAABeBpBXBpAhAACwAADIAABKAABqBpFhAACwAADIBqITBpJRAABiBp3lBpehBpNLAADCBpZHBpQpAAE8BpWjBpTJAAC-BpVPAAAAAACoBpYPAAAAAACoBpdPBpcXAAGEAAByAABcBp2HBprjBpmJBpjLAAEUBplPAAAAAACoBpoPAAAABpqZAAAkAAAwBptnAABeBpvPAAAABp1JBp0ZBpzLAABIAACoAAGIAAFwAAD2BqBHBqApBp_nBp8hAAE8Bp-rAAFAAAFCAAD0AAE-BqHXBqGPBqFhAAGEAAD2AABcAAByBrIHBqnnBqkLBqNhAADCBqVjBqQJAAAoBqSZAADQBqUPAAAAAAAwBqhZBqYlAABeBqgRBqbJAABIBqdpAABEBqfPAAAAAAFsAAAEBqjlAABeAAG0BqmPAAAAAABqBq1jBq0lBqzpBqsJAAFKBquhAAE8BqwPAAAABqyZAAAkAAAwAAF6AAD0BrHZBrEJBq5hAABoBrDRBq8XAACEBrCpBq_LAABIBrBPAAAAAABqAAF4AAAEBrGPAAAAAAFyAAEQBrWRBrRnBrQhBrNLAADCBrPXAAE4AABKAADIBrVXBrUhAAE4AADIAABKAAAEBuhpBsalBrbnAABeBsBTBrehAAG6BrgDAAG8Br6LBrtJBrkRAABiBrmBAABGBrsHBrpjAAEUBrrZAABIAAGIAAD2Br5ZBrwRAABiBryBAABGBr4HBr1jAAAkBr3rAAFAAAFMAAD2AAASBsAHBr9BAABGBr_RAABiAAB0AAE0BsDDAAG8BsVHBsGhAAE8BsOjBsNLBsKJAAEUBsMZAAAkAAASAAAIBsUZBsTJBsSLAABIAAAIAADgAAEQBsZLBsYhAAG6AADIAAAIBtanBsdDAAGyBtNHBs4RBshTAABiBsjhAAE8BsvZBsuLBsnBAAHuBspJAABIBsrjAADQBstrAAFAAAFMAAAIBs3JBsyBAAHuBs2jBs1LAAAoAAAIAAG0AAASBtEjBs7BAAHuBtDLBs-JAAAoBtAhAAE8BtCZAADQAAASAAB0BtMJBtHBAAHuBtLLBtKZAABIAAEMAAB0AAA6BtVTBtQRAABiBtSXAAF4BtUBAAHuAAByBtZLBtYhAAGAAADIAAAIBt8TBtdRAABiBthHBtgrAAFAAAFCBt1DBtsjBtlBAAAYBtrXBtqLBtpPAABwAABcAABgAAByBt0JBtvBAAAYBtzXBtyhAAGEAAD2AAByAAA6Bt7LBt6XBt5PAABwAAGoAAGqAABgBuajBuZLBuEDBuBJAAHgBuDZAAHkAAASBuSHBuRRBuIhAAE8BuMJBuLrAAFAAAF8BuQZBuPrAAFAAAF8AAASAAAuBuYRBuXPBuWhAADUAADIAACaAAAuAAAIBugJBufZBueLAABIAAAIAAEQAADgBvDTBukRAABiBvClBuvZBusLBupJAABIBurjAAAkAAFKBuunAABeAABEBvBJBu0LBuzjAAEUAAFUBu4DBu3nAABeAABEBu8HBu7nAABeAABEBvABBu_nAABeAABEAAB0AAASAAE-BvVnBvULBvHlAABeBvTRBvOJBvLZAABIBvNjAAAoAAFUBvSjBvRZAADQAAASAAFKAAE-AAAIAAF6B5eHBzvDBvaBAAAYByoRBwvVBveTAABiBv6lBvhXAAHUBvjPAAHaBvlhAAEuBvxZBvojAAAkBvwLBvrJAABIBvtNAAAcBvvpAAE-AAFKAABwBv5JBv2jBv1LAAEUAABwBv4nAABeAAESAAAwBwSNBv9LAAAcBwJZBwAJAAAMBwIpBwDjAAGwBwFPAAHaBwHXAAHUAABwAABGBwRjBwMPAAHaBwQJBwPXAAHUAABwAAAwAADoBwgZBwVPAAHaBwZjBwYpAAGwAABGBwfJBwcXAAHUBweLAABIAABwAAA8BwuJBwjPAAHaBwtjBwmXAAHUBwsLBwrpBwqrAAHWAADGAABGAABwAADoAAASBxflBwyTAABiBw0nAABeBxKLBxBjBw4JAAEUBw8hBw7pAAG6AAF6Bw-ZAAAkBxAPAACeAAAwBxJZBxEJAABIBxINBxHPAAACAAFyAADgAAEQBxepBxNXAAFoBxVjBxUNBxRJAAFKBxTZAAAkAAHYAAAIBxdZBxcJBxbPBxaNAABuAAAIAABqAAAoAAEQAAF6BxhTAABiByNLBx-NBxlhAADCBx1ZBxoJAABIBxsnBxrpAABEAABGBx0pBxvPAAACBxzrBxyjAAHiAAFyAAD8AABGBx9jBx4PAAACBx8JBx7pAAFKAABGAAAwAADoByIjByHpByGrByDJAAHWByFZAAHiAAASAADGAABGByMZByLJAABIAAA8AADoByfZByeNByTJBySPAABuAABqBydpByYnByXPAAGsAABqBycrBybjAAHiAAAoAAD8AABGAAAIBynjBymJBylNBykpAAFKAABGAAAIAAHYAADoBy6lBy5XBysTAACgBy0LByvNAACOByxnAABeByzpAAG4AAHwBy2pAAG4By4nAABeAAHwAACMBzuVBy_TBy-XAABKAACMBzXNBzGLBzFnBzEpAABEAABGAAAuBzWpBzPJBzKjAAFKBzOZBzNXAACQAACMAADoBzVZBzUnBzTjAADQAAAqAAAuAAHCAABGBztXBzmJBzlLBzkpBzdPAACeBzfZAABIBzjjBzinAAAoAAAuAADoAABGAAAGBzsjBzrZBzqnAADQAAAuAAASAAA8AABOAAAKB2lTBzyRAABiB0-lBz1nAABeB0jLB0OjBz5JAAEUB0DhB0ABBz9PAADUBz_pAAG6AAGyB0CVAAGCAAAKB0FZAAAkB0NNB0MPB0JBAAGeB0LVAAAIAAAKAAAwAAASB0eNB0RhAADCB0dZB0aBB0VPAAGeB0XJAABIB0ZVAAAIAAGgB0cVAAAIAAAKAAAsB0iZB0hJAABIAADYAAAsB09NB0wjB0tJB0qBB0pPAAA-AABaB0sVAAH2AAAKB0vZAAAkAAA0B08ZB07JB00hAABoB04BB03PAAAOAABaB06VAAAQAAAKAAAoAAAsAAAUB2KVB1tnB1aLB1DNAAAIB1RXB1GpAAF4B1IPAABqB1MJB1LBAAB-AABGB1QZB1PjAADQAAFKAAASB1VjB1UpAAF6AAFoB1ZBB1YpAAF6AAFoAABOB1cpAAF6B1kjB1jNB1gJAADgB1iZAADQAAA0AAAUB1sJB1rXB1qZB1pNAAAQAAAUAAFUAAFoAAHgB2DNB1wLAAAIB16ZB1zJAAAQB15BB14pB13PAAHOAABaAAGyAAD0B2CjB2BBB2AJB1_pAAFKAAGyAAA0AAD0AAAsB2JXB2ILB2HBAAB-AAD0AAAUAAGiB2kBB2jnB2eLB2PXAAB-B2dpB2SNAABEB2YjB2VJAAAoB2XZAADQAAASB2cJB2bZAABIAAEMAAA6AAE-B2ipB2hPAAHQAAA4AAE-AAGkAAAKB4TnB3aLB2plAABeB29RB2uNB2tVAAAcAAAiB2yBB2xXAACqAACUB24ZB21JAABIB23jAADQAAA8B28jB27JAAAoAAASAADoB3ZBB3MNB3FjB3CJAAAoB3EXAAC0AACUB3LZB3IpAABEB3KXAAC0AACUAAC2B3UjB3TXB3QJAAAoB3SZAADQAAASAACUB3YJB3XZAABIAAC2AADWAAAEB4SVB31RB3elAABeB3iBB3hXAAByAACUB3qZB3pNB3mJAAAMB3ojAADQAAEGAAAUB30JB3zjB3yNB3vhAADAB3xpAAFKAABGAAAUAADoAAA0B33lAABeB4RBB4GjB4FNB3-JB39PAAC4AABaB4EPB4DXB4CZAADQAAA0AACUAABaAAAUB4QJB4PXB4OZB4NPB4MNAAAOAAAUAABaAAC2AACUAAAqAAAEAAAiB5dVB4uRB4lNB4kXB4ZBAAByB4jlB4gJB4djAAA6B4fZAAAMAAAsB4ipAAE-AAGyAAD0AACUB4tXB4oBAAByB4slB4rpAAE-AAGyAAD0AACUB5MNB5LlB5KpB5JBB48jB41JAAFKB43hAAG6B45PAAHEB47ZAAAkAAAwB4-hAAG6B5IZB5FLB5CPAAGeB5EXAAC0AACUB5HPAAHEAABaAAAsAAAEAAGyAAAuB5cXB5bLB5alB5VjB5SJAAEUB5UZAAAkAAASB5ZZB5YJAABIAADYAAAsAAAuAAAUAACUAAAiB7KhB6rVB5iRAAEuB5kTAAGCB6qXB6JlB5sLB5pnAABeB5rPAADUAABUB6CDB5vnAABeB5_NB54JB5zjAAC-B51ZAABoB53pAAG6AAFUB5-jB57BAAAYB59ZAAAkAAHCAAAoB6BBAAAYAAAGB6IPB6FpAAG6B6HnAABeAAGyAABUB6pPB6MLAADUB6onB6fjB6WJB6RNAADAB6VBB6UDAAAYAAAUAAAGB6cBB6ZDAAAYB6bZAADQAAA0B6eZAADQAAHCB6nJB6iZAAD-B6mBB6lDAAAYAAC2AADoAAAqAAAuAABUAABSB7JXB7IPB61lB6wnAABeB6yTAAGEB60pAAG6AAF6B63RAAE4B65TAAGEB7HnB68LAADUB7GBB7BjB7ADAAAYAAAiB7FJB7EZAAD-AAEMAAAqAAAKAAAuAABUAAAyAABWCLdFCCsVB99DB7QTAAAiB9MlB7xRB7UBAAAKB7WnAAGkB7uHB7fNB7aLAAAUB7cpAAE-B7eXAAAyAAF4B7hpAAE-B7tLB7kPAAA4B7oJB7nXAAAyAAF4B7sZB7rXAAAyAAF4AAASAABEB7whAADsAACAB8PNB70hAADsB76HB73PAAAAB75XAAAyAAC6B8OBB8DjB7-JAAA8B8AZAADyB8CLAAAUAAB6B8FnAAD0B8NZB8ILAAAUB8MXB8LJAAB8AAAoAAC6AAEEAACAB9LLB8oJB8TPAAA4B8bBB8WjAAEGB8YZAABIB8anAAD0AAEEB8nHB8kpB8fjAAHgB8hhAADsB8jXAAAyAAC6B8mXAAAyAAC6AAGKB9KZB85jB8sBAADyB80HB8vPAAA4B8xpAAHkB8zXAAAyAAC6B84XB83hAADsAACAAACqB9JpB9CHB89PAAA4B8_hAADsB9BXAAAyAAC6B9EBAABGB9IXB9HPAAA4AAGKAACqAAFKAAASAAEAB9OhAADsB98pB9bHB9SPAAEKB9WZB9VrAAFAAAFaB9aJB9ZrAAFAAAFaAAAwB97BB9eRAAAKB9uZB9lLB9iJAABIB9knAAGyAAAuB9njAAHkB9tJB9sXB9rNAAB8AAEAAAC6AAAqB92JB91jB9yLAAHgB90NAAFKAAEAAAAkB96NB95LAAAUAAB6AAASAACAAAFeB_hHB_SlB-3RB-CBAAAKB-EpAAE-B-anB-HTAAAuB-JPAAEKB-ZLB-SJB-NNAABgB-PZAABIB-RjAAAoAAFUB-UNAABgB-YZB-XjAADQAAFKAAASAACKB-yLB-dPAAEKB-pJB-gZAABIB-ojB-jNAAA6B-lTAAAqB-nXAAAyAAF4AAEeB-xjB-wZB-tTAAEmB-vXAAAyAAF4AAAwAAFsB-2NB-1PAAAAAACKAABEB_FTB-6hAAGCB-8PAAEKB_AZB-_XAAAyAAC6B_EJB_DXAAAyAAC6AAAwB_RBB_IpAABGB_ONB_LPAAAAB_NXAAAyAAC6B_QXAAAyAAC6AAAEB_eRB_VBAAAKB_dpB_cnB_ZhAAE8B_brAAFAAAFaAAD0AAFeB_gXAAAyAAC6CCHBCA0lB_lRAAAKCATTB_ohAAGCB_8NB_xJB_sjAAA8B_uZAAAQB_wrAADGAAFcB_zLAAAIB_7ZB_2jAAHyB_4pAABGB_6rAADGAAHWAADSCASLCAHZCAAjAAHyCAGXCADpAABGCAFJAABIAAFKAAC6CARJCAKpAABGCAQjCANPAABqCAPnAAAoAAGsAAFUAAASAAE0CAtLCAshCAXnAADkCAfZCAaJAABICAcNAADCCAejAADqAADuCArjCAiNAADCCAqXCAlPAADUCApJCAopAABGAAGsAAASAACgAAEEAACiCAzNCAyXCAxrAADGAADEAACgAAEACBcTCA3hAAGCCBbpCBGLCA7NAAAICBBJCA-jAAHmCBAZAABIAAAkCBFZCBEjAAHoAAC-AAASCBUZCBTNCBKRAAAKCBSXCBNJAAAQCBPnAAF4CBRjAAHoAAAoAAC6AAE0CBaJCBZjCBYNAAFKAAE0AAAkAADSAAFeCBeRAAAKCCGXCBzLCByhCBxnCBkNAADCCBsZCBnJAABICBpjAADQCBrpAAGAAAFKCBwJCBvjAAAoAAAkAAASAAAuAACiCCFhCCEPCB9JCB4ZAAD-CB8jCB7pAAFsAAFeAAAkCCDjCCCnCCBZAADQAAB6AAAuAAAqAACeAACiAACgCCrhCCKTAAGCCCqRCCVlCCUXCCPnAABYCCTPCCSrAAFCAAH6AAGKAACgCCpPCCgZCCZJAAD-CCbLAADUCCfnCCejAADQAAEGAAD0CCojCCjLAADUCCnJCCmpAAFsAAFeAACYAAAkAAGKAAAEAACACLcRCIFTCGGlCDlBCDMNCCzDAAAECC1pAABGCC7JCC4jAAA8CC6ZAACIAAFUCC9LAAAGCC_XAABOCDHZCDCjAAEmCDGPCDFnAAAuAAAoAAFsCDLPCDKHAAAAAABMAAAwCDOpAABGCDajCDRDAAAECDXLCDUJAAAqCDWZAAEmAAASCDZnAAAuAABECDkJCDdDAAAECDhLCDgZAABIAAFUCDjnAAAuAABEAAFKCEpXCECNCDpDAACuCDrnAAAuCDxJCDujAABQCDwZAABmAAEeCD7PCD0LAABwCD2HAAAACD6ZCD5jAAEmAAAoAACYCEBHCEAZCD_jAAEmAAF0AAAwAAGKCEEnAAAuCEcLCERJCEOHCEJjAAAqCELZAABICENpAAFoAAFUCEQPAABwAAGKCETPAABwCEbZCEaHCEXjAAEmCEZpAAFoAAFKAAGKAAASCEgHCEfpAAFoAABECEkDCEjrAAFmAAFuCEoPCEnhAAGEAACAAAACCGFHCFaNCFDDCEuLAAAUCE2jCExJAADWCEzZAAEmCE1PAAAAAAAwCE4nAAAuCFCJCE7ZAAB8CFBpCE-hAAD6CFArAAFAAAFcAAFUAAAoCFPjCFKJCFHLAAAqCFJPAAAAAACKCFMZAAEmCFOPAAAAAAAwCFRnAAAuCFZZCFUPAAAACFYJCFXLAABIAACKAAF0AAEeCFwZCFdjAAEmCFppCFgnAAAuCFmLCFjJAABICFlrAAFAAAFMCForAAFAAAFuCFvJCFsLAABICFunAAAuAABEAAFKCGEJCF9pCF0nAAAuCF6LCF3jAAAqCF5rAAFAAAFcCF8rAAFAAAFuCGBLCGAjAAAqAAFUCGDnAAAuAABEAAASAAGMCIEpCHRBCGmNCGLDAAAECGNLAAAGCGTJCGQjAAFKCGSZAACIAAAkCGfZCGWnAAHwCGcHCGZXAABOCGbrAAFAAAFaCGejAAHsAAAoCGjHCGinAAHwAAFgCGlnAAHwAAFgCGonAAHwCHAZCGrjAAHsCG_rCGuHAAFACGwDAAAECG4LCGzJAABICG3PCG2hAADUAAC-AADeCG-PCG9hCG8JAAD-AAAoAAE0AAACAAFaCHQJCHPrCHEHAAFACHGDAAAECHKLCHJjAAHqAAAkCHOPCHNjAAFsAAAkAAACAAFaAAASCHtHCHoDCHlNCHWLAAAUCHYnAAGyCHeJCHbZAAB8CHdjAAFKAAAkCHkZCHhhAAD6CHjrAAFAAAFaAAFgCHnrAAFAAAFaCHqhAAE8CHsrAAFAAAFaCIDhCH-NCHxDAAD6CHzLAADCCH5JCH2jAAFKCH4ZAABoAAAkCH9PCH8nAAGAAAD0AACKCICPCIBXAAGEAAGMAAGKAACAAAFeCJ5DCJCNCIfnCIKLAAAUCIMpAAGyCIelCIVJCIQjAADYCISXAAGiCIUZAAB8AAFUCIXBAAD0CIdPCIaHAAAACIcXAAGiAAGMAABqAAFeCIhLAAAUCJBpCI8ZCIlJAAB8CIvBCIolAABGCIurCIrHAAFACItjAAHkAAAoAAFaCIzHCIyrAAFAAAF8CI7PCI6rCI5XCI4hAAD6AACAAAGMAAF8AABqCJAjCI_JAAFKAAHYAAEQAAF6CJgpCJFnAAGyCJZjCJYLCJNHCJKJAAHgCJMZAAHkAAASCJTBCJQJAAHgCJSZAAHkAAASCJVJAAHgCJXZAAHkAAASAAAICJfJCJeZCJdLAABIAAAIAAEQAADgCJ4nCJ3lCJyJCJxLCJmBAAD0CJsHCJpZAABICJrjAAAoAAFUCJuZAABICJwjAAAoAAFUAAAICJ2ZCJ1jAADQAAFKAAASAAFeAAF6CKzHCKCpCKBBCJ-lAABGCKArAAFAAAFaAAF2CKynCKnLCKmlCKbNCKaBCKRjCKKJAAAoCKMXAABOCKOPAAAACKQZAADQAAAwCKTXAABOCKZZCKWJAABICKYPAAAAAAFsAAFUAAF2CKhJCKeZAABICKgjAAAoAAFUCKlZCKkjAADQAAFKAAASAAFeCKxBCKwlCKvNCKsXAABOCKuPAAAAAABqAAAIAAFeAAF2AAF6CLbBCLWLCLJnCLIhCK5NAADCCLHXCK8lAAEwCLCZCK_JAABICLBpAAGAAAFeCLGjCLFJAAAoAAASAAAkAABKAADICLVpCLUXCLNlAABGCLThCLQNAABOCLSPAADUAACaAADIAABKAAF6CLaNCLZXAABOAABKAAAIAAF2AAAeCVZBCR0RCQ1HCOeDCMXlCLuVCLlTAAAECLnXAAByCLpPAABcCLrnAAD0CLtpAAE-AAF4CLwTAAAECLynAAD0CMGLCL9jCL2JAAEGCL4XAACqCL6PAACeCL8ZAADyAAAwCMFZCMAJAABICMENCMDPAAACAAFyAADgAAEQCMMjCMLpCMKPAAHEAABqAAF6CMWJCMPXAACqCMVZCMUPCMTpAAHEAAF4AABqAAEQAAAoCNbhCMaVAAD2CM8LCMdNAADCCMfXAACqCMvZCMupCMjPAACeCMlnAAGACMtrCMoJAABICMqTAAAECMsjAAHiAADgAAFaAAFeCM7jCMyPAACeCM6JCM5pCM2nAAAoCM4rAAHWAAFaAAFeAAASAAAkCM-TAAAECNGnCNDZCNCpAAGAAAFeCNFpAAGAAAFeCNSZCNRpCNMJCNLNAABoAAAICNQrCNPjAAHiAAAoAAFaAAFeCNajCNZJCNYpCNXNAAFKAAAIAAFeAAFgAAAkCNdTAAAECOdpCN4PCNhLAACeCNrjCNkJAAFsCNoZCNnrAAHiAAFaCNqVAABcAAHYCN3ZCN2rCNvVAABcCN1NCNyJAABuCN0nAAGsAAAoAAAIAAFaAAAkCOOZCONrCOKLCN9jAAHiCOHNCOAXAACOCOCnAABECOEJAABICOGVAAB0AAFyCOJJAABIAAC-COMXAACqAABwAAFaCOcJCObjCOarCOTLAAHWCOVNAAFKCOZVCOYXAAByAABwAAAIAAFaAAAkAAAwAAFeCPglCO1VCOiXAAByCO0TCOlnAAAuCOxLCOoPAABcCOsZCOrpAAE-AAGyCOwJCOvjAAAqAAAsAAAwCOzpAAE-AAGyAACUCPfTCO4nAAAuCPOLCPFjCO8JAAAqCO-XAACqCPAZAAEmCPENCPDPAAA2AAAwAAASCPNZCPIJAABICPMNCPLPAAA2AAGgAADYAAAsCPeNCPZJCPUjCPTPAAA-AAA4CPYZCPXPAABkAAA4AAAsCPdPCPcpAAHEAAGyAAA4AAAUAAAiCQ0nCQLLCQCTCPpVCPmhAAD2CPopAAF6AAFeCPvhCPsNAADCCPupAAGAAAFeCQBpCPyNAABECP6JCP1jAAAoCP3XAACqCP5ZAABIAAAkCQAZCP9XAACqCP_jAADQAAC-AAASAAFeCQIhCQFNAADCCQHXAACqAACUCQKXAACqAACUCQVVCQSTCQPhAAD2CQRpAAF6AAFeCQUXAAByAACUCQzTCQqZCQfhCQePCQbJAAD-CQdpAAGAAAFeAAA4CQppCQoPCQjjAADQCQnJCQmNAABkAAAUAAEqAAA4AAFeCQyJCQxjCQwNCQvpAAFKAAFeAAAUAAAkAAA0AAAiAAAmCRdDCRGlCRBVCRAhCQ7nAABYCQ9TAAAECQ_XAAGGAABSAABWCRFXCREhAAGGAABWAAAyCRchCRbPCRKLAADUCRMTAAAECRapCRTJCRQjAAFsCRSZAAD-AAAkCRVnAAGACRZZCRYXAAGGAABSAAFgAAFeAABUAABWCRzPCRyhCRxXCRqnCRjTAAGECRllAAEwCRnLAADUCRppAAGAAAFeCRsLAADUCRwpCRvlAAFoAAAmAAGyAABSAABWAABUCVYVCTJTCR4hAAGCCTIHCS_lCR-DCR9XAABKAAC6CSWnCSBPAAHKCSPJCSOLCSFjAAAoCSHNAAAICSNXCSKpAAF4CSMZAABIAAFUAAC6AABaCSVZCSSjAADQCSUpAAF6AAFsAAAwCSqNCShJCSejCSbPAAA-CSdXAAGUAAC6CSgZAAAQAAAsCSjLAAAICSpZCSojCSnXAAHMAAC6AAAoAAA0CS0ZCSzLCSwjCSvXAAHMAAC6CSyJAABIAADYAAAUCS-JCS9jCS8LCS5PAABACS7XAAGuAAC6AAAUAAAsAAASCTHXCTCDAABKCTGnCTFpAAF4AAFeAAAmAAC6AABWCVXDCUWlCT3HCTkLCTVNCTQPAAACCTShAADCCTUXAACOAAC6CTdJCTYjAAEGCTaZAABICTcnAAD0AAEECTjZCTgjAADyCTinAAD0AADuAAASCTmnAAD0CT2NCTvjCTsJCTrPAAA-AAECCTuZAADyAAB6CT1ZCT0JCTzPAABuAAECAAAoAAEEAAEACUVXCUUPCUThCT8LAADUCUGZCT_nAAD0CUFNCUCJAABoCUEjAADyAAAoAAEACUInAAD0CUSjCURNCUQJCUNpAAFKCUPrAAFMAAFAAAB6AAEAAAEEAABWAABUAABSCVWXCU5LCU0HCUbNAACOCUpZCUeJAABICUijCUhnAADQAAAuCUopCUnnCUmhAAGAAAC-AAAuAAFKCUzjCUyJCUxpCUuPAACeCUwnAAAoAAAuAAFeAAASAAAkCU4hCU3PAADUAABUAABWCVNZCVMpCVLnCVKPCVHJCVGNCVBjAADQCVDhAABoCVFHAABuAABWAAEACVJjAADQAAAqAAECAAAuAAFeCVVJCVUpCVTjCVSNAAFKAAEAAAAkAAFeAAB6AAC6AACWAAAeAAAaCqWFCgZVCYWHCVfPAAEKCYVLCXanCWJDCVkNAAAUCVmTAAAiCV2RCVplAAGkCVxJCVubCVtXAAAyAACyCVwpAAGyAAFeCV1ZCV0XAAAyAACyAAASCWEJCV5pAAGyCWDbCWAlCV9ZAAFgCV_jAAAoAAFUCWCXAAAyAACyAABiCWIZCWHXAAAyAACyAAASCW9RCWMBAAAKCWilCWPpAAE-CWZJCWSjAAAoCWUrAAFCCWYZCWXbAAFgAAAYAAFUCWbNAABgCWhZCWgjCWfbAAAkAAAYAAFKAAASCW8bCWtJCWqTCWnjAAAoCWpZAAB6AADyCWsXAAAyAACyCW7ZCW0pCWxTAAF6CWzXAAAyAACyCW6jCW3TAAEECW5XAAAyAACyAAFqAAAwAAAYCW_XAAAyCXZTCXCpAAF6CXYlCXXBCXGNAAAICXQJCXPbCXKZAAFgCXMrAAD8CXOjAAAoAAFUAAC6CXWZCXVjCXUbAAAkAAC6AAFKAAASAAFkAAFoAACyCXcXAAAyCYUpCX9RCXgBAAAKCXyJCXnjCXkDAAHgCXmlAAE-AAD0CXxZCXqhAAE8CXwTCXtbAAB6CXvlAAE-AABeAACyAADQCX8jCX1hAAE8CX7ZCX4lAAE-CX6bAAGwAABeAAAwAAFGCYTTCYAhAAE8CYKJCYJlCYEjAAHmCYGBAABGCYIDAAAiAAFkAAEwCYSlCYRZCYOBAABGCYQDAAAiAAFkAAAwAAEwAACyAAFYAAB2CdmDCbBnCYaTAAAiCZMBCYdlAAD0CYvLCYgNAAAUCYiRAAAKCYubCYpJCYmZAACYCYojAAAoAAEmCYtZCYsjAAEeAAEWAAASAABiCZJbCZINCY9ZCY0hAACwCY2JAACcCY8XCY5RAAAKCY7jAAEeAAAqAACyCY_hAACwCZHJCZCjAADYCZGXCZFRAAAKAAEmAACyAABIAABCCZLRAAAKAABiCambCZ1RCZQlAAGkCZiLCZZJCZUZAAGYCZWjAAAoCZYhAAEuAAE2CZbNAAAUCZhZCZejAAGSCZgPAAA4AAA-AAASCZkhAAEuCZ0PCZzNCZsjCZpJAADYCZrZAAGSAABICZyZCZvJAAAMCZxpAAGyAAFOAAE2AABCAAB2CaPLCZ4NAAAUCaCJCaBhCZ8jAAAoCZ-lAAEaCaAZAAEoAAEmAACsCaOZCaHlCaGhAAEaAACsCaNjCaMXCaLhAAEgAACsAACqAAEWAAASCalhCaSlAAEaCacjCabNCaWJAADYCaaXCaZZAAEcAABIAACqAABCCakJCajXCaiZCahNAABoAABCAAEmAACqAAAqAACsCbARCaplAAGkCatLCaspAAGyAAFeCa_PCa-hCa3jCayJAAGgCa2XCa1ZAAEgAABIAAB-Ca9XCa8JCa7ZAAD-AAAkAAEUAAB-AACAAAB2AABiCbtBCbYLCbFRAAAKCbHTAAAiCbXlCbWbCbLhAAEICbPJCbOpAABGAAFYCbRNAAAUCbVjCbUZAAAkAAASAADAAABiAAAuCbsNCbllCbcRAAAKCbeTAAAiCbkbCbhhAACwCbjpAABGAAFYAABiCbrbCboRAAAKCbqTAAAiAAAuAABeAABCCdPbCcULCbxTAAAiCcDRCb2lCb1pAAE-AAFYCcCXCb_JCb6ZAAGYCb-pCb9jAAHgAADQAAFYCcBPAAA4AAGQAACyCcTlCcShCcLJCcIjAAEqCcKZAAEoAADQCcPjCcOrAAHAAAEiCcRNAAAUAAFEAACsAAAuCdONCcxlCcgRCcdJCcajAAA6CccZAAAMAADQCcfpAAE-AAFYCciTAAAiCcwhCcrjCcmJAAC-CcqXCcprAAHAAAEiAACqCcvZCcuJAABoAAAoAADQAACsCdNXCdMPCc_JCc6ZCc3RAAAMCc5TAAAiAAAuCc-jCc9pAAFKAAFYAADQCdBTAAAiCdLRCdEhAAEuCdKpCdJZCdIjAAGwAAAoAABIAAFYAAAuAAB2AAGOAABCCdllCdaLCdTTAAAiCdZXCdYRCdXpAAE-AAFYAABiAAB-CdkNCdjXCdgRCdfpAAE-AAFYCdiTAAAiAABiAAGMAABCAABeCfqBCelLCecTCeLnCdsNAAAICdupAAF6Cd6JCd1lCdyRAAAKCd0PAABqAAGaCd5bCd4PAABqAAGaAAFeCeKZCeBlCeAjCd_hAADqAACkAAFKCeJbCeERAAAKCeIXCeHPAABqAAGaAACGAAFeAAASCebpCeOlAABGCeabCeVJCeSRAAAKCeUPAABqAAGaCeXNAAAICeZPAABqAAGaAABeAAFYCekXCefRAAAKCejbCeihAAEIAACkAABiAACGCfpNCfoPCfHJCesbCerhAACwAACkCe6lCevRAAAKCe5TCeyjAAA8Ce0rAADGCe4ZCe3hAABoAACkAAFcAABiCfGXCfFnCfCTCe_jAADgCfBpAAF4AAFeCfERAAAKAABiAABeAACGCfZlCfKRAAAKCfYhCfNbAACwCfXTCfQrAADGCfSpAABGCfWjCfVZAADqAABIAAFOAABiAACkCfdbCfchAACwAACkCfnXCfmnCfhRAAAKCflTCfkpAAF4AAFeAABiAABeAACGAAB2AABCCgYbCgXXCgWPCgVhCfwRAAEuCgUTCgBnCf0LAABqCf6jCf3JAAFyCf5ZAAG2AABICf8pAAF4CgAJCf_ZAAD-AAFUAAFOCgDLAABqCgPjCgONCgJJCgIlAAC-AAD0CgNlCgMZAAAkAABIAAD0AABCCgTJCgSZAAD-AADQAAAoAAAEAACkAAGaAACGAAAYCqVTCnORCjPnCiQNCg1DCggLAAAUCgilAAAuCgkpAAGyCg0bCgrJCgoZAACCCgqjAADYAAFUCgzPCguBAAAECgyZCgxjAAEEAAFOAABIAAB2AAFeChXBCg4pAAHwCg6LAAAGChKJCg9lAAAuChJbChAZAACcChEHChDPAAAAAAB2ChIPChHXAABOAACGAAB2AAFeChWPChNHAAAAChPlAAAuChVbChUZChTXAABOAACGAABIAAFeAAB2ChxHChuLChbpAABEChdlAAAuChtbChmjChhJAAAoChjPAAAAChlZAAEEAAAwChsZChpJAAB6ChrPAAAAAAFqAADyAAAYChwPAAAAAAB2CiPbCh0lAAAuCiGjCh9JCh4LAAAoCh8PCh7XAADiAACGAAB2CiFPCiEXCiBLAABwCiDhAAE4AACkAACGAAGaCiOZCiNPCiMXCiLhAAE4AACkAACGAAGaAADyAAAYCjOLCi_pCiUlAAAuCiWDAAGyCiuHCihJCiajAAAoCicBAAHwCigbCifZAAB6AADyAAAYCitZCikBAAHwCisbCinXAAF4CipjAAEECirrAAFAAAFMAAAYAAASCi2JCixBAAHwCi1bCi0XAAF4AACGAAAYCi-ZCi5BAAHwCi9bCi8XAAF4AACGAAAYAAASCjBlAAAuCjNbCjIJCjFZAAB6CjHjAAAoAAFUCjMZCjLjAAEEAAFKAAASAAFeAABCCldNCjyBCjTLAAAGCjjJCjalCjXjAAA8CjZpAABGAAFYCjibCjdZAACcCjhjCjgpAAFKAAFYAADQAABeCjxpCjmlAABGCjwPCjvbCjqHAAAACjsDAAAECjuhAACwAACkAABeAAB2AAFYCkmHCkHDCj2LAAAUCkCJCkBpCj6jAAFKCkAZCj9hAABoCj_PAAAAAAB2AADQAAFYCkGpCkFPAAAAAAB2AAFYCklpCkklCkXJCkMjAAFKCkWZCkPhAABoCkRPAAAACkVLCkUbAAB6AAAYAAB2AADQCkZPAAAACkjbCkchAAE8CkiZCkhLCkgrAAFAAAFWAAB2AAAwAAAYAAD0AAFYClWbClHDCkyJCkrZAACCCkxjCkulAADWCkwpAAFKAAFYAADQClAPCk1XAACuCk_pCk-lCk5LAAAUCk9ZCk8jAAAkAAAoAABIAAGOAAFYClGjClFlClELAAAUAAB2AAGQAAFGClVlClUhClPJClMjAAC-ClOZAABoAADQClTPClSXAAE4AACGAAGaAACkAAD0ClclClbDClaXAACuAAGMAAAYAABeCnNLCnMpCmZJCl0lCljjAAAqClpHClmBAABGClorAAFAAAFWClrBAABGClxbCluXAAFoClwZAAB6AADQClzXAAFoAAGMCmGHCl9DCl4jAAHgCl8bCl7ZAAB6AADQAABeCmFbCmEBCmBjAAHqCmDZAAB6AADQAAD0AABeCmQBCmJDAAAECmPbCmMjAAHqCmOZAAB6AADQAABeCmYbCmXDCmUjAAHgCmWZAAB6AADQAAD0AABeCmrHCmqjCmnlCmeBAABGCmgXAAFoCmmZCmjbAAAkCmlrAAFAAAFWAAASCmprAAFAAAFWAAFECnLjCm2lCm1ZCmwbAAAkCmyBAABGCm0XAAFoAAGMAAASCnCBCm5DAAAECnBZCnAbCm_XCm-PAABwAAGaAACGAABeAAASCnKbCnJDCnIPCnHXAABwAAGOAAGQAAD0AABeAAFEAAFYAABCCqUbCpXlCogDCntNCnenCnVLAAAUCnXBAAD0CnZhAAEYCndHCncPAAAAAAB2AAD2CngLAAAUCnspCnjBAABGCnpHCnmhAAE8CnoPAAAAAAB2CnrhAAG6AAD2AAFYCoHpCnwnAAGyCoGLCn_JCn6HCn1jAAHgCn3hAAE8Cn5rAAFAAAFWCn8BAABGCn-hAAG6AAD2CoBhAAG6CoFZCoEjAAAkAADAAAASAABCCofLCoenCoZJCoMBAAD0CoSHCoPZAAFgCoRjAAAoAAFUCoYXCoVZAAFgCoXjAAAoAAFUAAByCodZCocjAAAkAAFKAAASAAFYAABCCpWBCpDNCokpAABGCoqJConjAAA8CopZAACcAAFUCo6PCo5nCouHAAAACo0LCoxrAADGCozXAABwAACGCo4ZCo3hAACwAACkAABIAAFYCpCjCo9hAACwCpBHCpAZAAAkAAAwAACkAAFsCpVLCpGpAABGCpOjCpNnCpKJAAAoCpMZAAAkAAASAAFYCpUJCpTnCpSZAAFgAAFUAAFYAAFKAABCAACmCqTnCpiDCpfNCpcLAAAUCpepAAGyAAE-CphpAAGyAAE-Cp4HCp3pCpqNCpnLAABECppPAAAAAAB2Cp2LCptXAAF4CpxjCpwrAAFAAAFCCp1ZCp0rAAFAAAFCAAEMAABCAAE-CqSBCp_LCp-XCp9pAAF4AAE-AACGCqRNCqQPCqJJCqEZAACcCqIjCqHpAAFKAAE-AAEMCqPZCqOpCqNXAAF4AACGAAE-AABIAAB2AABCAACmAAE6AAAeAABsC3ODCypBCuwHCstTCrcVCqdRAAAECrRLCq6nCqhPAABqCqjXAABKCqlhAADICqvJCqojAAAoCqubCqrZAACYCqtlAAD0AAEOAAC6Cq5ZCq4bCqzNAAAICq1jAAEeCq3pAAF6AAFKAAC6AAAwCq8PAABqCq-XAABKCrAhAADICrQlCrJJCrEjAAEGCrIZCrHbAACYAAC6AADQCrPZCrOjCrNbAAAkAAC6AAFGAAAwAAEwCrVnCrUPAACaAAB2CrXhAADICrbNCraPAACaAAB2AABCCreRAAAECsClCr3LCrinAAD0Cr2bCrlPAACeCrrJCrojAAEGCrqZAACYAADQCr1jCryhCrvNAAE0CrxZAAAkAAASCr0ZAAAkAAAwAAFGAAAeCsBbCr6nAAD0CsApCr9hAAG6Cr_PAAHEAAB2AAFYAAAeCssbCsrnCsWLCsLNCsIXAACOCsKpAABEAAE-CsRjCsOJAAAoCsQZAAEeAAASCsVJCsUZAACYAAEMAAA6CsijCshNCscJCsbPAADeAAB2CsgPCsfpAAGsAAE-AAB2AABCCsqJCspZCsoPCsnNAAAOAABCAAB2AAEMAAFIAAE6AAAeCt1LCtUnCs7NCs0RCszVAAB0AABsCs6bCs3lAAD0Cs5XAACOAACyAABiCtFRCtEVCs_lAAD0CtBPAABcCtDXAAByAACyAABsCtHlAAD0CtTbCtOJCtLjAAAoCtNZAACYAAEmCtSZCtRjAAEeAAEWAAASAABiCt0VCtZRCtYXAAByAACyCtzXCtylCtnjCteJAAEGCtgNAACOCtmZCtlpCtkbAAAkAABiAAFYAAASCtpNAACOCtxJCtwZCtvpCtubAACYAABiAAFYAADQAAFEAAAuAACyAABsCuvVCt6RCt5XAAByAACyCuUnCuTbCt-lAAD0CuSXCuJjCuIPCuHNCuEJAADeCuGZAAEeAABIAABCAAB2CuRJCuQZCuPPCuONAAAOAABCAAB2AAEmAAAqAACyAABiCuubCujjCuiNCuhlCucJCubPAAA-AAB2CugpCufPAAHEAAB2AAFYAAAuAABCCutJCusXCurZCuqNCupPAAAOAAB2AABCAADQAACyAAAoAABiAABsCyOVCwznCveTCvFLCu2RAAAECu4pAAF6CvEhCvBjCu8JAAAoCu-bAAF-CvAlAAD0AAFeCvDPAABqAABUAABWCvdhCvIRAAAECvKpAAF6CvSjCvNZAAG2CvRJCvQNAADgAABCAABICvcJCvVlAAD0CvbXCvaPCvZZAAD-AAFUAABUAABSAAFOAABWCwILCvrRCvilAAD0CvqhCvlbAAEuCvnNAAB0CvpPAACoAAAAAABWCwHXCwGbCv7ZCvwJAACYCv0NCvzhAAGcAABWCv2jAAEeCv6pCv5lAAD0AAEWAAFKCv_NCv-hAAGcAABWCwFJCwCjAAAoCwElAAD0AAEmAAASAABiAABSCwyPCwxhCwaRCwNlAAD0CwPbAAEuCwVJCwSjAAFwCwUZAAD-AAAkCwZjCwYZAAGIAABIAAEUCwwbCwdlAAD0CwvXCwqJCwhZAAD-CwpjCwoNCwlpAAFKCwnrAAFMAAFAAABCAAEmCwujCwtZAAEeAABIAAAqAABSAABiAABWAABUCxdLCw4TCw3PAABqAABUCxcXCxDRCxCpCw9lAAE-CxBbCxAhAAEuAABWAABeAAFYCxbpCxabCxNJCxKjCxJlAAEGAAAuCxMZAACYAADQCxRNCxQhAAGcAABWCxZjCxYPCxXhCxWlAAG6AAAuAABWAAAAAAFEAABiAAFYAABSCyNpCyMPCxnRCxilAAE-CxmbCxlhAAEuAABWAABeCx1JCx0hCxvbCxsjAAFsCxuZAAD-AADQCxxjAAFsCxzZAAD-AADQAABWCyLNCx-bCx9hCx6lAAG6Cx8TAAF-AAAuAABWCyKlCyJXCyIZCyHTCyGhCyFjAAG0AAAoAABWAABiAABIAABSAABeAABCAABUAAFYCyoTCyRRAAAECydlCycPCybbCyahCyXnAAD0CyZpAAG6AAFYAABWAAAeAABUCynbCymnCylXCykPCyjpAAF4AAE-AABUAAAyAAE6AAAeAABsC2VHC1cTCzxVCzQnCzFLCywNAAAICyyXAABKCzERCy1lAAAuCzDbCy4PAABqCy-JCy7jAAAoCy9ZAAB6AADoCzCZCzBjAAEEAAA8AAASAAAaAABOCzHXAABKCzPRCzKlAAAuCzObCzNPAACaAAB2AAAaAACMCzmLCzTNAAAICzllCzWXAABKCzkRCzbJCzapAAE-AAFYCzjjCzibCzfhAADICzhZAAAkAAASAAAaAAFEAABOAADmCzwNCzvlCzupCzrRAAE-CztXAABKAACMAAFYAADmAABCC1bbC0olC0NLCz4nCz3RAAAuAAAKCz6XAACgC0MRC0DjCz-JAAAqC0AZAAAkC0CPAACeAAAwC0HJC0GZAAB6AADQC0LNC0KPAAACAAFGAAFEAAAKC0RnC0QRAAAuAAAKC0nNC0cjC0ZJC0WhAAC-C0YpAAFKAAFYC0bZAAAkAABIC0mJC0lZC0ghAABoC0kRC0jPAAB4AAB2AAAKAADQAAAoAABCC1aRC1ZnC1GLC07NC0uPAAACC0wXAACOC02ZC0zJAAB6C01pAABEAABGC06jC05JAAAoAAAwAADoC1BjC0-JAAAoC1AZAAEEAAASC1FZC1EJAAB6AAA8AADoC1YNC1RjC1MJC1LPAADeAAB2C1QPC1PpAAGsAABGAAB2C1XZC1WJC1VPAAB4AAB2AAFQAADoAABCAADmAAAKAAAaC2URC2TVC1mlC1lXC1inAAGqC1kpAAE-AAFYAACyC2SbC1_LC1-nC1tNC1sXAACOAACyC13JC1wjAAAoC12ZC1zPAACeC11XAAFSAACyAADoC19ZC18jC17XAAFiAACyAAA8AAASAADmC2RnC2KJC2JNC2EZAAAMC2IjC2HPAADeAAB2AADoAABCC2QZC2PjC2OXAAFiAACyAAFQAABIAADmAAAaAABsAACSC3NbC2mRC2flC2ehC2bVAAEuC2dXAAE4AAAyAABWC2lPC2khC2jXAAE4AABSAABWAABUC3ClC3BTC3AXC2_PC2-hC2tpAAG6C2vLAABwC29nC24JC21jC20NAAC-AABCC23ZAAD-AAFUC28jC27ZAAAkAABIAAFOAAFYAABWAABUAABSAACSC3MVC3LXC3KTC3JnC3IpAAF4AABGAADmAACSAABSAAAKAAAaAAAg"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0078
