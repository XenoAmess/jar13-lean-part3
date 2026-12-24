module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1463

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1920, 832, 1472, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [66], [129], [257], [258], [136], [132], [260], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49206, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨461, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨411, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨771, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50376, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨664, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨541896, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542214, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295598, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296454, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1192, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12672, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨62792, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨308552, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨304384, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨14664, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨36936, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2309, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨13608, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨41734, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨209664, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨20520, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨198184, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨22040, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24677, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨218624, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨38112, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2206, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197248, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨217136, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592000, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233552, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨655366, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25392, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨40965, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24627, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428544, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362624, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20915, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨1331, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨196995, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨626688, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨2248, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨853, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨696323, ⟨[(1,6), (2,6), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨657667, ⟨[(1,6), (2,6), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21168, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨20965, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨43523, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1381, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨197077, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨25000, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨221616, ⟨[(2,7), (3,7), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨589896, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540726, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22710, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨196632, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2566, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨656072, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692864, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨546944, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨697088, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨656133, ⟨[(1,6), (4,6), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨330824, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199240, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨328832, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2387, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨26976, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨543027, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨551168, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41416, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨234245, ⟨[(1,6), (4,6), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296197, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233478, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37510, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37253, ⟨[(1,6), (4,6), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543280, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692248, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨655440, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨208899, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨542888, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26797, ⟨[(1,6), (4,6), (0,7), (3,7), (0,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨548869, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27189, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨692611, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨655819, ⟨[(1,6), (2,6), (0,7), (4,7), (0,8), (1,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41675, ⟨[(1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12931, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨304643, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨14469, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨589854, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨219744, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨36894, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22752, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨27235, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨631168, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨221227, ⟨[(1,6), (2,6), (0,7), (3,7), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨211461, ⟨[(1,6), (4,6), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨223789, ⟨[(1,6), (4,6), (0,7), (3,7), (2,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨37331, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590213, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21222, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨592155, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨630811, ⟨[(1,6), (2,6), (0,7), (2,7), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨217190, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨43163, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602195, ⟨[(1,6), (2,6), (2,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602117, ⟨[(1,6), (4,6), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨245806, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221992, ⟨[(0,7), (3,7), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14547, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨49581, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨604416, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25259, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨49973, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341248, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨696728, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨787656, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14877, ⟨[(1,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨12315, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨297520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393318, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨197862, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨352640, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨246918, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789040, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨425990, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196686, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨606248, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨21787, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨607515, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨673027, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨50437, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541957, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨413720, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨348160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨13541, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨1638, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨12365, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨718, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨327720, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨658480, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨547352, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299048, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨300568, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨37661, ⟨[(1,6), (4,6), (0,7), (2,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨223459, ⟨[(1,6), (2,6), (3,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨13080, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨41043, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26115, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787974, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591406, ⟨[(2,6), (4,6), (0,7), (3,7), (2,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13867, ⟨[(1,6), (2,6), (0,7), (3,7), (2,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨787717, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591149, ⟨[(1,6), (4,6), (0,7), (3,7), (1,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨798765, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197931, ⟨[(1,6), (2,6), (0,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨198864, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨693800, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨656992, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296528, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426064, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394499, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨417795, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨671792, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨50515, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14923, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨50334, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541854, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25755, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨548947, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542035, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨549320, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541101, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨799955, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨799877, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787795, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294966, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨607360, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨591030, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197808, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨672920, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨394392, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨198987, ⟨[(1,6), (2,6), (0,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨303920, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨328368, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨590470, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606896, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨693424, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨632104, ⟨[(0,7), (3,7), (1,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨329240, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨414083, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨363032, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨418560, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨426757, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414336, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426696, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58192, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨406659, ⟨[(1,6), (2,6), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨50694, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨247368, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360520, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13491, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨3126, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨673280, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨607768, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨303528, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨27653, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨295341, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303787, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨631427, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨297128, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198790, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨239747, ⟨[(1,6), (2,6), (0,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44083, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592936, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39976, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39448, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42336, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨800072, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428184, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591072, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590544, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788048, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37584, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨800331, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (2,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341507, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨343045, ⟨[(1,6), (4,6), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨396368, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨343123, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨197453, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨393896, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨13013, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨15405, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨361168, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨340069, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨42595, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210533, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨235104, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210224, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨208981, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨246992, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360915, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨303155, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨549579, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545488, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328115, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨631987, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨295733, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23624, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨299696, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [132]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨211280, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨632363, ⟨[(1,6), (2,6), (0,7), (3,7), (2,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨212021, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨199726, ⟨[(2,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BPGVAcTdAOenAAFXAAAWAExPAB2TAA9JAAKLAAAyAAMHAAAQAAUNAAPfAAFmAARhAAGMAATlAAHoAAE8AAWhAAGMAA8lAAZjAAFkAArFAAcDAAAUAAkRAAfBAAEuAAhZAABWAAjbAACCAADAAAmZAABWAAqbAApBAADGAAGWAAAoAAtZAABWAA1bAA0DAAxBAAFOAAzRAACCAAAwAAEiAA7BAA6DAA5RAAAIAAAoAAEiAAE4AAE8AA_jAAHAABHNABCHAAASABELAACAABGhAAGMAACOABJhAAGMABfFABcfABNDAAAUABVRABQBAAEsABSbAACCABUZAABWAADAABbBABYbAABcABaZAABWAAIgAACmABeZAABWAABUAB1DABiZAABWABubABtHABmLAAAcABsfABpBAAFOABrRAACCAAAwAABUAACOAB0HABzBAByRAAAIAAIgAAIKAACOAAACADQNAB5HAAASAB7LAACAAB9hAAGMACnJACQRACFBACCDAAF-ACEFAAEuAACQACHbAACCACJjAAC-ACLZAABWACPDACOFAAACAADkAADAACcDACTjAAC-ACZbACWBAAF8ACYFAAACAAAwACbZAABWAAA4ACmFAClBACgbAADGACijAAC-ACkZAABWAAA4AAAIAACQADPlAC8RACxBACsFAAEuACwDACvjAAEqAACOAACQACzbAACCAC1ZAABWAC7DAC6FAC5jAABYAACOAAEQAAESAC-ZAABWADObADHFADCBAADGADGDADFjAABYAACOAAAIADNBADMDADLjAAFuAACOAACQAAAwAAFKAAE8AEwJAEFHADULAAAcADWjAAGSADwFADlBADaRAAEuADcbAADGADkfADfhAAGMADhDAAF2ADjZAABWAAA4AAAsADnDAAF4ADphAAGMADvRADsbAACCADuZAABWAADAAAAIAEEDAD7RAD0bAACCAD2BAAAGAD4hAAGMAD6ZAABWAADkAEDBAD-bAAF6AEAhAAGMAECZAABWAAA4AAAwAACQAEHhAAGMAEvjAEKLAAFwAEulAEbRAESBAEPFAAEuAERDAAEqAACQAEUbAACCAEWZAABWAEaDAEZFAABYAAE4AAF0AElDAEeFAABYAEkBAEhbAAFuAEjZAABWAAAoAAAwAEtBAEsFAEpbAADGAErZAABWAAAoAACQAAAIAAE8AACgAABMAJJTAE0jAAHAAHcfAGFNAE4LAAAKAE6JAAFmAFcFAE9DAAAUAFJBAFARAAEsAFCbAABcAFIZAFFhAABsAFHHAAAqAACOAAAgAFThAFMHAACIAFOZAABsAFSRAFRbAACCAAESAAAGAFbRAFaHAFXbAACCAFZZAAAqAADAAACOAABqAFwhAFfZAABsAFhHAACIAFpbAFkRAACCAFoBAFnDAAFOAABGAAAwAFvBAFuDAFtRAAAIAAAgAABGAADUAGEHAF7RAF0bAACCAF6DAF3BAAAIAF5ZAAAqAADUAAHQAGDBAGCDAF_bAAFOAGBZAAAqAAAgAAHQAAAwAACOAGzFAGIDAAAUAGeRAGLBAAEsAGdHAGUJAGPZAAA-AGRbAACCAGThAAHCAADAAGchAGXLAAEkAGZZAABsAGbbAACCAAEAAAFeAABuAGyHAGphAGiZAABsAGkJAAHCAGoBAGnbAABcAAAgAACmAGxJAGsZAAA-AGwBAGvbAABcAAAgAABqAAFeAABuAHbHAHIJAG3ZAAA-AG5hAAHCAHBbAG8RAACCAHADAG_BAAFOAAAwAAHQAHHBAHGDAHFRAAAIAAAgAAHQAADUAHahAHLLAAEkAHZDAHOZAABsAHUbAHRBAAFOAHTRAACCAAAwAHYBAHXRAAAIAAAgAADUAAACAAFeAABuAIkHAHnhAHgLAAEkAHiJAAHCAHmlAHlZAAEyAABSAACcAIHDAH0JAHvBAHsRAAAIAHubAAFOAAAsAHxFAAAUAHzZAAA-AABSAIGNAH3FAAAUAH_bAH6LAACAAH8BAAFOAH-RAACCAAAwAIFBAICLAACAAIERAAAIAAAsAABcAAFeAIjFAIWBAILRAAEuAIVZAIOLAAA6AIQJAAA-AIUlAITbAADGAAAsAABkAABSAIaJAIZZAAA-AABSAIiNAIhbAIeLAACAAIgRAACCAABqAAHSAAFeAAHQAJINAJFlAI2FAIpDAAAUAIvBAIsRAAEuAIubAADGAAAsAIxJAAHoAI1bAI0RAACCAAAGAAD0AI4JAAHoAJEDAI_bAI8BAAFOAI-RAACCAAAwAJDBAJCRAAAIAAAsAABcAABGAJHLAACAAAHOAABuAL1fAKiNAJNLAAAKAJzJAJQjAAC-AJiBAJXRAJUDAAFyAJWFAAEsAACQAJhhAJebAJbDAAFMAJdFAABcAACQAJgZAABsAAAgAABKAJyhAJlZAABsAJtDAJoFAAACAJsRAJrbAACCAADUAAAwAJxRAJwbAACCAADQAAAIAABKAKhHAJ2hAACIAKMRAJ5bAACCAKDFAJ8BAAEsAKCjAJ_DAABYAKBZAAAqAADQAABKAKLjAKKDAKHBAAEqAKJZAAAqAADUAACQAABKAKgjAKbBAKUFAKRbAABcAKTZAAAqAAAgAKaDAKXbAAByAKZZAAAqAAAgAACQAKfDAKeFAABYAAAwAAAIAABKAAAQALOFAK1BAKmRAAEsAKobAABcAK0HAKzJAKyZAKtLAAA6AKvjAAC8AKxhAABsAABKAAAgAABMAABuALNJALADAK5LAAAAAK_HAK8jAABYAK-hAADWAABKAABuALMHALHZALEhAABsALGjAAC8AABKALLRALKbAACCAADQAAAIAABuAABMAL0HALzJALgjALTZAAC8ALbBALaDALXbAAByALZRAAEqAAAgAACQALfbALeRAACCAAAwAADUALyhALjZAABsALrbALmRAACCALqDALpBAADwAAAwAACQALxBALwDALvRAAEoAAAgAACQAADUAABKAABMAABuANrJAMgjAL5LAAFwAMdHAMODAMFBAL-RAAEqAMEbAMBNAAC-AMDZAAESAABSAAAsAMHFAABYAMNZAMKlAAEwAMMNAAC-AAHeAABSAMcFAMXbAMSBAADGAMUhAACOAMWRAACCAAAIAMbBAMaRAAEuAAAsAAB6AACQAMfNAAC-AABuANEFAMzNAMkLAACAAMylAMrBAMoRAAEuAMqbAADGAAAsAMtDAAACAMxbAMwRAACCAAAIAAB6AABiANDHANChAM3LAAEkANBlAM-RAM7BAAEuAM9ZAAEyAABSANAZAAEyAABSAABiAABKAABuANqDANZRANONANJBAAF-ANNlANMbAACCAABcAABiANYHANXZANSLAAA6ANWlANVhAAEyAABKAABiAABSAABuANpBANiHANhbANeLAABeANgZAAESAABSAAAsANoNANnlANmbAAF8AAAsAABiAABuAAAwAACQAOdHAOcNANvLAACAAOblAOGRANzbAACCAN9BAN2FAAEuAN8DAN5jAAEqAN7hAACIAABKAACQAOFDAOEFAOBhAACIAODjAABYAABKAABcAAB6AOabAORFAOKBAADGAOMhAACIAOQDAOPjAABYAABKAAAIAOZDAOYBAOVhAACIAOXjAAFuAABKAAAwAACQAAAsAAEUAABMAAAQAVAfASXNAOiLAAAKAOkXAAAOAQcTAOnJAAFmAPtlAOqjAAFkAPCDAOtFAAAaAOzbAOwRAAAmAOyBAADSAAAwAO9hAO2PAACiAO4ZAAEyAO8BAO7RAAAIAAAgAADUAPBPAPAHAAAMAACOAABQAPchAPPRAPGbAAAmAPOFAPJBAACyAPLHAAG6APNZAAEyAAESAABYAPRPAACiAPTHAAG6APbBAPaFAPXZAAEyAPZbAABcAAAgAABGAAAGAPoRAPnFAPgbAAAmAPiBAACyAPmHAPlPAAAMAABQAACOAABYAPsPAPrHAAAMAACOAABQAP1HAPwPAAAMAP0hAPzjAAG4AACcAABQAQbhAQajAP5ZAABCAQLFAP8DAAG2AQEBAP_RAAEsAQBPAABKAQDbAABcAAAgAQGPAABKAQKRAQJbAACCAAESAAAGAQVBAQOPAABKAQUDAQRRAAAIAQTbAAFOAAAgAABGAQZbAQYRAACCAAAwAAFaAACcAAE8ARuPARPRAQ6lAQhbAAAmAQ5jAQkJAAFqAQwFAQnBAACyAQphAACiAQrHAAAMAQtDAAEgAQvZAABWAAESAQyZAABWAQ0HAAAMAQ4BAQ3DAAFsAACQAAEQAABgAQ8HAAAMAROJARFFARABAAEsAREhARDjAAIMAABgAAE8ARNDARIBAAFyARKZAABWARMbAACCAAFaAACQAAEeARtjARSHAAAMARYhARVJAAIMARXlAACiAAEeARslARjDARcFAAEgARiBARfbAAFuARhZAABWAAEEAAAwARrBARqFARnZAABWARpbAABcAAEEAACQAAAIAAE8AABgASWhASVjASQJARzZAABUASBDAR2FAAACAR8BAR5RAAFyAR7bAAFMAAAgASAbAR_RAACCAAAwAADUASJRASEbAACCASIBASHFAAEsAACQAADQASPBASOFASNbAABcAAAgAACQAAAIASUHASTlAAG6AAEeAAAQAABgAABQASZXAAAOAUdTATcPAS_lASejAAFkAS-JAShHAAAQASxRASkbAAAmASuFASnLAAAyASpBAACyASrDAAAaASthAACiAACIASwhAACiAACIAS7DAS0FAAAaAS2ZAABWAS6bAS5BAADSAAAwAAAoAS9hAACiAACIAAC-ATbLATCJAAAyATEHAAAcATWDATHZAABWATVhATKFAAG2ATQBATNRAAAIATPbAAFOAAAoATURATTbAACCAAE4AAAwAACIATahATZjAABKAAC-AACIAABIAUMRATfbAACCAT5FATulATjDAAAaATlBAACyATthATsHATpJAAGkATrZAAEyAAEAAABuAABQAT4LATxJAAAyAT3hAT2jAT1HAAA8AABuAAC-AABQAABIAULhAUKHAUDJAT-ZAAA-AUALAAAyAUClAAGkAABIAUJjAUGLAAA8AUIlAAFkAABIAAC-AABuAABQAUchAUbHAUUJAURlAAGkAUTLAAAyAABIAUajAUXlAAFkAUZLAAA8AABIAAC-AABuAABQAU3PAU2JAU1jAUmLAUjHAAAcAUlhAAGQAACIAU0lAUvRAUqbAAAmAUsHAAGUAUuhAACiAACIAUxHAAGUAUzhAACiAACIAABIAABgAABMAU_hAU-HAU9JAU8jAACOAABgAABMAABuAABQAYIZAVDPAABWAWjhAWAjAVTHAVILAAA6AVKlAAEyAVSNAVNTAABCAVPJAACOAVRXAAIcAAEUAABIAVVTAABCAV_JAVYLAABOAValAAEyAV-NAVrbAVkFAVfBAAIKAVhRAACCAVjDAAACAAAIAVmRAACCAVqBAVpDAADAAAAYAAHIAV1DAV0RAVvFAAACAVzBAVyXAACmAAHOAABcAAHEAV9BAV8FAV7RAV6XAAAwAAHOAAHEAAAYAAHKAABIAAAQAWClAAEyAWULAWNTAWGJAAAyAWMNAWJXAAAuAWLHAAA6AAHiAAC-AWTXAWQNAAAuAWSHAAA6AACSAABgAWiNAWdTAWcJAWZHAAA-AWbXAABMAAHOAACcAWhXAWgHAAIcAAH4AABgAABIAXBHAXAXAWnNAAIcAWxJAWqTAAA-AWsLAAA6AWwlAWvjAAEwAABKAABIAW_TAW-jAW5bAW2LAAA6AW4lAAFkAABIAW7lAAFkAW9LAAA6AABIAAC-AAHmAABQAYHNAYGXAXpTAXGJAABMAXYDAXJLAAAuAXRRAXMBAAAIAXQjAXPlAAFkAAE8AACOAXXbAXUBAAFOAXWFAACQAADqAADgAXojAXhRAXcbAACCAXgBAXfFAAAwAADWAADwAXnBAXkLAAAuAXmlAAFkAAE8AAAGAACOAX9RAXsLAAAuAX8JAX1DAXwBAACmAX0jAXzlAAHyAAE8AABKAX7FAX4BAAAwAX6bAACCAAHMAAGcAAAQAYFjAYEJAYBLAAAuAYDlAAHyAAE8AAAQAABKAABQAACIAZYPAYvHAYajAYZhAYOLAAAcAYQlAACiAYYNAYTJAACOAYVTAABKAYXXAABuAAEUAABIAABsAYcLAAAcAYglAYfhAACiAABsAYuNAYrTAYmDAYlJAAAQAACcAYqFAYpJAAAQAACcAABYAYtXAABuAABgAABIAZXhAY-jAYzlAACiAY9LAY2JAAGQAY8NAY5XAAAuAY7TAABKAAHaAAAqAAFCAZWJAZBlAACiAZVLAZETAAAyAZUXAZJFAZINAAAuAAAqAZTDAZOBAZNNAAAuAAAqAZSRAZRNAAAuAAAqAACaAABYAABgAAFCAAC8AABsAbGTAbFXAaeNAZdLAAAuAaHFAZgJAABMAZ2jAZrRAZkBAAAwAZmlAAFkAZqHAZphAACgAABsAAFCAZ1bAZuDAACQAZ0hAZxHAACgAZzBAAHGAAAGAABsAAAgAaGHAZ_bAZ6BAAHGAZ8DAACQAZ-RAACCAADKAaBDAACQAaFBAaERAAAwAAAgAAByAAC8AadhAaQlAaLjAAFkAaNJAABMAaPHAACeAAC8AacHAaTjAACgAabDAaYBAaXJAABMAACcAaaJAABMAACcAABYAAFCAABsAbEHAanjAamhAajLAAA8AallAAFkAABIAABsAbDJAawDAarLAAAyAavlAauhAAGkAABsAABIAbCFAa7bAa0LAAAyAa6lAa3BAAHGAa5RAACCAADKAABIAbBhAa-LAAAyAbAlAAGkAABIAABsAABYAAC-AAAqAABSAcSjAcRXAcKNAbpFAbMLAAAuAbUJAbThAbQHAACOAbSlAAHyAAFCAABsAbolAbdbAbYBAAHGAbcHAbbhAACeAABsAAAQAbnRAbgBAAAwAbmDAblHAbkhAACeAABsAAAQAADQAAAgAAIeAcJDAb6RAbtLAAAuAbzlAbwBAAFsAbybAACCAABcAb5HAb4hAb3JAACOAAIeAABsAAFCAcIBAcHbAb-LAAAuAcAlAAFuAcGHAcFJAcEhAACOAABsAAIeAAFCAAAgAAC4AAC2AcQJAcPHAcOhAACOAABsAAAqAAHqAABSAACUAy9LAgGlAdJfAcYNAAHeAcaXAAAeAc2TAcdJAAAyAclHAcgjAAFkAciPAAAcAckhAAE8AAFeAcvDAcoFAAAaAcuPAcrjAAFkActhAACiAACOAABuAc1PAcyhAACiAc0jAAFkAACOAABuAdAHAc_JAc6jAACcAc8PAAAcAc-hAAE8AABKAABMAdIJAdHPAdEjAACcAdGhAACiAACgAABuAABMAdznAdMNAABIAdOXAAD2AdiHAdZJAdSPAAAcAdUTAAAyAdWhAAE8AdYjAACcAABKAdhTAdchAAE8AdejAAFkAdgPAAAcAAFeAABMAdyPAdrJAdmhAACiAdojAACcAdqTAAAyAACgAdxTAduhAACiAdwjAAFkAACOAABMAABuAe5hAd-jAd3PAACiAd5HAAE8Ad7JAACcAd9TAAFkAAAQAeAPAACiAeyTAeHXAeENAAAuAeGJAAAyAAC-AexZAecbAeLHAAE8AebNAeUDAePBAAHuAeRFAAE2AeTRAAEKAAAwAeaFAeXBAAIAAeZRAAEKAAB0AABYAABuAewRAenBAegJAAAyAemNAejDAAAIAelFAAB8AABYAAC-AevFAeqJAAAyAeuDAetNAAE2AAC-AAByAABcAAAsAABSAe4XAe1NAAAuAe3HAAE8AACSAABgAfxjAfoPAe9HAAAcAe_JAACcAfnNAfSFAfDXAAAuAfRZAfGDAAEWAfMRAfJBAAB8AfLbAAAgAADwAfQbAfPBAAE0AADuAAAsAABsAfmZAfdbAfcDAfXBAAG0AfZRAAAgAfbXAAAuAAAwAADWAflBAfkDAfhRAAFsAfjXAAAuAAAsAADWAABcAABsAACIAfwXAfrNAAAuAftJAACcAfvTAAFkAAHmAABQAf9PAf0HAAAcAf8JAf7NAf4XAAAuAf6TAAAyAABgAACIAACOAgFTAgEXAgBNAAAuAgDJAAAyAAC-AABQAABKAm0PAgJHAAAcAjZNAhYJAgNTAAAyAgPXAAAuAgzjAgShAAGQAgyZAgVfAABEAgjFAgYDAAACAgeRAgbBAAB8AgdbAAAgAAB6AgibAghBAAE0AAAIAAAsAgrbAgqDAgnBAAG8AgpRAAAgAAAwAACQAgxBAgwRAgvDAABoAACQAAAsAABcAAEyAhHRAhGfAg3ZAABEAg_DAg6BAABoAg-hAg9nAAHkAABgAAEyAhFFAhCBAAB8AhEbAAHcAAFuAACQAABiAhXbAhQFAhLDAAACAhPBAhOfAABcAABiAAAIAhWBAhVDAhUfAAFMAABiAACQAAAwAAGqAjOZAhbfAABEAhdXAAAuAipTAiKbAhzhAhijAABKAhsFAhlBAAE0AhnDAAE2AhpRAAAgAhrnAAHkAAB0AhyDAhvBAADQAhxRAAAgAAAwAAEgAh_FAh2BAAE0Ah-jAh5DAAE2Ah7RAAAgAh9nAAFiAADuAACOAiJjAiCRAAAgAiIBAiFDAADQAiHnAAFiAADWAAAwAACOAiYFAiNDAAE2AiXRAiQBAAB8AiWjAiThAABKAiVnAAFiAADwAAFuAAAsAioBAijjAiiRAidhAABKAifDAAAIAihnAAFiAADWAAAsAinDAimRAAAIAAAsAAEgAABcAjNjAi6FAi5hAiyBAivRAAB8AixbAAE0AAAsAi0DAAEYAi4RAi3bAAAgAAB6AAAIAAGoAjEbAjDhAjCDAi_BAADAAjBRAAAgAAAwAACQAAGoAjMBAjLRAjKhAjJDAABqAACQAAGoAAAsAABcAABiAjYhAjXjAjSnAAHkAjUXAAAuAjWTAABKAAFAAAEwAAEyAlXJAlKhAjdjAAGQAkXnAkMfAj5bAjuBAjjDAAIYAjlRAADgAjnZAABsAjpFAABcAjrTAAAyAjtXAABQAACQAjwRAADgAjyXAABQAj4FAj1DAAGOAj3TAAAyAAAIAAAwAj7XAABQAj9TAAAyAkLRAkEBAkBFAADqAkDDAABoAACQAkKDAkHFAAGOAkJZAABsAAE4AAFuAAGqAkSFAkPXAABQAkRTAAAyAABiAkUTAAAyAkWXAABQAABiAkZTAAAyAlJXAkyFAknRAkeBAAAwAkgDAAG-AkmbAkjZAAAgAklfAAAsAAAqAAFuAkxbAkuBAkrZAADUAktfAABcAAAqAkwDAAG-AAAIAAGqAlCbAlBDAk6BAk3ZAAG8Ak5fAAHUAAAqAlARAk9ZAAAgAk_fAAAsAAAqAACaAABYAlIBAlHDAlGRAABoAAGqAABYAADGAABgAlWZAlVfAlOXAABSAlQTAAAyAlUjAlTnAAGgAACIAACgAAG6AAEyAmrjAmghAlbTAABKAmfXAl6DAlfFAAHQAltBAliRAABqAlofAllZAABSAlnbAAHSAAFKAlsZAlrbAADAAAGyAAAqAl1bAl0RAlxZAAAgAlzfAAAsAAAqAABwAl5ZAl4fAABSAABcAAE4AmOZAmFRAl-bAAAgAmCBAmBFAAAwAAACAmEfAABSAAFMAmNBAmIfAABSAmMFAmLbAADUAAGyAAACAAAIAmeFAmXBAmSRAAAwAmWbAmVfAABcAAAqAAFKAmdbAmcRAmbfAAAsAAAqAAAIAAESAAACAABMAmqZAmpfAmonAmlTAACUAmnXAABSAABMAACIAAG6AAEyAmzfAmyZAmxnAmwhAABsAACOAAC-AAEwAAFqAsKXApRTAm4NAAAuAm6JAAAyAoQjAm9nAABgAnvhAnAHAAA8AnibAnRFAnIBAnFfAABcAnHZAADkAAAqAnKDAACQAnQRAnNZAAA4AnPfAAAsAAAqAAAGAnhDAnaBAnVRAAAIAnXZAADAAnZfAAB6AAAqAngRAndZAAA4AnffAAAsAAAqAAAEAAACAnqBAnpRAnmFAAAwAnoDAAAIAAACAAGAAnuDAntFAACQAADGAAF8AoPHAoOZAoBbAn0RAAA0An6BAn3DAAFUAn5FAAH8AAACAoAFAn9DAACQAn_fAAHYAAIOAADqAoJBAoIRAoFDAAAIAoHFAAAwAAACAAEaAoNFAoMDAACQAAF8AADGAAEyAACIApQfAo1DAomHAofbAoWBAAB6AoYRAAAsAochAobnAAHWAAC-AoeFAACQAAB-AohZAAHYAolhAoknAAHWAAC-AAEyAo0hAovbAoqRAAAsAosBAAB6AouFAACQAAAEAozZAoynAABsAAC-AAEwAACOAo9HAo8nAo5hAAHWAo7ZAAHYAAEyAAC-ApPhApKBApJFApCbAABcApERAAAwApIZApHnAABsAAC-AAAgAAACApORApNbAAAsAAFuAAAGAACOAAFqApTNAAAuArfjAqyJAp7HApYhAACOAp6ZApbnAAE-AppbApiBApfDAAESAphFAAH8AAGcApkRAAA0ApoDApnFAAG-AADqAAAIApzFApyRAptDAAG-ApvBAAAwApxfAAHYAAHMAAEaAp5BAp4RAp3DAABoAAGcAAEaAADGAAEyAp9nAAE-AqxhAqkbAqTFAqKBAqDDAAG-AqFRAAAwAqHZAAIkAqJfAABcAAAqAqMDAAG-AqSRAqPZAAIIAqRfAAAsAAAqAAAIAqjDAqcBAqXRAABoAqZZAADAAqbfAAHUAAAqAqiRAqfZAAIIAqhfAAAsAAAqAAAEAAE6AqwRAqrBAqoDAABoAqqFAAAwAAE6AqvDAquFAAG-AADGAAISAAGAAACIAreHArZZArWhArFFAq4DAAImAq-bAq7RAAA0Aq9BAAH8AAAIArAfAAHYArEBArDRAAAwAAGyAAFMArHfAAHYArPbArKRAAA0ArOBArNDAADAAAACAABwArVBArUDArTRAAFcAAGyAAACAABcArYfAAHYAAH-ArdhArcnAAHWAAIUAAEyAAAQAsJZAsCHArjfAAHYAsBJAr0RArtDAroBAABoArqFAAG-ArsbAAA0AABcArzFArwBAAAwArybAAA0AAFuAAEgAsAbAr7FAr4BAAH8Ar6DAAG-AAAIAr_BAr-DAAESAAEgAAGsAAGqAAFqAsIhAsHfAsGnAABsAACSAAGwAABKAAGuAwgTAvvhAuKHAsPjAAA8AtfnAs6fAsnbAsURAAGiAsgBAsXDAAIiAsZZAABsAsbFAABcAsdJAAAyAsfNAACIAAACAsmFAsjDAAFSAslZAABsAAGmAAAwAspZAABsAs1BAs0RAstFAAFYAsvDAAAIAsxJAAAyAszNAACIAAACAAAgAs5DAs4FAAFSAADUAAFuAtOFAs9DAAFSAtFRAtABAAFYAtCJAAAyAtENAACIAAFqAtNZAtMbAtJNAACIAtLJAAAyAAFqAAAsAABSAtYBAtXDAtSRAAAIAtWZAtVbAAFUAAAsAABSAAEgAtebAtdRAtcZAAA0AABSAAAwAABcAuJZAt0bAtjJAAAyAtzNAtsDAtnBAAFUAtpRAAA0AtrFAAE2AAAwAtyFAtvBAAE4AtxRAAA0AAB0AABYAAC-AuABAt_RAt4JAAAyAt-NAt7DAAAIAt9FAAB8AABYAAC-AACsAuIDAuHFAuEJAAAyAuGNAAE2AAC-AADGAAFuAACWAvuNAuNJAAAyAvRZAuyfAuRjAAIGAujDAuUFAAE2AucBAuXRAAAIAuZbAAICAubnAABsAACsAuiRAufbAAHcAuhnAABsAADGAAAwAuxFAusBAunbAABcAupRAAB8AurnAABsAACsAuwRAuvbAAHcAAFuAAAGAABGAvQjAvBFAu6BAu3RAAB8Au5bAAIEAAAsAu8DAAE2AvARAu_bAAA4AAD0AAAGAvJbAvIDAvFBAADAAvHRAAA4AAAwAABGAvPBAvORAvNDAAAIAABGAAAsAABcAAHiAvtfAvgbAvVRAAHcAvbDAvYBAAICAvaFAAE2AAAwAvfBAveFAABcAABGAAAGAvoBAvnRAvkFAAB8AvmDAAAIAABGAAAgAvsDAvrFAAE2AADUAAESAABSAABuAwfZAwORAwDNAwCfAv1bAAHcAv3JAAAyAwBnAv6jAAFiAv-DAv9HAAAqAACOAwAHAAAqAACOAABQAABkAwNHAwGJAAAyAwMjAwLnAwKfAAFgAABkAABQAAFeAABuAwenAwdfAwWjAwTNAAFiAwVHAAFgAABuAwYJAAAyAwcNAwbHAAAqAACOAAFeAABkAABQAAEyAy0jAyBZAxuhAxJHAwmJAACOAxINAw3FAwqfAAAqAwwBAwtRAAB8AwvbAAE4AAAsAwyDAAEiAw2RAw1bAAA0AAB6AAAIAw5fAAAqAxBbAxADAw9BAADAAw_RAAA0AAAwAACQAxHBAxGRAxFDAAFcAACQAAAsAABcAABMAxtNAxsJAxbDAxOFAAACAxUbAxRBAADAAxTRAAIIAAAwAxWfAABUAxaBAxZRAABoAAAsAABcAxdfAABUAxlbAxkFAxhBAAIKAxjRAAIIAAAIAACQAxrRAxqBAxpFAAB8AACQAAB6AAAsAAAQAABuAx4NAx3fAx2nAxzJAAC-Ax1HAAAqAAAQAABQAABkAyAHAx_JAx-nAx9fAAC8AABkAABQAABMAABuAyzfAyynAylNAyUDAyHJAAC-AyPbAyKFAABYAyOHAyNhAACIAAEyAAAQAyTHAyShAACIAAEyAAAQAycRAybFAyYBAAB8AyabAAHcAADQAACQAykBAyfJAAC-AyjHAyihAACIAAEyAAAQAAAIAyxHAysDAyrhAyqJAACOAABMAAEyAywJAyvhAACOAAEyAABMAABuAACWAABSAy8fAy7hAy6nAy5ZAABsAAGuAABgAABKAABiA_PlA8AnA5JfAzCXAAAeA1sNAzzJAzGTAAFoAzOHAzJjAAC-AzLhAACIAzNPAAEOAABKAzQjAAC-AziBAzXRAzUFAACyAzWDAAGIAACQAzdbAzaDAAFMAzcFAABcAACQAzhhAzgPAACiAACEAAD-AzmhAzlZAABsAAA6AzubAzpRAAAmAztDAzsFAAACAAAwAAAIAzyDAzxFAAACAADmAADiA0THAz2hAACIAz8TAz5jAAFkAz7ZAAAqAABOA0ORAz_bAAAmA0JFA0CBAACyA0IDA0FjAABYA0HPAAEOAABKAABeA0LPAAEOA0NZAAAqAAB2A0QPAAEOA0SZAAAqAAB2A1BTA0sFA0XDAAAaA0hBA0aRAACyA0gZA0dhAABsA0fjAAFkAACOAAA6A0rbA0kRAAAmA0qPA0nhAACiA0pjAAFkAACOAAAGAABeA0yPA0vjAAFkA0xhAACiAACOA1ADA07bA02jAAFkA06ZA05hAABsAACOAAA6A0_RA0-BAAAIAADEAACEAABGA1rPA1UbA1FRAAAmA1HhAACiA1TjA1ODA1LFAABYA1NBAAByAAAwA1SBA1RFAABcAACQAAAIAACOA1gBA1fRA1YFAACyA1ahAACiA1ejA1dDAAFsAACQAACOAABaA1qZA1jhAABsA1pDA1oFA1njAABYAACOAADIAABeAAA6AAAQA3YFA2fTA1wDAAAaA2GRA1zBAACyA11bAAAmA1_PA14jAAFkA16hAACiA1-HA19JAAAQAABeAADiA2FZA2EHA2DJAAFEAABeAABuAADcA2UPA2JhAACiA2LjAAFkA2TbA2OBAABcA2SHA2RJAAAQAACmAAGWAACoA2eZA2dHA2YJAAFEA2cBA2bbAABcAACoAACmAABuAADcA29RA2iBAACyA2yPA2lbAAAmA2xDA2ojAABYA2qhAACiA2wHA2vJA2uZAADaAADYAABMAACgAADeA28ZA21hAABsA27jA24DAABYA26bAAAmAADeAABKAADcA3XbA3MZA3BBAABcA3LDA3EjAABYA3GhAABsA3KHA3JJAADaAABMAACgAAAIA3WPA3TjA3QDAABYA3SBAABcAAAIA3VhAACiAADYAADcAACoA4mPA3_TA3qbA3dRAAAmA3fjAAFkA3hhAACiA3lDA3kBAADSAAAwA3pHA3oJAAAQAAACAAEiA3sjAAFkA3uhAACiA3-BA33HA3yJAAAQA32DA31RAAAIAACoAAACA39ZA38DA37RAAAIAACoAAEiAAA6AABAA4RbA4CRAAAmA4QDA4PBA4GjAAByA4IhAACiA4OHA4NJA4MZAAESAADYAABMAACgAAAwAACQA4lBA4kJA4VhAACiA4djA4YHAAGUA4cRA4bDAAFsAACQAACoA4jHA4iDA4hRAAAGAACoAACQAACgAABMAABAA5IZA4_TA40bA4rRAAAmA4zBA4uDAADSA4yHA4xJAAFEAAACAABuAAAwA4-HA43JAAFEA49BA46jAAFkA48hAABsAAFeAABAAABuA5HHA5GJA5DhAABsA5FjAAC8AABKAABMAABuAADcA7_NA6iJA5NXAAD2A5PTAAHoA51FA5SDAAACA5kPA5VHAAEOA5dBA5YRAAFWA5cbA5bZAAGGAAA6AAAsA5jbA5iRA5hZAAAgAAA6AAAIAAB6A5wbA5vZA5shA5pBAAD6A5rRAAEKAAAIA5ujAAC-AABKAABSA50BA5zRAAFWAAAsAAB6A6JPA54HAAEOA6IDA6BBA58RAAGIA6AbA5_ZAAGEAAA6AAAsA6HbA6GRA6FZAAAgAAA6AAAwAABcAACQA6hDA6WBA6NRAAGIA6VbA6UZA6RhAAD4A6TjAAC-AABKAABSAAAsA6gbA6fRA6eZA6bhAAEKA6djAAC-AABKAABSAAAwAABcAACQA7OHA6lXAAD2A7NTA6oPAAEOA68FA6rDAAFQA67ZA62bA6vRAAHgA6xBAAE4A6zhAACIA61jAAFkAABqA66BA65RAAFWAAAsAABeAABSA7MZA7FbA7ARAAHgA7EDA7DBAAHsAAAwAAAAA7LBA7KDA7JRAAAIAAAsAAAAAABcAABSAACkA78TA7nDA7SjAAFkA7mhA7VFAAFQA7XPAACiA7fRA7eZA7bbAAEKA7dBAAAIAABcAAA6A7lBA7kZA7jbAAHuAACEAAA6AAECAACOA77FA7qjAAFkA76hA7tPAACiA75ZA70bA7xBAAD6A7zRAAEKAAAGA74BA73RAAFWAACEAABeAAA6AACOAAAAA7-XAAD2AACkAAAKA_ONA93JA8SfA8FXAAAeA8LHA8ITAAFoA8KjAAFqAABgA8RPA8OTAAFoA8QjAAFqAABgAADCA9KXA8dHA8WhAACeA8YPAABuA8aTAABMA8cjAAHyAABKA9JhA8gjAAHyA80FA8jTAABMA8zZA8sbA8nBAAHwA8pRAAEKA8rDAAACAAAIA8yRA8vBAAAwA8xDAAACAAByAACYAAA6A9ABA8_DA8-ZA85bAAH0A87RAACmA89PAACiAACEAAA6AABYA9IbA9DPAACiA9HRA9GZAAEKAAA6AAECAABcAAEkA9UPA9NhAACiA9THA9QTAAAQA9SjAAGUAABgAAEkA92ZA91hA9ebA9dHA9aTAAGkA9cjAACOAABgAADCA90RA9rBA9kTA9jHAAGkAADCA9qjA9nDAAFsA9pHAACOAADCAABgA9zFA9uDAAACA9yTA9xHAAGkAADCAAB6AABcAAAsAABQAABSA-_XA96fAAAeA-WHA99hAACeA-FFA-APAABuA-ETA-DjAAFkAAFwAAGeA-VDA-UjA-NBA-KTAAFkA-MPAABuAAGeA-TbA-QPAABuA-STAAFkAAGeAABcAAFwAAAAA--hA-ZPAACiA-9ZA-sbA-jFA-iTA-fBAAHwA-hjAAFkAAFwAAAQA-rDA-mRAAEKA-qBA-pTAAHuAAAQAAECAAAAA-8RA-1BA-yDA-xTAAAIAAAQA-0FAAAwAAAAA-7DA-6FA-5TAACQAAAQAABcAABeAACEAAA6AAEkA_NTA_EPA_DjAAFkAAFwA_MHA_LZA_IfAAAqA_KjAAFkAAFwAACWAADCAAC6AACABKfNBFYJBCbHBAWPA_VTAAAQA_XXAABuA_7jA_ahAACOA_6ZA_dfAAAqA_rDA_gFAAACA_mBA_jRAAAGA_lbAAESAAAsA_qbA_pRAAAgAAAwAABcA_zbA_yFA_vBAAE4A_xRAAAgAAAIAACQA_5RA_4BA_3FAAAEAACQAAB6AAAsAAEyBAVfBAORA__ZAAAqBAHDBACBAAAGBAGhBAFnAACIAABgAAEyBANFBAKBAAAEBAMbAACuAAFuAACQBAUnBARZAAAqBAThAACIAAEyAABgAABiBCQZBBhhBAajAACOBAcfAAAqBBAbBAxFBAgBAAE4BAoXBAjDAAACBAlRAAAoBAnTAABMAAAIBAwTBArDAAACBAtRAAFKBAvnAACIAAB0AABiBA_DBA0BAAESBA6RBA3XAAAoBA5TAAFKAABiBA-TBA9XAABMAAAwAAGsAAEgBBQDBBDFAAACBBPBBBKRBBHXAACmBBJTAAAIAABiBBOTBBNXAABMAAAsAAGqAABcBBgBBBZTBBYFBBVRAABwBBXXAABMAAAsAAEgBBfRBBeFBBdXAAAwAABiAAEgAAGqAAFuBBjfAAAqBCPXBBmTAABMBB8RBBxBBBqDAACmBBsFAAAwBBwjBBvnAAC-AAGcAABKBBzbAAAoBB7FBB2DAAACBB6jBB5nAAC-AAHMAABKAABcBCObBCNjBCGDBCBFAAACBCDBAAESBCFnAAC-AADqBCMBBCJFAAE4BCLnAAC-AAGcAAAIAABKAAEaAABkBCahBCTjAACOBCZTBCWXAABMBCYnAACIAACWAAGuAAEyBFXhBEaPBEZZBDKjBChnAAC-BCjXAAFeBC5RBCsBBCnFAAB-BCpDAABqBCrTAABKAACQBCuTAABKBC2FBCxDAAACBCzbAAAgBC1fAABUAAB6BC4bAAAgAADGBDJbBDCBBC9DAADABC_FAAIKBDBTAABKAACQBDETAABKBDIDBDHFAAACAAAwAAAIAACsBDwTBDNnAAHmBDfDBDWBBDRbAADQBDTRAAAIBDVXAABMAACsBDYFAAACBDaXAABMBDebBDdRAAAgAAAwAADGBDvFBDoBBDjRAABwBDlXAABMBDnbAAH6AACsBDqXAABMBDubBDtRAAAgAAB0AAFuAABYBEUXBEDbBD0RAAAgBD8BBD3DAAEABD5FAADUBD7fAABSAAEgBD-fAABSBECFBEBDAAACAAAIAAGsBEFfAABSBENFBEMRBEJBAAAwBELDAAACAAFuAAGqBETBBESDBERRAACmAAGqAAEgAABcBEYfBEXnAABsAABgAABiAAA6BFWZBElfBEejAABUBEgnAABsBEkXBEjTAABMAAH4AADCBFVXBE8RBEpTAABMBEzDBEsBAACmBEyjBEvFAAACBExbAAIgAABcAAH4BE7jBE2bAAIgBE6BBE5FAAAwAAAYAAEGAAH4BFUbBFHFBFATAABMBFGjBFDBAAIKBFFDAAACAAAIAAH4BFTBBFOjBFLDAADABFNTAABMAAAYBFSDBFRTAABMAAH4AAEgAAECAACEAAHOAAA6AAE8BIWHBHdTBHcjBGLPBFenAACSBF0DBFhhAABKBFzZBFkFAAE6BFsbBFnXAABuBFpBAADQBFrRAAAgAAAwBFuXAABuBFyBBFxRAAAIAACsAADGAAEyBGKFBF3XAABuBGBRBF6BAAAEBGAbBF9ZAAAgBF_hAABKAAEyAABeBGJbBGIBBGFZAAE4BGHhAABKAAEyAACqAACsAACKBG5hBGOXAACgBGwZBGhFBGSDAAEiBGaBBGVRAAH2BGXbAAE4BGZfAAAqAAAsBGgbBGdnAACIBGfRAAA4AACqAABeBGjfAAAqBGvDBGqbBGnBAADABGpRAAA4AAAwBGuBBGtRAAAIAAAsAABcAAAABG0FBGznAACIAACWBG4DBG3nAACIAACWAACMBHbZBG8fAAAqBHaXBHNDBHAFAACQBHIbBHDBAAF0BHFRAAAoBHHnAABgAADqBHMBBHLRAAAIAAEaAABcBHZFBHUBBHRRAAAwBHTbAAE4AAEaBHYbBHXRAAAoAAIWAABeAAAAAABkAAEyAACcBILXBHgPAABuBIKZBIJhBHkfAAAqBH6bBHxFBHonAACIBHwjBHrBAAE4BHtDAAEiBHvRAAAoAAAIAACcBH5DBH0RAAAoBH4BBH3jAADAAACcAAEIAAAABIIRBIDDBICjBH_BAAGWBIBFAAEiAABcAACcBIHFBIGBAAAwAABeAAAAAABaAAGaAAB2BIVfBIUnBIPZAAAqBITPBIShAACIAAEyAAB2AAC6AACkBKeZBJRPBJQhBIjfBIcnAABsBIijBIfXAABSBIhTAABKAAC6AACcBInTBImjAABKAACcBJPXBI-FBI1bBIsnAABQBI0jBIvBAADUBIxDAAHQBIzRAAAgAAAIAACcBI9RBI4BAAAwBI8DBI7jAAHQAACcAABeAABaBJODBJHRBJCbAAAgBJGBBJFjAABqAACcAABcBJNBBJMbBJLjAADAAACcAABaAAEIAAAAAACkAAE8BKdTBKchBJ3fBJWnAABsBJ2jBJnFBJgRBJbBAACwBJdDAAC0BJfbAAA4AABeBJiDAAC0BJmBBJlbAABcAACEAAAGBJvRBJqbAAA4BJuBBJtDAAAIAACKAADGBJ1BBJ0DBJzbAADAAACEAACKAAGCAACcBKbXBKKFBKJjBKCbBJ9BAADkBJ_DAACQBKBRAAA4AAAGBKIRBKFBAAAwBKHDAACQAABeAACEAACcBKaDBKTRBKSjBKPBAAAIBKRbAAA4AABcAACcBKZBBKYbBKXjAADAAACcAACEAAECAAAAAAHOAAE8AAAQAAA6BPFfBPEnBMrZBKkhAABsBLUjBLLTBKoPAACUBLKHBK7bBKsRAACYBKuJAAC8BK2DBKxBAAByBKzFAABYBK1XAABgAAAwBK6BBK5FAABcAAACAAIWBK9JAAC8BLJRBLEBBLBDAAAIBLDFAACaAAACBLIDBLHFAABYAABAAABeAAEaAAE8BLPJBLOHAAC8AAE8BLTPBLSXAABSAABMAAGaBMAPBL_HBL-JBLtbBLkDBLbBAAESBLdTAAAQBLfXAABSBLhFAADaBLjRAAAgAAAwBLmRAAAgBLsFBLpBAABcBLrTAAAQAAAIAAEWBLvTAAAQBL3DBLyFAADaBL2RBL1BAAAGAABAAAGqBL9BBL8FBL7RAAC4AAGqAAEWAAFuAACcAAE8BMqHBMpJBMWbBMVTBMODBMHBAAESBMJFAADaBMLRAAFKBMNXAAHaAAAwBMUFBMRBAABcBMTRAAFKAABqAAEWAABKBMgDBMfTBMaFAADaBMeRBMdBAAAIAABAAAEaAABKBMoBBMnRBMmFBMlTAAFGAABKAAEWAAEaAAFuAACcAAE8BNpjBNIPBNHhBMwTAABKBMyXAABQBNCbBM7DBM2BAAByBM6JBM5HAACOAAA6AABMBNBFBM-RAADgBNABAABcAAAIAACQBNGJBNFHAACOAAA6AABMAAEyBNebBNdXBNMTAABgBNcJBNbHBNUDBNRBAAByBNThAACOAAEyBNaFBNXBAABcBNZRAAAsAAAIAADsAAA6AAB2AADcBNoHBNnXBNiTAABgBNmJBNlhAACOAAEyAAB2AADcAAA6BPDhBOaPBOZJBOEbBN5DBN4HBNxBAADwBNzFAADWBN1RAADgBN3XAABQAAAwAAA6BODFBN8RAADgBN-BAABcBOCHBOBTAAAQAAAIAAA6AAEWBOYHBOPDBOIFAADWBOOBBOLRAAAGBONTAAAQAAGqAABABOXBBOWFBOTRAADqBOVTAAAQAAGqAAEWAAFuAAA6AACcBPCHBPBJBOwDBOnbBOgBAADwBOiFAADWBOmRBOlXAAAsAADcAAB4BOvRBOqFAADWBOuBBOtTAAAIAAGuAABAAAAgBPAFBO5bBO0BAABcBO4RBO3XAAAsAADcAAGmBO_RBO-BBO9XAAAwAADcAAFuAAAgAAEWAACcAAA6AAEyAABIAAAKCB6dBrRLBfAlBTxNBPMfAAAKBPOnAABIBRoZBQrjBPShAAEyBP8PBPVHAAA6BPXJAACcBPpDBPaFAAEWBPibBPdRAAAgBPfBAAFuBPhXAADcAAAwBPoBBPlRAAGmBPnXAADcAAAsAABcBPzbBPsRAAAgBPyFBPvBAABABPxTAAGuAAAIAADWBP7BBP6FBP3RAAB4BP5XAADcAAAsAADWAADwBP-JAACcBQUbBQBHAAA6BQLDBQEBAAFuBQGFAAEWBQKRBQJTAAGqAAAQAADqBQTFBQOBAABABQSRBQRTAAGqAAAQAAAGAADWBQgDBQXFAAEWBQfRBQeBBQbHAAA6BQdTAAAIAAAQAABcAADgBQiHAAA6BQqBBQpFBQoRBQnXAAAwAABQAADgAADWAADwBRNPBQ4bBQvHAAA6BQxXAADcBQ3TBQ0JAAB2BQ2hAAEyAACOAABgBQ6XAADcBRMTBQ9JAAB2BQ_HAAA6BRHDBRCFAADsBRGBBRFRAAAIAAAsAABcBRLBBRKhAAEyAACOAAByAABgBRPhAAEyBRnTBRmXBRXbBRUJAABMBRWHAAA6AACOBRfDBRaFAACQBReRBRdBAAAIAABcAADgBRlBBRiJAABMBRkHAAA6AACOAAByAABQAABKBTwhBTBjBSWPBRtHAAE8BRvJAACcBSDbBR6DBRzBAAFuBR1RAAEaBR3FAAEWBR5TAABKAAFGBR8TAABKBSCFBR_RAAEaBSBBAABAAAAIAADaBSFTAABKBSNDBSIFAAEWBSMBBSLRAABqAAFKAABcBSVBBSUFBSTRBSSXAAAwAAHaAAFKAADaAAESBSYHAAE8BSaJAACcBSsbBSrTBSkDBSfBAAFuBShFAAEWBSjRAAGqAAC4BSqFBSnRAAGqBSpBAABAAAAGAADaAAAQBS2DBS1RBSwFAAEWBS0BBSzTAAAIAAAQAABcAAAgBTABBS_TBS-XBS9FBS8RAAAwAAAgAADaAABSAAAQAAESBTLTBTIJBTFPAAGaBTHXAABMAABSBTKHAAE8AAC8BTvPBTOHAAE8BTebBTdJBTSRAAEaBTYBBTVDAABeBTXFAABAAABYBTcDBTbFAAACAACaAAAIAAC8BTuRBTtJBTmDBTjBAAIWBTlFAAACAABcBTsBBTrFBTqXAAAwAABgAABYAAByAAC8AACYAACUAABsBY5JBV8HBT1ZAAA6BVDPBT4TAAAQBT6hAAE8BUgfBT9XAAHOBUPFBUADAAAABUIRBUDBAAECBUFbAACEBUHjAACcAADABUKjAACcBUOBBUNbAABcAAA4AAAIBURjAACcBUZbBUURAACEBUYBBUXDAABeAACQAAAwBUfBBUeDBUdRAAAGAAA4AACQAADkBVCnBUjjAACcBUzFBUsRBUnBAAGCBUpDAACKBUrbAACEAADABUybBUvBAADGBUxDAACKAAAIAAA4BU7RBU6DBU3BAAAGBU5bAACEAABcAAC0BVBBBVADBU_bAABeAAA4AAC0AACwAABsBVFhAAE8BVzfBVwTBVJXAACkBVbFBVMDAAAABVURBVPBAAEIBVRbAABaBVTjAACcAADABVabBVXBAABcBVZjAACcAABqAAAgBVlbBVeRAABaBVkBBVhDAABeBVjjAACcAAHQAAAwBVvnBVojAACcBVuBBVtDBVsRAAAIAAAgAAHQAADUAABQBVyjAACcAABKBV7nBV2jAACcBV6XBV5TAAC6AABKAABSAABsBW2TBWJXBWAfAACkBWCnAAC6BWIZBWFPAAB2BWHhAAEyAACIAAAqBW1PBWMZAAB2BWOhAAGaBW0fBWfbBWSRAABaBWYDBWVFAAAABWXBAABeAAAwBWajAACcBWeBBWdFAABcAAEiAAGWBWpFBWiDAAAABWoRBWlBAAEIBWnjAACcAADAAAAoBWznBWsjAACcBWyBBWxDBWwRAAAIAAAoAAEiAAE4AACIAAAqAABuBW4jAACcBYKPBXdhBW8ZAAEyBXcfBW_XAABkBXNDBXCFAAAABXIBBXFbAABeBXHRAAIWAAAoBXMRBXLbAAEaAAE4AAAwBXbFBXUbBXRBAABcBXTRAAEaAAAIBXaBBXZRBXYnAADqAABgAAAoAAF0AACQAAAqBYJXBXoZBXlFBXiDAACMBXknAACWAACIBXnnAACWAACIBX4FBX3fBXsDAAAABXybBXvBAABcBXxRAAAsAAAIBX2BBX1RAAAwAAA4AADAAAAqBYIDBYBBBX8bAABeBYAnBX_RAACqAAA4AACIBYHRBYGbBYFfAAAsAAAqAAE4AAH2AAEiAACgBY4nBYjDBYOFAACKBYiXBYZRBYSbAACsBYUBAACqBYYZBYXhAAEyAABKAAE4BYhBBYcbAABeBYgZBYfhAAEyAABKAAAgAAAEAABuBY3hBYmZAAEyBY2FBYvbBYuXBYrBAADGBYtRAACsAAAIAABuBY1XBY0BBYzRAAAwAAAgAADQAABuAAE6AABKAACSBb3HBY8hAAE8BZ6PBY_ZAAA6BZxfBZCXAAHOBZcRBZFbAACEBZTFBZIBAAECBZOjBZLDAAEgBZNTAAH4AABMBZSDBZRTAAAYAABMAADABZbTBZWjAAH4BZaBBZZDAAAIAAACAAIKAABMBZwTBZnDBZgjAAH4BZmbBZjBAAEGBZlFAAAYAAAwAAIgBZvBBZqjAAH4BZuFBZtbAABcAAIgAAACAACmAABMBZ5jBZ4nBZ1XAADCBZ3TAAH4AABMAABsAABUBZ8ZAAA6BbMjBanTBaEXBaBfAABiBaDnAABgAABsBaWbBaVfBaOFBaJBAABcBaLDAAEgBaNRAAGqAACmBaQRAAGqBaUBBaTDAAFuAAACAAAwAABSBamRBafBBaefBabFAAGsBadDAAAIAAACAABSBalDBakFBajfAAEgAABSAADUAAEAAAAgBbLnBa6DBarFAABYBazBBayXBavbAAFuBaxRAAB0AAAgAABMBa5RBa4XBa3bAACsAAH6AABMAABwBbEBBbDFBbCXBa_bAADGBbBRAAAwAAAgAABMAAACBbKbBbJRBbIXAACsAABMAAAIAADQAAHmBb2nBb1XBbgRBbRbAACsBbZBBbYTBbVDAAAIBbXFAAAwAAACAABKBbfDBbeFBbdTAACQAABKAAIKAADABbuBBbtTBbmFBblbAADGAAAgBbsDBbrbBbqfAAB6AABUAAAgAAACAABKBb0FBbzDBbyTAACQAABKAABqAAB-AAFeAAC-Bd9PBcEZBb7hAAEyBcDjBb-TAAGuBcCXBcBnAACWAACIAABMAACOBc0hBczfBcIXAABkBcyTBcdRBcMbAAEaBcOjAABKBcWDBcRBAAAIBcVFBcUnAAGcAAC-AAE4BccFBcbBBcanAADqAAC-AAESAAACBcpBBcobBchFAABcBcnDBckjAABKBcmnAAHMAAC-AAACAAAoBcxDBcwFBctjAABKBcvnAAGcAAC-AAAwAACmAABMAAAqBd8jBd7fBdYbBdJDBc6BAAFuBdCTBc9RAAGqBc_FAAEgBdBXAABiAAAwBdEFAAEgBdIRBdHXAAAsAABMAABwBdXFBdMBAABcBdSRBdPTAAGqBdRXAAAsAABMBdWXBdVTAABiAAAIAACmAAACBdoFBdbDAAEgBdnBBdiRBdfTAAGsBdhXAAAwAABMBdmXBdlTAABiAAFKAAAoAAESBd6BBdzXBdsTAABiBdyDBdxRBdwnAAB0AACIAAFKAAACBd5DBd4RBd3TAAAIAABMAAAoAAACAAE4AAAqAACOBe_TBe-XBebjBeCfAABiBeKRBeFnAABgBeJZBeIhAAEyAACIAAAqBeaZBeTDBeOFAACQBeSBBeRbAAFuAACuAAAEBeZBBeWhAAEyBeYnAABgAACIAAAGAAAqBe9hBeeZAAEyBe8fBevDBeobBejRAAAsBelBAAB6BenFAACQAAAEBeqFAACQBeuBBetRAAAIAAAgAAE4Be7FBe2BBezbAABcBe1RAAAwAAAgBe6RBe5bAAAsAAESAAAGAAACAAAqAACOAABuAAAQBiQnBfDNAACABgbJBfUXBfHTAAC6BfRPBfKHAADCBfMZAACWBfQfBfPjAAFwAAFkAAAqBfTjAAFwAAFkBgafBf_HBfYhAAEkBf-PBfbZAAA6BftbBfeRAACEBfmBBfhDAABeBfjFAABcBflTAAAQAACQBfqDBfpFAAAAAAAwBfsTAAAQAAAIBf3FBfwDAAAABf2RBfzBAAECBf1TAAAQAAHuAAEKBf5TAAAQBf9BBf8jAAFwAAFkAAHwAACiBgZhBgSFBgDDAAAABgFjAAFwBgNBBgIbAABcBgMPBgLTAAGeAAFkAABuBgRTBgQPAAGeAABuAAFkBgYPBgVTAAGeBgXjAAFwAAFkAABuAACeAAAeBiBfBhKXBhBPBggZAABSBgihAABQBg6bBglRAAAsBgvBBgoFAABcBguDBgrTAAB6BgtHAADCAAGkAAACBg3TBgyjAABgBg2DBg1HAADCAACOAAFsBg5HAADCAAGkBg8HAADCBhATBg_jAABgAACOAAGkBhJhBhEHAAEkBhITBhHjAABgAAGUAAAQAACiBh4HBhNhAAEkBh3jBhkFBhZBBhSbAABcBhYPBhVRAAECBhXZAAA6AAEKAACiBhbDAABYBhdZAAA6BhjbBhiRBhhPAACEAACiAACmAAH0Bh2TBhnZAAA6BhvbBhqRAACYBhuBBhtDAAByAAACAAAwBh1BBh0RBhzDAAAIAAACAAEKAAHwAABMAAHyBiAhBh_PBh-TBh9jAABKAAHyAABMAABuAACeBiPXBiKHBiFPAADCBiJTBiIjAABgAAFqAAFoBiOTBiNjAABgAAFqAAFoAAAeBlIfBiTNAAAKBjxJBjGHBiZTBiYXAACkAAD2BivDBicFAAAABiujBifhAACOBitPBiiZAAA6BiobBilBAABeBinRAACEAAFWBisBBirRAAAGAAEKAAD6AACiAAFkBjFjBiyhAACOBjEFBjDPBi8RBi3BAAECBi5ZAAA6Bi7bAACEAAHuBi-ZAAA6BjCbBjBBAABcAAAIAAEKAACiAAFQAAFkBjwXBjJTAACkBjvPBjcFBjNZAABSBjVbBjQBAABcBjSDAAAABjURAAAsAAAIBjbRBjYDAAAABjaBAAAwAAHsAAHgBjuDBjfZAABSBjlbBjiBAABeBjkRAAAsAAFWBjtRBjsBBjrhBjqjAABqAAFkAACIAAE4AAHgAAFQAAEOAAD2BlHXBlGTBkhFBkOPBj3DAACQBkDBBj6bAABcBj8RAAAwBj-ZAABSBkChBkBjAABKAAC-AAEKBkNRBkGbAAAsBkIZAABSBkMhBkLjAABKAAC-AAD4AAGIBkgHBkRDAACQBkZBBkUbAABcBkWRAAAwBkYZAAA6AAAgBkfRBkcbAAAsBkeZAAA6AAGEAAGIAAEOBlFDBk0PBkpbBkmBAAB6BkoRAAAsAAFWBkrZAABSBkvhBkujAABKAAC-BkzBBkyRAAAIAAEKAAD6BlEHBk9BBk4bAAB6Bk6RAAAIBk8ZAAA6AAAgBlDRBlAbAAAsBlCZAAA6AAGGAAFWAAEOAAACAAHoAAD2BrQXBonNBm8FBlvPBlOZAADcBlYTBlRHAABuBlTJAABMBlXhBlWjAABKAAC8AABsBlkbBlbHAABuBljJBleBAABABlijBlhhAAFeAABsAAFkAAFEBluRBlnBAAAwBltDBlqHAABuBlsJAAACAAFEAADSAAAmBmXTBmGbBlzBAABABl1JAABMBmFhBl-jBl5HAACgBl7DAACQBl9RAACoAAAGBmEHBmBRAACoBmDDAACQAAFsAAGUAACiBmWRBmJDAACQBmLBAAAwBmVjBmUhBmPHAACgBmRJAABMBmTZAADYAAESAACiAAByAAAmBmtbBmsjBmrhBmcBAABABmkHBmfZAAA6BmhDAAEiBmjRAACoAAAIBmqJBmnDAAACBmpRAACoAAAIAAAQAACiAAFkBm7RBm6jBm5hBm2DBmzHAAEiBm1JAAACAAAQBm4BAAAwAADSAACiAAFkAAAmBn2TBnZRBnAbAACoBnMZBnDPAADcBnHjBnGhAADYAACiBnLDBnKBAAAIAABcAABYBnYBBnPDAAAIBnXjBnWhBnTHAACgBnVJAABMAADaAABsAABYAABcBn1BBnmPBndZAADcBnlhBngjAABKBnkDBnjbAADeAAAmAABYAABsBn0bBnpDAADeBnzjBnyhBntHAACgBnvJAABMBnxZAADYAADaAACiAABYAAAmAACyBomDBoRRBoEPBn7ZAADcBn9HAABuBoDJBoABAACmBoCbAACoAABcAAFEBoQhBoPjBoIbAACoBoOBBoLHAAGWBoNJAACmAAAQAABcAAFkAACiBolBBokbBobPBoWZAADcBoYHAABuBoaJAABeAAFEBojjBoihBofHAADiBohJAABeAAAQAACiAAFkAAAmAACyAAAaBqhJBqCHBpVTBosPAAAQBpEbBo5BBowZAAA6Bo4hBozDAABeBo1FAADIBo3jAACOAABYAABsBo7RAABaBpDFBpChBo_jAACOBpBDAACQAAFsAACiAACyBpURBpThBpIjAACOBpODBpLBAAAIBpNFAACQAABcBpSFBpRBAAAwAAByAABYAACiAAAmBprFBpmPBpZDAABGBpfbBpcRAACEBpeBAADEAAAIBpljBpiZAAA6BpkhAACOAABsAAFkBpqjBpphAACOAACiAAFkBqBDBp4BBpvbAABeBp3RBpyPAAAGBp2hBp1jAACOAAFkAACiAAAmBqARBp7ZAAA6Bp_hBp-jAACOAAFkAABsAACyAAAaBqghBqbTBqKRBqJPBqIZAAB2AAAqAAEOBqabBqRFBqQPBqPZAAB2AAAqAAEOBqZBBqUDAABeBqYjBqXPAABKAAEOAABYAACyAAAmBqfjBqeZAABOAAAqAAFkAACIBrPTBrIHBrHjBq2BBqzhBqsbBqpDAADiBqrFAADmAAACBqyRBqvDAAAIBqxFAAAwAAACAAAmBq1ZAAA6AABsBrCRBq9bBq6hAAD-Bq8PAACEAACiBrBDBrAFAACQAABcAAFMBrGFBrFDAACQAAGIAACyAAC-BrOjBrNhBrMPAABKAAEOAACIAAC-AAFoAAAeB-JlB3cPByHXBtyTBrfjBrYfAABiBrahAABKBrcnAABgBreZAAGuAABsBsTZBrifAABSBrknAACWBryNBrnHAABuBrtDBrqJAABMBrshAAEyAACOBrvhAAEyBrxJAABMAACOBsEDBr9RBr2BAAAIBr8JBr5HAAAQBr7hAAEyAACIAAC-Br_FAACQBsDBBsCbAADQAAHcAAB8BsSJBsLbBsIHAAAQBsKhAAEyAACIBsRFBsOHAAAQBsQhAAEyAACIAABYAAC-BsnhBseNBsXHAABuBsZJAABMBsbnAABQBsdfAABkAAC8BsgfAABkBsinAABQBsmJBslHAAAQAAAqAAC-BtNHBsqNAABuBssJAAAQBs-DBs9fBs2bBsxRAAAsBszBAAB6Bs1FAACQAAB8Bs4FAACQBs8BBs7RAAAIAAIIAAIKAABUBtMFBtHbBtGfBtDBAABcBtFRAAAsAABoAABUBtLBBtKRAAAwAAIIAADAAAACBtxJBtQNAABMBtiFBthfBtabBtVBAABcBtXRAAAsBtZDAACQAAFcBtcDAACQBtgBBtfRAAAwAAA0AADAAAAqBtwfBtrBBtqDBtnRAAAIBtpbAAB6AAA0AAEiBtvRBtubAAAsAAE4AAB8AAAqAACOBukhBt1ZAAEyBuHRBt4nAABQBt6fAABkBuCjBuBJBt-NAAFeBuAHAACOAAAqAAAyBuGNBuFHAABuAAFgAAFiBuTNBuKHAABuBuSJBuNjAAFeBuPnAABQBuRfAABkAAFgAAAyBuVfAABkBujbBuiJBuZnAABQBuhjBueDBudHAACOAAAqBugHAACOAAAqAAFiAAAyAAHcBwKHBunNAABuBwJJBvGZBurfAABSBu5bBuyBBuvDAAESBuxFAADUAAE2Bu0RAAAgBu4FBu3DAABGAAAIAAB8BvFRBvADBu9BAAAGBu_FAABGAABcBvEBBvDFAAAwAAE2AAICAAHcBvmfBvJjAAHiBvZFBvSbBvNBAABcBvPRAAAsBvRDAABGAAAIBvUDAABGBvYBBvXRAAAwAAA4AADABvhBBvgDBvdRAAAGBvfbAAD0AAA4AAE2BvlRBvkbAAAsAAIEAAB8BwIjBv3DBvqFAABGBvwBBvtRAAAGBvvbAAFuAAHcBv2bBv1RBv0nAACsAABsAAB8AABcBwHFBwABBv7RAAAwBv_bBv-nAADGAABsAAHcBwGRBwFbBwEnAACsAABsAAICAAAIAAE2AAIGAAAyByGjBw3nBwOZAACWBwkbBwZBBwSDAAFuBwUFAADGBwYJBwXNAAC-AAE2AAAyBwbRAACsBwjJBweNAAC-BwiDBwhFAABYAAB8AAAIAAAyBw2JBwnNAAC-BwvDBwqFAABYBwuBBwtRAAB0AAA0AAE4Bw1BBw0RBwzFAAAwAAE2AAA0AAFUAAAyBxdfBxKFBxBBBw8bAABcBw-RAAAwBxAZAABSAAA0BxDDAAEgBxJRBxGZAABSBxIbAAAsAAFUAAAIBxcDBxVRBxOZAABSBxQbAAAsBxUNBxTJAAFqAAAyAACIBxbBBxaJBxZNAAFqAACIAAAyAAFYAAFSBxxbBxwZBxlBBxiDAAFuBxkFAADUAAFSBxnRAAAgBxvFBxuDBxtJBxsNAAACAACIAAAyAAAIAAFYAABsByFRBx6BBx1FAAAwBx5DBx4ZAAGmAABsAAFSByEDByDZByCFByBJByANAAACAACIAAAyAABcAABsAAIiAAGiAAA8B1BTB1ANBy1jByMZAAGuByUHByPhAABKByRfAAGwByTnAACSAABsBy0fByXJAAFqBylRByabAAGqBygFBydBAAGsByfDAAEgAAESBykBByjDAAAIAAG-AAH8BytDByoFAAEgBysBByrbAAFuAAA0AAAwByzBByyFByxbAABcAAA0AAG-AABoAAHYBzjJBy4HAAAQBy-ZBy7hAAEyBy9nAAIUAAHWBzChBzBfAAH-AAHYBzUFBzTfBzMbBzHBAABcBzJDAAACBzLRAAGyAAFcBzSRBzPBAABwBzRDAAACAADAAAA0AAHYBziDBzdbBzcfBzZBAAFMBzbRAAGyAAAwAAHYBzhRBzgBAAAIAAH8AAA0AAImB0bHB0anBznhAACIBz1bBzqRAAGABzwBBztDAAISBzvFAADGAAG-Bz0DBzzFAAE6AAAwAABoB0HFBz4DAAE6B0ABBz7RAAAEBz_ZBz-fAAAqAAAsAAIIB0GRB0FZB0EfAAAqAAHUAADAAABoB0RBB0QDB0LRAAAIB0PZB0OfAAAqAAAsAAIIAAG-B0ZDB0YRB0XZB0WfAAAqAABcAAIkAAAwAAG-AAE-B0_hB0eZAAEyB0-nB0xbB0oFB0jBAADGB0lRAAEaB0nDAAGcAABoB0qRAAEaB0wDB0vBB0ufAAHMAAHYAAAwAAG-B05BB04RB01DAAAIB03FAADqAAG-AAA0B09DB08FAAGcAAH8AAESAAE-AACOAAAuB3bNB3aJB2FjB1GfAAFqB1iDB1bHB1KhAACOB1QBB1NRAAAGB1PbAAFuAAAsB1SFAAACB1abB1ZRB1WZAAAgB1YnAAC-AABsAAAwAABcB1dnAAC-B1hhB1gZAAEyAAHYAAHWB1yHB1lhAACOB1rbB1oZAAEwB1qnAAC-AABsB1xRB1wBB1vFAAAEAACQAAB6AAAsB16bB15ZB12hAAEyB14nAAC-AAHWAAHYB2EBB2DRB2AhB1_FAAB-AACQB2CnAAC-AAHWAAAsAAB6B3ZnB2ohB2JHAACIB2LZAAEyB2ZbB2SBB2PFAADGB2RDAAF8AACQB2URAAEaB2YDB2XFAAACAAAwAAAIB2nRB2iBB2dFAADqB2hDB2gfAAIOAAHYAACQB2mDB2lFAAACAAH8AAFUAAA0B3YHB23bB2wBB2tDAAF8B2vFAADGAACQB2yRAAGAB22FB21DAAACAAAIAAAwB3JFB26DAAACB3CBB29RAAAEB3BZB3AfAAAqAAAsAAA4B3IRB3HZB3GfAAAqAAB6AADAAAAIB3TBB3SDB3NRAAAGB3RZB3QfAAAqAAAsAAA4AACQB3XfB3WZAAAqAADkAABcAAA8AABgAAAyAAAuB-IHB65NB48JB3pjB3ifAAFqB3kZAAEwB3mnAAC-B3ohAACOAABsB31hB3sZAAEyB3ufAAG6B3wnAACIB30TB3zXAABMAABSAACUB47TB34XAABMB4eDB4LZB38FAAACB4EBB3_bAAESB4BRAAAIB4DfAAAqAAAsB4KRB4HbAAFKB4JfAAAqAABcAAAwB4VRB4OBAAAIB4UfB4RFAAACB4TbAAGyAADUAABSB4dbB4aBB4ZfAAFMAABSB4cFAAACAAAwAAAgB46FB4tBB4mbB4jZAAE4B4lfAABcAABSB4oRAABwB4sZB4rfAAAqAAAsAAAgB45RB40fB4xZAAAqB4zbAAGyAADAB44ZB43bAAFKAAHSAABSAABqAAHQAABKB5KhB4_ZAAEyB5BfAAG6B5JXB5ITB5FjAACgB5HnAACIAAGgAAAyAABSB64jB5_nB5-TB5PXAABgB5nFB5YbB5TBAADGB5VDAABYB5XRAAGqAABoB5aDAABYB5iBB5dRAACaB5hZB5gfAAAqAAAsAAAgB5mZB5lfAAAqAAHUAAG8B5zRB5qbAAGqB5uBB5tDAAAIAAG-B5yZB5xfAAAqAABcAADUB59BB58DB53bAAFuB57ZB56fAAAqAAAsAAAgAAG-AAAwAAAyB6LfB6GFB6FTB6EXAABiAABQAAAyB6KXB6JTAABiAAAyAABQB6fbB6eXB6dTB6QRAAGqB6YBB6TDAAFuB6XFB6WZAAE4AABsAAGOB6cFB6bDAACQAABoAADqAAAyAABQB6rBB6qRB6pXB6kFAAAwB6oDB6nTAAAIAAAyAAGOAABQAADgB63DB62RB61ZB60FB6zTB6yXAACQAABQAAAyAABcAABsAADgAAIYAAGQB87JB7GZB69hAAEyB6_jAAEwB7FnB7EXB7DTAAFAAABKAAAuAAHkB86fB85XB7uTB7LjAABiB7fFB7WbB7PBAABcB7RRAAAsB7ThAAGoB7VDAACQAABqB7YhAAGoB7aDAACQB7eBB7dRAAAwAAAgAADAB7hhAAGoB7pBB7oDB7lRAAAIB7nbAAB6AAAgAAEYB7tRB7sbAAAsAAE0AAB8B8ObB8BFB7yBAABcB74jB71DAAEgB73RAAAsAAAIB76RAAAsB8AhB7_DB7-nAADWAAFiAAAIAABKB8NDB8ERAAAsB8MBB8HjAAFuB8LhB8KnAADwAAFiAABKAAB8AAE2B8mhB8bFB8SjAACOB8aRB8VBAAAwB8ZDB8YnAADWAAFiAADQAAAgB8lBB8ejAACOB8kDB8jRB8inAADuAAFiAAAgAAE2AAE0B84jB8vFB8qDAAEgB8uBB8tRAAAwAAAgAADQB83BB82DB81RB80nAAB0AAHkAAAgAAE2AAE0AABKAAAuAABEB-HTB-GXB9jjB9QRB9BbAAGqB9JFB9EBAAAwB9GDAACQB9IfAABiAAFMB9PDB9MBAAAIB9OfAABiAABcAAACB9SfAABiB9iZB9bDB9WFAACQB9aBB9ZbAAFuAAHcAAB8B9hBB9ehAAEyB9gnAABgAAHkAABoAABEB-FhB9mZAAEyB-EfB93FB9wbB9rBAABcB9tRAAAsB9vDAACQAABoB9yDAACQB92BB91RAAAwAAAgAAG8B-DDB9-RB97bAAAsB99BAAAIAAE0B-CBB-BbAAB6AAAgAAB8AAACAABEAAGQAAAuAAAyAAAcCBHfCAenB_ZhB-ijB-XPB-QTAABKB-SXAABQB-WNB-VJAAC-AAAyAAAuB-hHB-aJAACOB-cNAACIB-gXB-fTAABgAAAyAAAuAAAcB-sPB-lXAABQB-rNB-qJB-pTAAHmAAFkAACcAAAuB_YHB_XJB-wNAACIB_GFB-zZAABsB-9bB-2BAABcB-4DAADWB-8RB-7XAAAsAAAuAAFsB-_DAADWB_FBB_ERB_DXAAAwAAAuAAAgAAG0B_WXB_JZAABsB_VDB_QRB_NbAAAsB_PBAADuAAE0B_UBB_TbAADwAAAgAAB8AAEWAAAuAACcAAAcCAVjCAUPB_jTB_eXAABgB_iNB_hHAACSAAE8AAAuCAPXB_mZAABSB_8bB_pRAAAsB_zBB_sFAABcB_yJB_vDAAByB_xNAAC-AAE2AAAyB_7JB_2NAAC-B_6DB_5FAABYAAB8AAAIAAAyCAOHB__NAABuCAHDCACFAABYCAGBCAFRAAB0AAEKAAIACANBCAMFCALRAAAwAAEKAAE2AAHuAAE8CATNCASJAAC-AAAyAAAuAACiCAdPCAcHCAbJCAaTAAAQAAFkAACcAAE8AACiCBGNCBFXCAyHCAjPAABuCArJCAmTAABMCAqhCApjAACOAAFkAACiCAxhCAwjCAvTAACgAAAyAACcAACiCA8JCA1TAABMCA7hCA6jCA5PAAFeAAAcAAFkAAE8CBEPCBDTCBChCBBjAABKAACcAAE8AAAyAAAcAAD2AABICB5NCB4XCBdTCBUHCBNJAABMCBPPAABuCBTjCBShAACgAACiAACcCBWJAABMCBcjCBbPCBahAABKAAE8AAAcAACcCB3JCBwHCBnDCBiPAABuCBmhCBljAACOAAFkAACiCBvFCBqPAABuCBujCBthAACOAACiAAFkAAAaCB2jCB1PCB0hAAFeAAE8AAAcAAFkAAAyAAAeAAHeCPwnCJPfCGIZCE5PCDMTCCBjAACUCCDXAABSCCLNCCGJAAHqCCIHAAAqCCKhAABsAACOCCtFCCODAAC2CCeRCCRBAAC4CCTbAAAgCCdLCCclCCXHAAFCCCZJAAIeCCbhAABsAACOAAFuAAAuCCsLCCnlCCiHAAFCCCkhAABsCCmJAAIeAACOCCrBCCqbAABcAACCAAFsAAAuCDLLCDEJCCxlAAIeCC9bCC0RAAAgCC8BCC3DAADQCC5HAAAQCC7hAABsAACeAAAwCDDBCDAHAAAQCDChAABsAACeAAHGCDGhAABsCDKHCDJlAAFCAAHyAACOAAAuCDOXAABSCD2NCDRHAAAqCDvjCDUJAAC-CDoDCDXFAABYCDfbCDahAABsCDeLCDdlAABIAAGkAAAyCDnLCDilAABICDmBCDlRAADKAACCAAHGAAAyCDuLCDrlAABICDthAABsAAGkAAAyCDxhAABsCD1LCD0lAABIAAFkAAA8CE4LCEPFCD6hAABsCEIlCD9HAAFCCEHjCEADAABYCEEBCEDJAACcAABMCEGJAACcAABMAACgCEOjCENJCEMHAAC8AACeAABMAAFkCE3JCEijCETHAAC8CEbbCEaDCEXBAAByCEZRAAAgAAAwAACQCEhBCEgDCEfRAADKAACCAACQAAHGCEuRCElbAAAgCEtDCEohAABsCEsHCErBAAAGAAHGAACgAACQCE2BCE1lCEyHAAFCCE0hAABsAACgAAFkAAAwAABMAAAuCFjHCE8hAABsCFWjCE_JAAC8CFVlCFCLAAFCCFUTCFFXAABgCFRFCFIDAABYCFOBCFLRAACaCFNNAAAqAAAuCFQNAAAqAAAuCFTNAAAqAAAuAAAyAACiCFilCFZLAAFCCFhJCFcNAAAqCFgXCFfTAAHaAABKAAAuAAGQAACiCF5jCF4LCF1lCFoNAABICFsTCFrXAABgAABuCFyDCFvFAABYCFxJAACcAAAQCF0JAACcAAAQCF3hAABsAACiAAAcCF7hAABsCGHLCGGlCF_NAABICGFJCGETCGDXAAEUAABuAABKAACOAACiAAAcCJOPCHvhCHSHCGNNAACICGPXAABQCGtTCGaRCGTjAABKCGVJAAAQCGZLCGYlAAE8AAHyAAAuCGsLCGdJAAAQCGlDCGgFAAGcCGkBCGjbAAHMAACCAAAwCGrBCGojAABKCGqlAAE8AAHyAACmAAAuCHRJCHADCGxjAACOCG5RCG0BAAAGCG4LCG3lAAE8AAFkAAAuCG_bCG8BAADwCG-FAADWAAAwAACCCHQLCHJRCHEbAADgCHIBCHHFAADqAACQAAFOCHPBCHMjAACOCHOlAAE8AAFkAAAIAAAuAABMCHUXAABQCHuNCHlJCHYTAAHmCHajAAC-CHgbCHflCHeLAABIAAA6AAFkCHkLCHjlAABIAAFkAAA6CHtTCHsLCHplAABICHrjAABKAAEwAAA6AAA-AAIcCITjCISlCIBLCH0NAABICH6TCH3XAABgCH5HAAH4AAIcCH8JAACcCIAHCH_XAAHOAABMAAA-CIJTCIEXAABgCIINCIHHAACSAAA6AAAuCIRJCIMNAAC-CIQXCIPHAAHiAAA6AAAuAAAyAAEyCJBHCJATCIXJAAAQCI_LCI-lCIbNAABICIvbCImDCIfBAAHKCIhFAAAYCIjRAAHECIlXAAHOAAAwCIoRAAHECIuFCIrBAABcCItXAAHOAACmAAACCI3FCI2RCIzBAAHICI1DAAAYAADAAACCCI9BCI8RCI7DAAAIAAACAACCAAIKAAEyAABOAABCCJNLCJMlCJFNAABICJLTCJKJCJJXAAEUAAIcAACOAABCAAEyAAA6AABWCL5NCL4XCJ1TCJcPCJVhAABQCJXHAABuCJZJAABMCJbjAABgAACOCJeJAABMCJgjAABgCJwLCJjlAABICJpRCJoHCJnhAACIAACiAAGUCJvbCJuHCJthAACIAACiAAGUAAAmCJ0HCJzhAACIAAGQAAAcCK3PCKIRCJ5hAABQCJ7HAABuCKDJCJ-jAAC-CKClCKBLAABIAAA8AAFkCKHlCKGLAABIAAAyAAGkCK2bCKdFCKMhAABQCKOHAABuCKWJCKRjAAC-CKVLCKUlAABIAAFkAAA8CKcZCKbLCKalAABIAAGkAAAyAAA-CKplCKgLAABICKoJCKjhAABQCKljAAC-CKnHAABuAAA8AAAyCK1DCK0BCKthAABQCKvHAABuCKzJCKyZAAEAAAEyAAGkAACyAAAaAACCCLVlCK6LAABICLUJCLTHCLCDCK_hAACICLBjAAC-AABKCLSZCLFhAACICLRFCLMBCLJRAAAwCLLbAAE4AACCCLQRCLPbAAAoAAFOAAAIAAG2AABWAAAcAAAyCL3jCLYJAAC-CL2HCLnRCLeDCLdhAACIAACiCLmFCLlZCLibAAAoCLkBAAAwAADSAABWAAAaCL1bCLsFCLrhAACIAACiCL0LCLzBCLyDCLxhAACIAACiAAAaAACyAAAyAAAmAAAQAAFkAAAOCPvLCPuXCN3TCMmPCL_hAABQCMBjAABgCMHJCMEHAAAQCMGlAAEeAAG6CMlZCMYDCMRRCMMBAAAICMOFAACQCMQbAAAgAABcCMXbCMUBAADQCMWFAACQAAEsAACCCMkFCMfBCMcbAADUCMeRAAAwAACCCMjRCMibAAAgAAFMAAFyAAACAABUCNGRCMpjAABgCNFHCNAhCMtlAAE8CM3DCMwBAAAICMyFAACQCM2ZCM1bAAEEAABcAABWCM_FCM6BAAAwCM-bCM9ZAAEEAABWAAFuAAEgCNEJCNDlAAEeAACiAAIMAAAMCNclCNbHCNKJAAEeCNUFCNNDAACQCNTBCNSZCNRbAAFaAACCAABWAAFyCNaBCNXhAAE8CNZjAABgAAIMAAEsAAAMCN2bCNfjAABgCN1JCNqFCNpZCNoHCNlBAAEQCNnDAACQAAFsAAAMAABWCN0BCNzhCNyHCNxDCNwZAAESAABWAAEgAAAMAACiAACyAAFqAAAmCPtJCOolCOhHCN8hAAE8CN-jAACcCOgZCOPFCOGBCODbAAFaCOFRAAAwAACCCOOPCOJDAABGCONRCOMbAAAgAAFOAAAIAABKCOfDCOYBCOXPCOURAAAGCOWbAAESAACCAABKCOeRCOdPCOcbAAAgAABcAABKAAEsAAG2AABCCOnPCOkhAABQCOmjAACcAAG4AAAMCPsjCPVDCO8hCOxRCOuPAABQCOwHAACOAAAMCOzFAABYCO7bCO6BCO3HAACOCO5PAABQAAAMAACyAAAmCPKRCPJPCPIHCPBBAAAGCPDFAABGCPHZCPGbAAAgAABcAAEyAAG6AACiCPUbCPNFAABYCPTBCPSHCPRZAAESAAEyAAG6AACyAAAmCPrFCPmbCPdhCPaPAABQCPcHAACOAAAMCPlPCPkZCPhBAADUCPjRAAAgAAAIAAEyAACiCPqRCPpBAAAwAADSAAAmAAAaAAFkAAFmAAAOAAAKCeKXCZfPCVITCSdfCQoJCP3HAAAQCP5NAABMCQnLCP8lAAEUCQSRCP_bAAAsCQJFCQCDAACQCQEBAAAwCQIhCQHjAABKAAFuAACICQRBCQQhCQNDAAAICQPjAABKAABYAACIAADGCQmbCQdBCQWDAAB6CQYFAABcCQchCQbjAABKAABYAACICQlFCQgDAACQCQkjCQjhAABKAACIAAEqAAEuAACCAACACR0jCRRFCQsDAACQCQ-RCQvBAAAwCQ3HCQyNAABuCQ0lAABiCQ2bAAAsAAF8CQ5bAAAsCQ9LCQ8ZAABSAAESAABeCRKNCRBHAABuCRDZAABSCRJLCRGlAABiCRIhAABKAAEyAAA6CRQBCRNlAABiCRPbAABcAACCAAF-CRjNCRUHAABuCRWhAABKCRiLCRZlAABiCRdRCRcZAABSAAEyCRhBCRgZAABSAAEyAAEuAAEkCRzLCRmlAABiCRuBCRtDCRqbAAB6CRsRAAAIAACCAAACCRyRCRxbAAAsAADGAAEuAACACScLCR5HCR4NAABuAAC-CSJDCR8FAACQCSCbCR_BAAB6CSBRAAAsAAEuCSIBCSHhCSGRAAAIAACCAACOAADGCSTBCSSFCSNZAABSCSRlCSQNAAHeAAC-AAEwAABYCSbRCSWbAAAsCSaNCSZZAABSAAESAAC-AAEqAAFwCTxNCTGFCShHAABuCSjJAABMCS3jCSmhAABKCS2ZCSvbCSqBAADUCSsDAACQCSuRAAAgAAEoCS1RCSyDAACQCS0BAAAwAADwAACCAABsCTFZCS-BCS7bAADUCS9RAAAwAACCCTADAACQCTEbCTDRAAAgAAEqAAByAAC8CTgBCTJJAABMCTXDCTMHAABuCTSZCTPRAAAICTRbAADQAACCCTWhCTVjAABKAAC8AABsCTfLCTaHAABuCTejCTdhAABKAADWAABYAAAACTwRCTvbCTkHAABuCTmJAABMCToZAAAgCTuLCTtjCTshAABKAABsAAC8AAA6AABcAAEsCVHLCUiJCT1HAAAQCUhhCUMRCT5jAABKCT_BCT8DAAAICT-FAAAwAABYCUHFCUCDAACQCUGbCUFZAAAgAAAqAAByCULbCUKZAAAgAAAqAABcCUgbCUXFCUQjAABKCUSDAACQCUWBCUVZAADUAAAqAAEqCUfBCUajAABKCUeDCUdZAADQAAAqAABYAAEsAACCAACICVGjCU1BCUmhAABKCU0ZCUtDCUqRAAAICUsbAADQAACCCUzFCUwRAAAwCUybAADUAACCAAACAABsCVBRCU4hAABKCU8bCU7ZAAAgAABsCVADCU_FAACQAABcAAFMCVFDCVEFAACQAAEsAAFyAAC-AAAKCZejCW3fCVwHCVNNAABuCVRlCVQLAAHOAACACVhFCVgJCVVDAABGCVbbCVYBAABcCVaRAAAsAAAICVfBCVeRAAAwAACCAAFOAAHoCVvDCVqBCVpJCVmbAAD0CVoRAAAGAACCAAHoCVuRCVtbAAAsAADGAAEuAAAUCWuhCWPDCV0FAAHQCWCBCV_JCV4NAAFeCV6bAAHSCV-LCV9RAABqAACCAACACWBZAABSAAA-CWORCWFZAABSCWNLCWMJCWJlAABkCWLbAAAsAADGAAA-AAA6AAEuCWjJCWSNAAFeCWiFCWbbCWWBAABcCWaLCWZRAAAsAAAIAACACWhLCWgBCWfRAAAwAACCAAFOAACAAAAUCWpBCWoFCWnZAABSAAA-AAAUCWtRCWsbAAAsAAFOAAAICW2LCW1JCWylAACcCW0ZAABSAAEyAAHCAAEkCYPNCXiFCW7HAABuCXPJCW-hAAFeCXOLCXBDAAACCXNZCXIbCXFBAADUCXHRAAAgAAAICXMBCXLRAAAwAACCAAFOAABsAAEkCXhZCXghCXZbCXUBAADUCXWDAAHQCXYRAAAgAAAICXfRCXcDAAHQCXeBAAAwAAFOAACCAAHCAAA-CYODCX5RCXmHAABuCXwhCXpJAAFeCXvZCXsBAABqCXubAAAgAABcAAA-CX4ZCX3JCX0BAACmCX2bAAAgAABcAAHCAABsCYNBCX8HAABuCYGJCX_hAAFeCYFLCYEZCYDbAAEAAACCAABsAAEkCYMZCYLbCYKhAADAAAHCAACCAAA-AAEsAAAUCZdLCZcJCY7FCYohCYVHAACOCYfRCYYBAAAwCYaDAAHQCYebCYdZAAAgAAAqAAFOCYnbCYiDAAHQCYmBCYlZAADUAAAqAAAIAACCCY6ZCY5HCYybCYtBAADUCYvDAABGCYxRAAAgAAAICY4RCY1BAAAwCY3DAABGAAFOAACCAACIAABsCZbDCZQBCZHhCZARAABqCZCHAACOCZGbCZFZAADAAAAqAACCCZPHCZOZCZLRAAAGCZNbAAESAACCAABsAACICZaRCZZbCZUZAAAgCZYhCZXHAACOAAAqAABsAABcAAEsAAAUAAFmAAAKAAHACcbTCbCNCZjJAABMCaPHCaOhCZnjAACgCaNLCZqlAAE8CZ-RCZ1DCZuBAAAICZwFAACQCZ0bCZzZAAAoAABWAADGCZ9FCZ4BAAAwCZ8bCZ7ZAAAoAABWAAFuAABYCaIBCaHbCaGZCaDDAAF0CaFFAAE4AABYAABWAACCCaMFCaLDAACQAAEqAAEuAAFwAAGMCbBLCbAjCanFCaUDAACQCaeRCaXBAAAwCadbCachCabZAAA4AABWAAGMAAF6CambCalBCakhCajZAADkAABWAAGMAAAGAACCCazBCayDCaxhCasRAAAICawbCavZAADAAABWAACCAAGMAAF4Ca_RCa-bCa3fAAAsCa9hCa8DCa7ZAAA4AABWAAF2AAGMAADGAAEuAAGSAAAcCcaHCcZLCcYhCbvJCbIlAAE8CbcRCbbZCbMbAAFKCbUFCbPBAAAwCbRDAACQCbTjAACOAAFuCbaBCbXDAAAICbZjAACOAABYAADGAABWCboBCbnbCbmZCbhDAAESCbjFAAEQCbljAACOAABYAABWAACCCbuFCbrDAACQCbtjAACOAAEqAAEuCcHRCb8DCbzFAACQCb1BAAAICb7bCb6jCb5ZAAA4AABWAAC-AADGCcGjCcBbCcAZAAA4AABWCcFBCcEFAAAwAAACAAF8AAC-CcTBCcSbCcRjCcQZCcNDAADACcPFAADkAAACAABWAAC-AACCCcXDCcWFAACQAAEuAAF-AAGMAACAAAASCdVJCdUjCdNNCdMhCc3FCciDAAACCc2ZCcrbCcmHAACOCcoBAAIKCcqRAAIgAAAICctHAACOCc1LCcwfAABUCc0BCczRAAAwAACCAAFOAAAcAABWCc7fCc6ZAABUAABWCdLDCdERCc_BAACmCdDbCdCZAAIgAABWAABcCdKBCdJbCdIZAADAAABWAACCAAEsAAAUAAGMCdTHCdSLCdRhAACOAAGMAACAAAASAAHACeJLCeIHCeBNCeAhCdblAAE8Cd_jCduFCdtZCdmbCdhBAAE4CdjDAAEiCdlRAAAoAAAICdoDAAEiCdsBCdrRAAAwAACCAAFOAABWCd-DCd3RCd2ZCdzbAAAoCd1BAAGWAADGAABWCd9BCd8ZCd7bAADAAACCAABWAAEuAAAUAAFkAAGMCeHfCeGhCeFlAAE8AAHoAAGMAAFmAAAQAAAyAAAW"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1463
