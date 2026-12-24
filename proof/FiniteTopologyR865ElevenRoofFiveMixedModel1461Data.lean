module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1461

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1920, 1856, 448, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [129], [257], [68], [513], [132], [258], [514], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49206, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540726, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨461, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨294966, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨411, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨664, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨771, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨541957, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542214, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1192, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296197, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12672, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨13608, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨2566, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨14664, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13080, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨208896, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨541101, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786861, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2309, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨196992, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨542888, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788648, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198789, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨50515, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2387, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨221224, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1331, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨2248, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨222336, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27653, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨655443, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655365, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26115, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨37253, ⟨[(1,6), (4,6), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197251, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199243, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨38112, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27235, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨36936, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59907, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57427, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨254024, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592000, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417792, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨328832, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨853, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨58192, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57349, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3126, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨58118, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨360520, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394496, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨396293, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨20520, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨327720, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨53894, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨361094, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352640, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨254598, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨718, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨49838, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57800, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25000, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨330824, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198984, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨197928, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨199725, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨196685, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨12931, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨352899, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨58059, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25259, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨24627, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨25392, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨254672, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53968, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361168, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393267, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨221872, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [132]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨396371, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨21168, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨328368, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨196635, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨394755, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨198187, ⟨[(1,6), (2,6), (0,7), (3,7), (2,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨787717, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329037, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (3,8), (0,10), (3,10)], [66]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787795, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788048, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656208, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22710, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨543280, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655816, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22040, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨692608, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨55832, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363032, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨547352, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656736, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨626688, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨2206, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨1381, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨234848, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42336, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59547, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12315, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨667720, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696320, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨237640, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1638, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨233477, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨40965, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656995, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233555, ⟨[(1,6), (2,6), (2,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41043, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨235107, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42595, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50694, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53278, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36894, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38446, ⟨[(2,6), (4,6), (0,7), (3,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨239150, ⟨[(2,6), (4,6), (0,7), (3,7), (2,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237598, ⟨[(2,6), (4,6), (0,7), (2,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨245805, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300568, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨425989, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨673024, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393640, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨672168, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨14923, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨414080, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨551168, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨551427, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨544840, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50437, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300160, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨394032, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨548947, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37510, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692867, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨12365, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (1,9)], [66]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656134, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548869, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38070, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨693427, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨236595, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658483, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656694, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657664, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨235776, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428288, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51507, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43523, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨800072, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671795, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨657923, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428547, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨217139, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨252419, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426758, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15405, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨426067, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414339, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨631168, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨41734, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41374, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41416, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606248, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨589896, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590470, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606643, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨590291, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606896, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590213, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23582, ⟨[(2,6), (4,6), (0,7), (2,7), (3,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨41808, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590544, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27731, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨393899, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨14547, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨14469, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨693016, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨22752, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨693544, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨296454, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨669230, ⟨[(2,6), (4,6), (0,7), (3,7), (2,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13867, ⟨[(1,6), (2,6), (0,7), (3,7), (2,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨430107, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,9), (4,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨667678, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (1,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787974, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786486, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20915, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨329240, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨328987, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨13491, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨50376, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360478, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42294, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨329952, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨789040, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360837, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360915, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53715, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26976, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨362779, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55579, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14622, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨26934, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨426699, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341248, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨297520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨304384, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨303528, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨303155, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨632104, ⟨[(0,7), (3,7), (1,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨303920, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨304283, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨630811, ⟨[(1,6), (2,6), (0,7), (2,7), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨296094, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589854, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨304643, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨631427, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨631987, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨591030, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303787, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨295598, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328115, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨299443, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [66]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨299048, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨299696, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [132]⟩⟩,
  .edge ⟨21787, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨544798, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198867, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨300315, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,9), (4,9)], [66]⟩⟩,
  .edge ⟨197811, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨545157, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨395616, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨405544, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨395574, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨217904, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨197400, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨218368, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨219446, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨198942, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,10), (1,10)], [68]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨414488, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨416030, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨413723, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨197454, ⟨[(2,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨13134, ⟨[(2,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨549638, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549712, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394395, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [66]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨799877, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541896, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨799955, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13541, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨545488, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨864261, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (1,9), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨406656, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨197861, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨602117, ⟨[(1,6), (4,6), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549320, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602960, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨603488, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428187, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602886, ⟨[(2,6), (4,6), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545414, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545235, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨542035, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542288, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨547099, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543027, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426440, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426832, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨247112, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨246917, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨246995, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨672923, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨673283, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨50334, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨607768, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨607360, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨607515, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨864339, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses038 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51368, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037 ++ witnesses038

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BnAfA7xdATGVAIdRAAGbAABaADWnAAJXAAAcABrNAAMLAAAEAAWPAAPHAAGsAARZAAA0AATjAAEgAAVhAAJaAAAyAA0JAAZTAAEMAAfBAAcDAABEAAeFAAAUAAAsAArZAAiHAABoAAkhAADoAAmjAAEgAAqDAApFAAAqAABCAABeAAtjAAEgAAzhAAyDAAxFAAAqAAGOAACoAAAyABSFAA3BAAAUABHHAA6hAAF2ABCTAA9DAAAYAA_ZAABoABBjAAEgAAAyABEZAABoABGjAAEgAAAyABRTABKDAAAYABMjAAEgABQZABPhAADoAADGAAD0AAAQABaHABVZAABoABXjAAEgABZhAAF2AAAyABcjAAEgABqDABlhABgZAADoABkBABjTAAASAAAQAAGOABpBABoTAAASAAAQAABCAADqACjFABuBAAAUACEDABxTAAAYACDJAB0LAAAAAB6ZAB3HAAEQAB5PAAA0AABMACAhAB9PAAJaAB_HAAHeAABMACCjAAEgAAAyAABYACSZACHPAAA0ACRHACKhAADoACMjAAEgACQJACPTAADcAABeAAH4AABMACYPACVhAAJaACXjAAEgAAAyACiHACbjAAEgAChhACgJACfTAAJYAACoAAGMAAAyAABMACrPACmZAAA0ACojAAEgACqhAAJaAAAyADVHADCZACvhAADoACxjAAEgAC5JAC0TAADcAC4BAC3DAAH0AAAsAABCADBDAC8LAACKADATAC_BAAASAABCAABYAAAqADEjAAEgADUhADNJADITAAJYADMBADLDAAJcAAAsAAGOADTDADSBADRTAAASAABYAAGOAAAqAAAyAABMAFwlADZjAACGAEHZADcPAAA0ADyHADrJADgTAADcADmDADjBAAH0ADlFAAEQAABUADoXAAAcADqhAAGyAAByADtNAABoADvXAAAcADxhAAGyAAByAD0XAAAcAEGNAEDFAD4BAAAgAEADAD7LAAAGAD9TAAEOAD_JAAAqAAAQAEChAAGyAAByAEFhAAGyAAByAABMAFDFAEKBAAAgAEqDAENTAAEOAEbNAEQLAAAGAESXAAAcAEahAEVHAACEAEXJAAAqAEZPAAB2AAAQAAAyAEpHAEmJAEfPAAHcAEhLAAAAAEjXAAAcAElhAAGuAAAyAEoXAAAcAABYAAD2AEsXAAAcAE2NAE1hAEwHAACEAE0TAEzJAAEMAAD0AAFcAAAyAFCHAE7PAE6hAAB2AAAyAFBhAFAJAE_TAAGmAACoAABSAAAyAAD2AFdNAFGXAAAcAFchAFJHAACEAFbBAFSJAFNLAAAGAFPDAABEAFRTAAEMAAAsAFaDAFVLAAAGAFXPAAB2AFZTAAASAAAQAAGeAABUAAAyAFvHAFgXAAAcAFuhAFtBAFoJAFlDAAGoAFnTAAGmAAAsAFsDAFrTAAASAABYAAAqAABUAAAyAAD2AHULAFzNAAAWAF7ZAF2PAAA0AF4HAACKAF6XAAAcAABMAGlBAF-XAAAcAGSHAGLJAGCDAABKAGEPAAAaAGKhAGHFAAEyAGJTAACwAAAsAAByAGRTAGODAAASAGQFAAEyAAAqAABYAGcJAGVDAABKAGbhAGYFAAEyAGaTAACwAAAsAAF2AGkPAGfFAAEyAGjDAGiTAAASAABYAAAqAABMAHDHAGoPAAAaAG4hAGrXAAAcAGzDAGyFAGvJAAAAAGxTAAEOAABYAAGOAG3JAG2TAACwAACoAAGMAHCFAG9DAG8XAAAcAAByAHBJAHATAACwAACoAAJeAAIqAHTFAHMDAHHXAAAcAHJJAAAAAHLTAAEOAABYAHSJAHPXAAAcAHRTAACwAAEoAAD0AAE-AIcNAIRHAHYPAAGsAH4JAHbZAABoAHnBAHeXAAAcAHgDAABEAHmhAHjFAAEyAHlTAAEMAAAsAAByAHxhAHqTAAEMAHsXAAAcAHwDAHvFAAAqAAGOAACoAH3FAH0TAAEMAH2DAAAqAACoAAIqAIOhAH7jAAJMAIFBAH-FAAEyAIEDAIBTAAASAIDXAAAcAAG2AAGiAINDAIMFAIJTAAEOAILXAAAcAAG2AABUAAC8AIQXAAAcAAByAITXAAAcAIbPAIWZAAA0AIahAIZjAAA8AAICAACMAABAAAAIAIfXAAAcANvPAK2NAIjHAAGsAJzTAImJAAEMAJKFAIpDAAEOAIrZAAA0AI7BAIubAAB8AIwLAAAWAI2jAIzhAAJOAI1lAAEeAACMAI6hAI5lAAB2AAICAAAyAI9LAAAWAJFjAJEbAJBhAABOAJDlAAB0AACMAAD0AJJhAJIlAAB2AAC8AADGAJMZAAA0AJgnAJPLAAAEAJRhAAJaAJZjAJUbAAD4AJYBAJXDAAJUAAHEAAA6AJfDAJebAJdBAABWAAA6AAAyAAIOAJyjAJxBAJqDAJllAADIAJnLAAAWAJphAABeAACMAJsLAAAWAJwhAJvbAABOAAHEAAHeAAA6AAFOAJ1LAAAWAKfjAKKhAJ5bAABOAJ7ZAAA0AKDBAJ-FAAJOAKCJAKBDAAJQAAAsAAAwAKJDAKIJAKHFAAAqAAA6AAAwAAASAKelAKNbAAB0AKPZAAA0AKXFAKSBAAEeAKWDAKVJAAAqAAAwAAASAKdDAKcBAKbJAAFoAAAwAAA6AAAsAACMAK1nAKihAAJaAK0JAKtBAKqbAKnDAABuAKpFAAB8AAAsAKsZAAA0AAAyAKvZAAA0AKzDAKyFAAAqAAA6AAASAAIIAAFOAMITALZDAK6FAAEOALYBALLjAK-lAADIALAhAABeALILALDZAAA0ALFHAAAaALHbAABWAAAuALKnAAJUAAAIALNZAAA0ALPbAABWALXHALWhALTLAAAaALVlAAB2AAIAAAAyAAAuAAA6ALbZAAA0AL1HALeJAAAQAL0BALzFALibAAB8ALsjALlhAAJOALnLAAAaALplAAEeALrnAABUAAAIALyhALvLAAAaALxlAAB2AAIAAAAyAAAqAABGAMHbAMCjAL5hAABOAL_FAL8BAAB8AL-nAAD4AAF2AMBnAAD4AAF2AMGhAMFnAAJaAAFOAACgAAAuANuJAM9FAMiDAMNHAAJWAMPLAAAAAMZhAMSZAAA0AMYbAMVjAABOAMXnAAJaAAFOAAAuAMhjAMglAMdbAAB0AMfZAAA0AAAuAACMAACgAM8BAMlbAAB8AMnZAAA0AMzjAMqhAAJOAMyHAMtLAAAaAMvlAAEeAMxnAABUAAAIAAAuAM7HAM6hAM3LAAAaAM5lAAB2AAIAAAAyAAAuAAASAM_ZAAA0ANdjANObANDhAABOANNBANMDANHLAACyANJlAAB0ANLnAAD4AAAIAAAsAAA6ANcHANbBANaDANTLAAAaANVhAADGANXlAAIeANZnAAJSAAAIAAAsAAA6AAAuANtnANghAAJaANsHANrBANkLAAAaANqDANpbANolAAHYAAIAAAAyAAAsAAA6AACgAAFOAABYAQjNAPWnANzLAAAEAOLHAN2ZAABoAOKbAOFBAN6FAAB8AOAJAN9DAABuAN_TAAEMAAAsAOCjAAD4AOEhAAF2AAA8AOHhAAF2AOJjAAD4AAA8AAAkAOpTAOOJAAEMAOcFAORDAAAYAObBAOUbAAB8AOWjAABUAOaZAOZhAADoAAA8AAAkAAAOAOoDAOnBAOgjAAJUAOibAABWAOmZAOlhAADoAAA8AAAkAAA6AADqAO_BAOybAOtFAAB8AOxJAOwDAABuAAAsAAAQAO-JAO5jAO2DAABSAO4FAABUAAAsAO9ZAO8hAADoAAA8AAAkAAAQAPVDAPMjAPDbAAD4APLZAPGhAADoAPKJAPJFAAAqAAA6AAAQAAAkAPUhAPPZAADoAPTJAPSFAAAqAAA6AAAQAAA8AAASAPyFAPZLAAAWAPxjAPiHAPhhAPebAABwAPgZAABoAAAkAAByAPwlAPlBAAEeAPrDAPoTAAEOAPqJAAAqAAAQAPvJAPuTAAEMAAASAAAOAABAAAFOAQiBAQTDAP2LAAAWAQSjAQBJAP6bAABuAP8lAAFoAQAHAP_ZAABoAAAkAABAAQJlAQEbAAB0AQIZAQHhAAGyAAByAAAkAQRHAQQhAQNbAABwAQPZAABoAAAkAAByAABAAAFOAQhTAQeHAQXLAAAWAQdhAQalAACEAQcJAAEMAAGiAAByAQgJAAEMAADqAAAsAAA6ATFHARoFAQ_DAQ8JAQpZAAEQAQrLAAAAAQ3nAQuTAAAYAQ2bAQxBAAB8AQzhAAHeAQ1jAAD4AAA8AAAkAQ7lAQ6hAAGuAAByAAAIAQ-TAAEOAABYARRBARCbAAB8ARMhARLZARGLAACKARIjAAD-ARKlAAGyAAIAAAAkARQjARPnAABUAAByAAA8ARnJARmTARdhARWZAADcARYLAACwARalAAGmARcnAAJYAAAIARfZAADcARljARkbARjnAAD4AAByAAAkAAA8AAASAABGATEBASdhAR8LARtZAACKAR1JARyDARxbAACyAAAkAR0TAACwAAAsAR7TAR6DAR5bAABWAAAkAAAqAABYASQJASDTASAlAAGmASCnAAJYAAAIASHjASGDAADGAAAsASPnASKZAADoASODASNbAAHaAAAkAAAsAAFOAScTASbDASUbAABWASaZASXlAAGyASZnAADoAAAIAAAkAAAqAABYASzTASyjASpDASilAADIASoLASlbAABWASnZAACKAAAkAAG0ASxJASsZAADcASwbASvnAAD4AAByAAAkAAAqAAA8ATDnATCjATBJATADAS5LAAFaAS7bAAD4AS_ZAS-lAAGcAAG0AAAkAAAsAABYAAA8AAByAAA6AABMAnuLAe3lATKNAAAGAW8HAVZJAUGDATPFAAAAAThBATSZAACKATUbAACyATcXATXTAABqATZPAAJgATbRAAFUAAAkATejAAC8ATghAACMAAAyATjZAACKAT3XATmTAABqAToPAAJgATwbATrjAAB0ATtRAAAoATvhAACMAAA8ATyhAACMAT2RAT1jAAFSAAAyAAAkAT5hAACMAUBPAUARAT9bAACcAT_jAAEkAAAyAAA6AUFbAUEjAAB0AABCAAGOAUeTAUJXAABqAULZAACKAUVbAUORAAC0AUQhAACMAUSjAAB0AUUPAAAQAAA8AUXhAACMAUZPAAAQAUdjAUcRAAE2AAAkAAAyAUgZAACKAU-bAUvRAUkPAACcAUmjAAB0AUoXAAAoAUuFAUrBAAB8AUthAACMAABeAAAsAUxjAAB0AU9BAU0FAAB8AU8nAU7XAU4PAAA-AU6hAACMAAA8AAAsAAFAAAASAVMPAVBXAAJgAVDhAACMAVLjAVKFAVHBAAEeAVJRAAEkAAASAAAsAAAyAVOhAACMAVYBAVXjAVSFAAEeAVWRAVVXAAFSAAAsAAAkAAAyAACoAWDPAVkRAVdbAACcAVfZAACKAVhjAAEkAVjhAACMAAAyAVmXAAJgAWCTAV1DAVqFAACYAV0BAVtbAACuAVvZAACKAVxhAACMAVzjAAGKAAAyAAA6AV3ZAACKAWBBAWAFAV7bAAB8AV9jAAEeAV_hAACMAAAyAAAqAABGAABYAWFhAACMAWdjAWIbAAB0AWKZAACKAWcRAWNXAAFSAWVFAWUTAWRBAAEeAWTDAAFkAAGMAABYAWbDAWaBAWZTAAASAABYAAGOAAAqAAAkAW7RAWkXAWhbAAAoAWjZAACKAAAyAWwBAWvTAWoZAACKAWubAWrFAAB8AWtDAAASAAAqAAAyAABYAW6DAWzZAACKAW5FAW4TAW3bAACAAAAyAABYAABCAAH4AAA8AamJAXjTAXAXAABqAXiPAXDZAADCAXTbAXGRAAC0AXOFAXJDAAAAAXLjAAB0AXNhAADEAACgAXQjAAB0AXShAADEAACgAXVhAADEAXhjAXcFAXZDAAAAAXbRAAE2AAAuAXgBAXfRAAE2AAAuAAE-AAAyAABMAYxDAXmFAAAAAYKBAXpbAACyAXrjAAC8AX5RAXyZAXvPAAGkAXxXAAFUAABMAX4hAX1PAAHsAX3XAAFUAABMAAAyAYBZAX8hAAGyAYAPAX_XAABkAACgAAA8AYJPAYIXAYHhAYGnAAByAAD2AAAyAAAuAAAkAYejAYVRAYObAAB0AYUZAYRPAAEqAYTXAAFSAABMAAE-AYXbAAB0AYdZAYcPAYbXAABkAAA6AAAKAAE-AYwhAYhZAAGyAYvbAYoRAYlPAACSAYnXAAAoAABMAYuPAYtXAYsnAAByAABUAAA6AAAKAAE-AACmAZ5FAZWBAY1bAAB8AY3jAAEeAZFZAY6hAAGyAZAPAY9RAABcAY_XAABkAACgAZERAZDXAAA6AABMAAA8AZNRAZMhAZJPAAG4AZLXAAA6AABMAAAyAZVPAZUXAZThAZSnAAByAAD2AAAyAAAuAAAkAZ4RAZpXAZajAAFSAZcbAAAoAZiZAZfhAAGyAZhPAABkAABeAZohAZnPAZmnAAByAAD2AACoAAAyAZ3PAZwjAZtZAAEqAZvbAAB0AAEoAZ2hAZzZAAGyAZ1bAACSAAEoAABgAABMAAASAaRRAaQXAZ9jAAFSAaHhAaGPAaBbAAAoAaDZAABkAaFnAAByAAD2AACWAaJbAAAoAaPBAaOPAaNZAABkAAAyAACWAACmAAAsAabjAaUbAAB0AaaZAaZPAaYXAABkAAAsAACWAAIYAalhAaknAafZAADoAajPAaiXAAByAAAsAACWAAFAAAIWAc2FAbPBAaqbAAB8AasjAAEeAa2RAazPAawZAABcAayhAAG4AAAyAa1XAAA6AABMAbCZAa5hAAGyAbBPAbATAa9DAACOAa_XAABkAACgAAIIAAA8AbOTAbNXAbMPAbLhAbIDAAAsAbKnAAByAAD2AAAyAAAkAAAuAAAwAcHRAbejAbTbAAB0AbVXAAFSAbdPAbYZAAEqAbcDAbbTAAFkAABYAAD0AABMAb8DAbvTAbibAACAAboZAblPAACOAbnXAAAsAABMAbuhAbrPAACQAbtXAAAsAABMAAAyAb7PAb6XAbzbAAAoAb1ZAABkAb5hAb4nAAByAAD2AAAyAABYAAAQAcGhAb_ZAAGyAcFbAcCXAAAoAcEPAACSAABMAAD0AADGAcvPAciTAcVDAcMZAACOAcOhAACQAcQXAAAsAcUjAcTbAAB0AAAuAACgAchXAcYZAABkAcgbAcbjAAB0AcfhAcenAAByAABSAADGAAD0AABGAcuXAclZAABkActbAcojAAB0AcshAcrnAAByAADUAAIIAAAwAABYAc1DAc0TAczXAAAsAABMAAAQAAAOAeEXAdVRAc6jAAFSAc8bAAAoAdIZAc_hAAGyAdHDAdGBAdDPAABkAdFTAAASAAAQAACmAAAqAdUBAdTnAdSDAdNTAAASAdRPAdQhAAByAAAyAAAQAAAqAAD2AAE-AeDDAd2BAdpTAdabAABsAdcjAAFeAdiZAdfhAAGyAdhPAABkAAA8AdoPAdnhAdmnAAByAAD2AAAyAAAkAd1PAdsZAABkAd0bAdvjAAB0AdzhAdynAAByAADUAAIIAAAwAAAQAeCPAd5ZAABkAeBbAd8jAAB0AeAhAd_nAAByAABUAACmAAE-AAAKAAAqAe2DAe1PAegRAeRhAeKbAACSAeMZAAGyAeQBAePTAAASAABYAAE-AebjAeUZAAEqAeWbAAB0AeaBAeZTAAASAABYAAE-AefBAeeTAAASAABYAACmAeqjAejbAAB0AepZAeoBAenTAAFqAABYAAA6AAAuAe0hAetZAAGyAezBAeyTAexbAACqAAAuAABYAAA6AACgAABMAAAqAkDnAe6NAAAEAhOXAgFPAfWRAe_bAAAoAfBHAAA-AfDZAABkAfRBAfMJAfHDAAFUAfJhAAByAfLjAAFOAAAyAfOhAAByAfQjAAFOAAAyAfThAAByAfVjAAFOAAAyAfYHAAA-AfyTAflDAfcFAAAsAfiBAffbAABsAfhjAAFcAACGAfkhAAByAADOAfnJAABqAfphAAByAfxBAfwFAftbAAB8AfvZAABkAAHKAAAqAAGoAf0hAAByAf-BAf7bAf4FAAB8Af6jAAD4AACGAf9ZAABkAAHKAgEJAgDFAgCDAAAAAAASAADOAAGmAgnRAgIbAAAoAggJAgXDAgMBAAFUAgOFAAAAAgUZAgRTAABqAgThAADoAAB2AgWjAAFOAAIsAgZTAABqAgbjAAFOAgfZAgehAADoAAB2AAIsAgmhAgjZAADoAgljAAFOAAIsAAB2AhNhAgqHAAF0Ag6BAg3bAguFAAB8Ag0TAgxDAABsAgzJAABqAAAqAg2jAAD4AACGAg5ZAADoAAAkAhCJAg9TAABqAhBDAhAFAAAAAAAKAAASAhMDAhFZAADoAhLbAhKFAhJTAAAsAAAQAAAKAAAkAAAOAAB2AiyFAiNHAhqDAhTJAAAAAhfbAhWBAAB8AheTAhZRAACAAhbPAACYAhdhAAF0AAB2AABYAhhZAACKAhjhAAF0AhpPAhoRAhnTAACYAABYAAHKAAB2Ah2BAhtbAAB8AhvhAAF0Ah1PAhyRAAA2Ah0ZAACKAAHKAAB2AiCjAh5hAAF0AiBPAh8RAAEmAiAJAh_TAAAQAAASAABGAAB2AiEhAAF0AiMPAiLRAiKJAiJTAAAQAADIAADAAACGAAB2AixhAiYBAiRbAAB8AiXPAiUZAADoAiWRAAGAAAAuAABMAigDAifPAicTAAF4AieJAAAAAABYAABMAiqJAipPAikTAAF-AioRAinjAAA8AADIAAASAABMAiwPAivRAiujAAA8AADAAABGAABMAACeAjeHAi1hAAF0AjNjAjMPAi5RAAEmAjBJAi8TAAAQAjABAi_DAAFaAAAsAAA6AjLBAjKDAjJTAjGZAACKAjIbAACuAAHKAABYAAAqAAA6AAB2AjdBAjcPAjbRAjWJAjTbAACcAjVZAACKAAAyAjaDAjZTAAASAABYAAAqAACGAAB2AACIAkChAkBPAjwRAjjjAAA8AjvBAjqJAjnDAAF6AjpTAAF-AAAsAjuDAjtTAAASAABYAAAqAACIAkABAj5TAj4jAj1DAABeAj3JAAF-AAAqAACGAj_DAj-JAj9jAAFaAACGAABYAAAsAAA6AABMAACeAntXAkGNAAAWAlyFAlDJAkKDAAAAAkePAkNZAABkAkVbAkQRAAAoAkSBAAB8AkUTAABqAAASAkXHAAJgAkdRAkcjAkbhAAA8AAF2AAD2AAFYAkyRAkhbAAAoAkxhAkqZAkljAAFQAknTAABqAkpBAAA6AADIAkwjAktBAAA6AkvTAABqAACoAAIsAAB2AlCjAlBhAk6bAk3BAAB8Ak5TAABqAAASAlAZAk9BAAD-Ak_TAABqAAASAAAkAAB2AACGAlxTAlGDAAAsAlcBAlJbAAB8AlTZAlMPAABkAlShAlPjAAD-AlRRAAA6AACGAAB2AlVRAAA6AlbjAlahAlZHAAEaAAFYAAHKAACGAlwRAllPAlgHAAJgAliZAABkAlkbAAAoAAD0AlnbAAAoAlvZAlqHAACKAluhAltjAAFQAABSAAB2AAIkAADQAADSAmsRAmPJAl2TAABqAmCPAl5HAAJgAl7ZAABkAl9bAAAoAmBBAmADAAFUAAGgAAE-AmODAmFBAAFUAmHbAAAoAmNZAmMhAmLjAAFQAABUAAB2AAIgAAGgAmdPAmSHAAJgAmchAmVjAAA8AmbDAmYbAAAoAmaZAABkAAD2AAAqAAF2AmrTAmqDAmhBAAASAmjbAAAoAmpZAmohAmnjAAFQAABUAAB2AAIgAAAqAADSAnsBAnRTAm6PAmxHAAJgAmzZAABkAm5bAm2DAABsAm4JAABqAAAqAAFYAnEbAm9DAABsAnDhAnCjAnBJAABqAAAqAACGAAB2AnQZAnHHAACKAnPhAnOjAnLDAAFiAnNJAABqAAAqAACGAAB2AAAkAndHAnUPAAJgAnchAnbjAnaDAnZJAADGAADSAAGgAACGAAB2AnrJAnqDAnhbAACyAnpZAnkPAABkAnohAnnjAAFgAACGAAB2AAFYAAGgAADSAADMAAEiA1UlAs3bApYRAnzjAAB0AodBAn2FAAB8AoaNAoFJAn6DAABuAn8TAAB6AoCPAn_HAACaAoBXAAAoAAAsAoEXAAAoAAAsAoPPAoIHAACaAoKXAAAoAoODAoNTAAASAACwAAB-AoZHAoSXAAAoAoUhAACEAoYDAoXTAAASAACwAAB-AAAaAocXAAAoAACCAo7PAo4NAohHAACaAotTAokJAAB6AomhAACSAosDAopFAACAAorXAAAoAACkAADGAovhAACSAoxXAAAoAo3DAo2FAo1JAAAqAACwAACkAADKAo6XAAAoAACCAo9XAAAoApXNApKTApBJAAB6ApFhApEHAACEAAAaApJDApIFAACAAABCAAH8ApOhApNHAACEAAAaApWDApVHApUFApTJAAAqAACwAABCAAAaAABeAACCAq-BApbjAAB0ApdFAAB8AqRNApwDAphJAABuApvTApkXAABsApqhApnHAACEAppPAACqAAAaApuPAptHAACsAACiAAA8AACwAp8HApzhAACEAp7PAp2XAABMAp6JAp5TAAAQAAAsAAB-AAA8AqQhAqJJAqIPAqBTAAC6AqHXAqEZAABkAqGnAAByAAFAAAAsAAAaAqPXAqOPAqNnAAByAAFMAAAaAAB-AACiAq9XAqoTAqVDAABsAqnnAqghAqZZAADoAqfJAqcHAADiAqePAAByAAAaAAAqAqmHAqlJAqkPAAAQAAA8AAAqAACiAADmAq8nAqzhAqsPAAByAqyDAqxHAqwJAAHaAACwAAAaAAD8Aq7HAq6DAq5JAq4PAADyAAA8AACwAAD8AACiAADmAACCArAjAAB0Ar8NArnhArEHAACEArYJArXPArITAAC6ArSXArLZAABkArRDArOFAAAqArQnAAByAABUAAASArWDArVFAAAqAAA6AAASAAAaArmDArlPAreFArdTAACQAACwArkXArhZAABkArjnAAByAABUAAA6AAAaAABKAr7HAr6PArrXAABMAr1DAr0FArvZAABoArxJAAAqArzTAACWAACwAAA6Ar5JAr4TAAAQAAASAABKAAA8AACiAs2FAsfDAsUHAsJJAsCZAAEQAsIXAsFhAAGuAsHPAADqAAA8AACCAsTTAsQPAsNZAACOAsPXAAAsAACCAsSXAAAsAACCAACwAsePAsdhAsYTAACQAscXAsbnAAByAADmAACCAACiAAAaAs1JAs0nAsthAssXAslZAADoAsnPAAByAsrHAsqTAADiAAASAAAaAACCAszHAsyTAsxPAAAQAAA8AAASAACiAADmAABKAADsAvpZAuSPAuPNAs8HAABoAs-hAAGyAtmjAtBRAAEqAtTTAtKDAtFFAACOAtHBAAFqAtJXAABkAAA6AtMJAAC4AtSBAtPFAAEeAtRXAABkAAB-AABKAtdBAtWFAAEeAtcJAtZDAAFoAtbXAABkAAAsAACwAtlDAtkJAthFAAAqAtjXAABkAAA6AACwAAASAt6JAtpTAAC4At5RAtyBAttDAAG8AtvFAABcAtxXAABkAAAsAt4DAt1FAAAqAt3XAABkAACkAADKAACiAuORAuDFAt-BAABcAuCDAuBTAACOAACwAADGAuLDAuIBAuHTAAASAACwAuKXAABkAACkAuNXAABkAAB-AACiAuRXAABkAACCAvoHAuVhAAGyAu_JAuYNAABoAu-XAurjAuiDAudFAAEQAufBAAGcAuhRAAFSAADsAukTAADgAuqFAunBAAEeAupRAAFSAAASAAD8Au1FAuuDAAEQAuwTAADgAu0BAuzRAAA6AAA8AABeAu9BAu8RAu5DAAHCAu7TAADgAAD8AAA8AAIuAACCAvBNAABoAvnXAvWjAvNFAvGBAAEeAvIRAAFSAvMDAvLTAAAsAACwAABKAvVDAvQRAAFSAvUBAvTTAAFeAACwAADsAAAqAvgDAvfRAveTAvbBAAASAvdFAAAsAAIuAACwAAA8AvmBAvlFAvkRAAA6AAA8AAAqAAH8AACCAAAaAzJHAw4NAvthAACEAwXPAwWjAvxRAAJIAwDBAv4DAv1JAAFoAv3TAAHIAACwAv6FAAEeAwATAv9JAAAQAv_XAABMAAB-AwCXAABMAAAsAwNJAwGTAAAQAwMDAwJFAAAqAwLXAABMAAA6AAASAwVDAwSFAwRTAACWAACwAwUXAABMAAA6AABKAAAyAw3jAw2RAwbXAAFSAwpFAweBAAEeAwkTAwhDAAFkAwjJAAJKAAGqAwoDAwnJAAAqAACwAACoAw1BAwwDAwtJAAFoAwvTAAASAACwAw0JAwzTAAJKAAAsAAB-AAGOAAAkAAAyAySJAxdFAxcXAxJjAw-RAAFSAxCDAxBPAADqAAAkAxEBAAEeAxITAxHPAAAQAAAkAAASAxbhAxMDAAGuAxOTAADiAxWBAxRRAAA6AxVPAxUnAAByAADmAAAkAxaPAxZnAAByAAECAACoAAAyAACCAyBBAyAXAxpRAxijAAFSAxohAxlDAAHAAxnTAADiAAD8AAAyAx1hAxsTAADiAx0DAxzPAxwjAADGAxynAAByAADmAAAkAAD8Ax_jAx6DAx5PAAI4AAAkAx-TAx9PAAAQAAAkAAD8AAAyAACCAyRPAyQRAyHjAyGXAAFSAACCAyJTAAAQAyPnAyOXAyNhAAByAAAyAACCAABUAADsAAImAzIXAyxRAyWjAAFSAyeBAyZFAAA6AydDAycTAAASAACwAAAqAyqDAyjFAyiTAAAsAACwAyphAyoPAynnAAByAABUAAImAAAyAywPAyvnAyuhAAByAAAyAABSAAGqAzBBAy6jAy1FAAEeAy5TAy4DAAFeAAAqAACwAzAnAy_PAy-hAAByAAAyAAAkAADmAzHDAzGFAzFTAAAsAACwAADsAABKAACCA1TRA0KBAzdjAzOXAAFSAzQFAAEeAzcNAzXJAzUDAAFoAzWTAAJKAAAsAzbDAzaTAAASAACwAAB-AACCA0JPA0IhAzhFAAG4AzvDAzoNAzlJAAG6AznTAAASAACwAzqTAAASAzuXAztnAAByAAD2AACCAz_JAz4NAzzTAAC6Az3XAz2nAAByAAGYAAAsAz-TAz9XAz8nAAByAAD2AACCAAD8A0HNA0GTA0FXA0EnAAByAAGeAAB-AACwAAAqAAAyAAAaA1SPA0fjA0OXAAFSA0eFA0XTA0SDAAFkA0WNA0VJAAJKAAD0AACCA0dNA0cDA0bJAAAqAACwAAGaAACCAAFmA09FA0uDA0thA0kTAACQA0sJA0nNAAAqA0rXA0qnAAByAAD2AACCAACwAAAyA08TA07JA00NA0zhAAC6AAAyA06hA05XA04nAAByAAD2AACCAAAyAAD0AAGaA1RNA1QhA1JJA1CTAAC6A1IDA1HXA1GnAAByAABUAAFmAAGaA1PDA1OXA1NnAAByAABUAAFmAAD0AAAyAAE-AAAaAAAmA46nA3hRA2SbA17PA14NA1bHAACaA1rTA1eJAAB6A1mFA1hDAACAA1jBAAB8A1lhAAFsAACMA1oXAAAoA1qhAAFsAACMA11BA1uFAAB8A1wXAAAoA10JA1zDAABuAAAsAACwA13hAAFsAACMA16XAAAoAACCA19XAAAoA2RNA2MJA2BTAAB6A2HBA2EDAABuA2GFAAB8AAAsA2LHA2KhAAF2AAB2AAAaA2QHA2PhAAF2AAB2AAAaAACCA3APA2tZA2WXAABkA2sNA2ZHAABoA2pTA2kFA2dDAACOA2fBAABcA2hJAAC4A2jhAADoAACMA2mJAAC4A2ohAADoAACMA2rhAADoAACMAACCA23jA2whAAA8A22HA2zNAADaA21XAAFOAACCAACMA2_HA2-hA27NAAF2A29XAAByAACCAAAyAAICA3gHA3XZA3ENAABoA3WXA3TJA3ODA3JFAAEQA3LTAADgA3NhAADoAAB2A3QTAADgA3ShAADoAAB2A3VhAADoAAB2AACCA3fjA3aXAAFOA3eNA3dhAAF2AAB2AACCAAIsAAAaA45jA3-hA3xBA3mbAAD4A3oZAADoA3wHA3rNAAF2A3vXA3uPAAByAAAkAACCAAAmA3zZAADoA31bAAD4A39HA38PA35NAAF2A37XAAByAACCAAAkAAAmA44HA4FNA4CZAABoA4EbAAD4AAHKA4hFA4IBAABUA4WJA4RZA4MDAAEQA4QXA4PTAADgAAASAACCA4VPA4UbAAD4AAHKAAB2A4gPA4fDA4eTA4bZAACOA4dXAAAsAACCAACwAABKAAB2A43XA4uTA4tBA4mDAAFcA4sJA4pZAADgA4rPAAAQAAB2AAAqAADsA42JA4xbAAD4A41PA40ZAABkAAHKAAB2AACwAACCAACMAACGA7wNA5tHA5sXA4_PAABMA5JRA5CbAAAoA5EZAABoA5IhA5HjAACgAAIsAAB2A5bBA5YbA5RDA5OJAABuA5QTAABsAACwA5TFAAB8A5XhA5WjAABwAACGAAB2A5aZAABoAAAkA5rFA5mJA5fZAABoA5ljA5kbA5jhAABwAAB2AAAkAACGA5qDA5pTAAAsAACwAABKAADMAAEiA7vPA6wRA6bTA5-bA5zJAAB6A57FA52DAACAA54BAAB8A56XAAAoAAEiA59XAAAoAAEiA6CZA6BXAABkAAEiA6MBA6LXA6GDAAASA6IFAAA6A6KJAABYAAGiAAEiA6WFA6VjA6UXA6RDAAAsA6TJAABYAAD0AAEiAAICA6ahA6ZjAAA8AABUAACMA6vXA6kBA6fFAAA6A6jJA6iDAABGAAGgAACwA6uhA6njAAA8A6tDA6qZAABkA6sbAAAoAAICAADIAACMAAEiA7ujA7NJA7CBA69bA62DAABuA64FAAB8A68TA67XAABYAAEiAAGgA7BZA7AXAABkAAEiAAAmA7MFA7JTA7GZAAC4A7IXAABYAAEiA7LDAAAqAAASAADMA7tTA7iFA7ZDA7SZAACOA7YbA7VBAAB8A7XXAAAsAAEiAAAmA7hBA7cbAAB8A7gZA7fXAABkAAEiAAAmAABKA7sDA7rBA7qXA7nbAABsA7pZAABkAAAmAAEiAADMAAGiAACwAACGAAAaAAAIBPDnBJqlBCPVA90RA73jAACGA83LA76NAAAGA8aPA79bAAHOA8RFA8GDA8BJAAAMA8DTAAGWA8FXAAAiAABYA8IXAAAiA8KBAAAgA8MHAAAaA8OZAAE0A8QhAAB2AAAyA8TXAAAiA8VHAAAaA8XZAAE0A8ZhAAB2AAAyA8cXAAAiA8uFA8jDA8gJAAAMA8iTAAGWAABYA8lBAAAgA8tHA8ohAACMA8sJA8rTAACwAABeAAH4AABMA82HA8xbAAHOA8zZAAHwA81hAACMAAAyAABMA85bAAHOA9JhA88PAAB2A9EHA8_NAACEA9BXAAAiA9DZAADoAAGSA9GXAAAiA9IZAADoAACKA9zZA9MXAAAiA9eBA9PFAAAgA9dHA9WJA9TDAAH6A9VTAAEcAAAsA9YNAABoA9cTA9bDAAASAAAqAABYAABIA9yHA9pTA9iJAAEcA9oDA9lFAAGWA9nPAAE0AABCAACyA9rPAAE0A9xDA9wJA9vFAAESAABCAAC-AABeAABIAAAyA92XAAAiA_qNA95LAAAGA_HHA98hAACEA9-ZAABoA-ijA-RBA-IDA-DJAABSA-FTAADIA-HbAAD4AAC0A-KFAABUA-OJA-NTAADSAAAsA-QbAAD4AAHGA-hFA-aDA-VTAAGWA-XJAAAqA-ZbAAD4AAC0A-gTA-dJAADSA-fbAAD4AACyAAASAAA6A-2JA-1PA-mTAAAQA-uDA-pFAAAqA-tBA-sbAAEGAAAyAAA6A-0BA-zFA-ybAAEAAAAyAAAsAAASAAA8A_GTA-_DA-6FAAGWA--BA-9bAAHgAAAyAAA6A_FBA_EFA_DbAAEAAAAyAAIMAAFgAAIGA_LPA_KZAAE0AACKA_pbA_aBA_PFAAEAA_VJA_SDAAEGA_UTAADSAAAsA_ZDA_YTAAHgAAAQAADqA_iJA_hFA_eDAAAqA_gTAADSAAASAAA6A_oDA_nTA_mFAAGWAAA6AAAQAAAOAACcBBAPBAVFA_4DA_vTAAGWA_3JA_yLAAAMA_0HAAHcA_2ZAAE0AACKAABYA_6ZAAE0BAGBA_9jAABUBADHBAALAAAaBACbAAEAAAG-BAFbAAEAAAAuBAMHBALJBAKTAAAQAAASAABGBAUbBATJBASTBARLAACwAACKAAASAABGAAAuBAxJBAiHBAZTAAAQBAbLAAAaBAhBBAgDBAfbAAHYAAG-AAAsAAA6BAkZAAE0BAwbBAvBBAqDBApLAAHSAACKBAuTBAtLAACwAACKAAAsAAA6AAAuBA_DBA0ZAAE0BA-TBA9BBA4bAAHgBA8HBA7LAAAaAAG-AAAuAAA6AABYAAAqBCOHBBfFBBMDBBJJBBGLAAAMBBIZAAESAAGSBBLTAAGWAABYBBWBBBPjAABUBBTZBBShAADoAAA8BBVbAAEAAAAkBBeJBBdTBBaZAAEcBBcLAACwAAGSAAASAABGBB7JBBuZBBjhAADoBBtBBBmLAAHwBBsbBBpDAAD0BBrTAAEcAAAsAAG-AAA6BB6bBB5BBB0DBBzLAAHSAAGSBB4LBB3TAACwAAAsAAGSAAA6AAAkBCNDBCGLBCFBBCAZAAHwBCETBCDbAAHgAAAkAABYAAA6BCMTBCLbBCKBAAHgAAA6AAG-AABYAAAqAABMBHJLBCSNAAAGBGgPBEpRBC-jBCXXAAFOBCpFBCaBAABUBCiTBCdDAAFABCfJAAE2BChbAAD4AAGIBCkbAAD4BCoDBCnJAAAMAABYAABWBCrbAAD4BCzJBCuTAAE2BCyBBCxDAAC8AAAsAABQBC9DBC2HAAEkBC4ZAADeBC8BBC7TAAASAABYAABQAAAqBDkbBDBhAAFsBDDHAAHQBDVJBDGTAAHWBDOFBDJBAAEABDLDAAAMBDNXAAAoAABgBDQXAAAoBDUBBDTDAAHSAAAsAACmBDXXAAAoBDjTBDeDBDbBAAASBDdFAAFuAACmBDiFBDhBAAEAAADGAAAqAABYBEKhBD3FBDoBAAGABDwDBDrJAAAMBDtTAACQBDvXAAByAABYBDyXAAByBD2JBD1TAADEAABWAAGIBD5XAAByBEBJBD8TAADEBEABBD_DAAHsAAAsAABQBEJDBEEHAACMBEIBBEHTAAASAABYAABQAAAqBEoZBENXAABkBEbFBEUDBERJAAAMBETTAAE6AABYBEWBAABcBEaJBEZTAAHyAABWAAGIBEnBBEiJBEfDAAHuBEhTAAHyAAAsBEmDBElTAAASAABYAAAqAABQAAAyBFXXBFKTBEtJAAG2BE9DBE0BBExjAAFcBEzbAAFWAABaBE2hAAByBE4ZAABkBE8bBE7jAAD4AAIKAABaBE_ZAABkBFBHAABABFJBBFIFBFFjAABUBFHbAAEAAABaAAAqAAH0BFMZAABkBFOHAABABFWbBFVJBFSjAAD4BFUhAAByAAIKAADcAABaBF5FBFoDBFbJAAAMBFnTBFehAACQBFkjBFhBAABUBFjbAAD4AABaBFmZAAE6AAIKAABYBFsBBFrbAAEAAABaBF4JBF3TBFwZAAHyBFyhAADEBF2bBF1jAAD4AAIKAABaAAASAABGBGfBBGIHBGDDBGCbBF_JAAHSBGBTAAHoAABYAABaBGHJBGGTAAAQAAAsAAAqBGUJBGTbBGMDAAHSBGSTBGPhAADEBGRjAAD4AACgAAAsAABaBGeDBGdTBGcbBGZhAAHiBGbjAAD4AACgAABaAABYAAAqAAA6BHIZBG3jBGkbAAD4BGoXBGnRAAFOAABaBG0FBGrBAABUBGxDBGuJAAAMBGwHAAHwAABMBGzHAAHwAABMBG2HAAHwAABMBG5hAADoBG7HAAHwBHHXBHGRBHDTBHAJAAG2BHCbAAAoAABOBHFbAAAoAABOAAA8AABMAAA0BIlRBIQPBHVjBHOXAAFOBHUNBHRHAADaBHTZAADeAACKAACCBHthBHYbAAFsBHaXAAByBHsNBHdHAACEBHpBBHgFAAGABHmJBHjDAAF8BHlTAAC6AAAsBHoZAADoAACKBHrZAADoAACKAACCBH3bBHwZAAAkBH2HBHzNAAFyBH1XAAAoAACCAACKBIPHBH8XBH7ZAABkAAAyBIONBIBFBIAZAABoAAAyBINBBIIDBIFJAAAOBIHTAAASAACwBIMJBILTAAAQAAAsAAB-AABQAACCAABIBIkHBIZjBIUXAAFOBIYNBIXZAABoAAA0AACCBIjZBIchAADoBIibBIfNAABoBIhXAAAoAACCAABOAAA0AAAaBJpbBI8ZBIphAADoBIrjAAD4BI7HBI0BBIvNAABoBIzXBIyPAABkAAA8AACCBI6PBI3NAABoBI5XAABkAACCAAA8AACiBJoHBJlhBJANAACEBJUFBJLJBJEDAAGuBJGBAAEABJKPBJJTAAAQAAASAAA0BJNBAAEABJTPBJSDBJRTAACQAACwAABKAAA0BJkXBJdTBJcBBJZDAAFWBJbJAADiAAAqAADsBJjJBJiBBJhDAAHaAAD8AADsAACwAACCBJnjAAD4AAIKAACKAABaBMcjBLBhBKERBJvZAADoBJxPAAA8BJ7HBJ0NAAF2BJ2XAAFOBJ6LBJ5VAACiAAA0AAGSBJ9XAAFOBKDLBKCNBKBVAADmAAA0AABMAACKBKGbAAD4BKIZAADoBLAPBKTHBKMXAAByBKONAAF2BKSLBKRVAAAaAABaAAG-BKrBBKWXAAByBKqLBKhTBKaDAABeBKcFAABUBKgJBKfNAAGGAAAuAAHEBKpJBKkFAABUBKoDBKnNAABSAAAuAAAsAAAwAACKBKtXAAByBK5DBK4FBK3LBKyTAAF4BK2JBK1NAAAqAAAuAAAwAACKAAA6BK_JBK-TBK9NAAGGAAAuAAASAAD0AAAkBMbZBLoRBLFPAADeBLfHBLIbAAD4BLeVBLLLAAGUBLZTBLOJAAGQBLUDBLRXAAFOBLTNAABoAAG0BLWNAABoBLYXAAFOAAG0BLbXAAFOBLdNAABoAAG0AAB2BLhXAAFOBLnNBLmVBLlLAADmAACMAAB2AABMBLqbAAD4BMaPBMZVBMSLBLvNAABiBMDDBL4FBLzJAAFEBL1TAAE6BL3XAABkAABYBMABBL7JAAFGBL9TAAE8BL_XAABkAABYBMCXAABkAAA6BMFXAABkBMNJBMITAACwBMMBBMLFAABUAAAsAAASBMRBBMQFAABUAAAqAABGBMUXAABkBMYNBMXHAABoAACMAAG-AABaAACSAAGyBN8hBN7bBM2RBMhPAAFsBMjZAADoBMtHBMsVBMnLAAHUBMpXAAAoBMrNAAF2AAGSAAA0BM1LBM0VBMxNAADwBMzXAAAoAABMAAA0AACKBM4ZAADoBN6PBNVHBM8XAAByBM-NAAF2BNEJBNDVBNCLAAAaAAIAAACGBNULBNNBBNIFAAEABNMDBNLTAAHiAABYAAAqBNTDBNSFBNRTAAF4AABYAAA6AABGAAIABNpJBNYXAAByBNoLBNnVBNgDBNdBAAHkBNfFAAHmAAA6BNiTAACwBNmBBNlFAAEAAAAsAAASAACGAACKBN5TBNyDBNtXAAByBNvBAAHiBNxFAAF4AAA6BN4BBN1FAAEABN3XAAByAAISAAIUAAIQAAEqAAB0BPCbBOpRBOoZBOBPAAAkBOLHBOENAABoBOGXAAAoBOKVBOJLAAAmAAG0AAB2BOfBBOOXAAAoBOeNBOXJBOSDAAEGBOWLBOVVAADwAAB2AACMBOdTBOcLBObVAADwAAB2AACMAAAQAABMBOnVBOmLBOjNAADwBOlXAAAoAABMAACMAAB2AAGyBPBPBO2HBO1ZBOuXAABkBOwNAABoBO0LBOzVAAAaAACGAAIAAAGyBPAVBO_LBO-ZBO7NAABiBO9XAABkAACgAAGyAACMAACGAAA8AAB0BfvVBYeLBRDlBP4RBPJNAAAGBPxHBPMPAAAaBPgJBPPTAACwBPXDBPSBAABKBPUFAAAMBPWbAAHOAAFCBPZXAAAiBPfFBPcBAAAgBPebAAHOAAEuAAAsBPiXAAAiBPwTBPpBBPmDAAASBPoFAAAgAAAqBPrbAAHOBPvFBPuDAAGWAAE4AAFCAABYBPzXAAAiBP3PBP2ZAAE0AAEwAABMBP6NAAAGBQ8HBQdJBP-TAACwBQODBQBFAAAMBQJBBQEPAAAaBQGjAAC8BQIXAAAiAAFOBQLPAAAaBQNXAAAiAAA6BQQPAAAaBQYFBQXBBQUXAAAiBQWjAAEeAAFOAAASBQcBBQbXAAAiAAAsAAASBQfPAAAaBQzTBQqBBQjXAAAiBQpjBQmDAADIBQoFAAEeAAAqAAFOBQwFBQtDAAGWBQvXAAAiAABGBQyXAAAiAAA6BQ3BBQ2XAAAiAABYBQ7DBQ6XAAAiAABYAAASBRAPBQ_ZAAE0AAEwBRCXAAAiAABMBT9NBSgbBRHRAADwBRvZBRKPAABiBRcBBRTDBROTAAEKBRQHAABoBRSJAAEGAAAQBRVFAAEABRXXAACCBRbhBRajAAAyAAFOAAByBReXAACCBRuFBRtjBRiHAABoBRoDBRlJAAAqBRnTAAD8AAAQBRsJBRrTAACwAAASAAAOAAFOAAA6BRxXAACCBSFFBSEjBSDhBR2BAAEABR4HAAD6BR-JBR7DAAAqBR9TAACwAAASBSCDBSBTAAD8AADkAAJEAAGyAAFOBSfBBSSDBSRjBSQhBSLHAAD6BSNJAAEGBSPTAAEKAADkAAGyAAFOBSeTBSVJAACwBSdHBSYPAAAaBSchBSbjAAD6AAEqAAByAAH2AAAsAAA6BTCZBSjXAACCBS5FBSmPAABiBS4RBSpBAADsBSxDBSsHAABoBSuJAAAqBSwTAAD8AAAQBS3TBS2hBS1jAADuAAB0AAByAAEuAAEsBTBRBTAjBS9hAADuBS_PAABiAAByAAB0AAEsBTgFBTFXAACCBTfRBTIBAADsBTUDBTThBTMTAAD8BTSjBTPHAACiBTRJAAAqAADkAAB0AAGyBTeTBTdhBTcjBTZHAACiBTbJAACwAAD0AAB0AAGyAAEuAAEsBT8BBT3RBT2hBT1jBTmHAACiBTuDBTpJAABKBTrTAAASBTtPAAA8AAAQBT0JBTxTAACwBTzPAAA8AAI8AAH2AAB0AAGyBT7PBT6XAACCAAEsAAAkAAFCBXXHBUAPAAAaBVaRBUvbBUEZAAAmBUaTBUPDBUIFAAFuBUKBAAASBUOhBUNjAACiAABUAAGyBUZhBUSJAACwBUYFBUVBAAEABUXjAACiAABSAAAqAAGyBUuJBUlDBUeFAAGwBUkhBUhBAABKBUjjAACiAABUAAGyBUtFBUoBAAEABUshBUrjAACiAAFqAAGyAAI8AAIoBVHBBU0hBUzjAACiAAB0BU-TBU3DAAASBU5JAACwBU9FBU8XAAA6AAByAAAqBVGJBVBDAABKBVFFBVEXAAA6AAByAAF4AAGGBVLhBVKjAACiAAB0BVZFBVUDBVTZBVQJAAESBVSTAAEUAAGGAAGyBVYTBVXJAACwAAE4AACqAAFCBWubBWDBBVqTBVlDBVgZAAGaBVkhBVjjAADKAAEqAAGyBVnFAAEABVpJAACwAAAqBVsFAAEABV8DBV1JBVwZAAD0BV0hBVzjAADGAAEqAAGyBV7hBV6jBV5ZAAAyAAIoAADUAAGGBWChBWBjBWAZAAAyAAI8AAFAAAF4BWnFBWcDBWNJBWIZAAESBWMhBWLjAAEYAAEqAAGyBWVTBWQZAAEUBWUhBWTjAAEWAAEqAAGyBWbhBWajBWZZAAAyAAIoAADUAAGGBWgJBWfTAACwAAASBWmjBWlhBWkZAAAyAAI-AAF8AABSBWtjBWshBWrZAAAyAAH-AAGAAABUBXWhBXVjBXEBBW7JBW0DAADGBW4FBW3XAACkAAEsBW6TAACwAAIaBXDTBW-DAADKBXCFBXBXAACkAAEsAAAqAAIcBXUFBXPDBXKJBXJXAAB-AAEsBXOTBXNXAAAsAAEsAAIcBXTJBXSTAACwAAASAAE4AAFCAAB0AACSBYdZBX6PBXxbBXcRAAAkBXeXAABkBXwjBXjBBXihAAAyAAF2BXvFBXqDBXnJAAFEBXpTAAE6AABYBXuJBXtTAACwAAASAABGAAA6AAFOBX5jBX0XAABkBX4RBX3hAAA8AAF2AAEsAAB0BYWRBYVXBYOFBX_bAAAoBYHJBYCDAAB-BYGhBYFjAAFQAAB0AAF2BYJBAAA6BYNDBYMTAAAsAAAQAAE4BYUhBYRbAAAoBYTjAAFQAAB0AAF2AABMBYchBYbbBYajAAAyAADaAAIyAAF2AAEwBbIlBZ3RBYiXAAAiBZMPBZJHBY4BBYnFAAAgBYtJBYqDAAAOBYsTAAAQAAAsBY3NBYwbAAFyBYyjAACGBY0ZAABoBY2hAAB2AAAyAAAEBY6bAAHOBZCJBY9TAAAQBZBDBZAFAAHcAAFCAAEuBZIDBZHFBZGTAAGWAADYAAFCAACyBZLZAAE0AACKBZ2HBZfTBZaBBZRDAAASBZZNBZUFAAAgBZYJBZXhAACEAAByAAACAAAEBZeNBZdhAACEAAByAAAEBZ1JBZqBBZjFAAAgBZpDBZoNBZnhAACEAAByAAAEAAAsBZyDBZvFBZuNAAAqAAAEBZxbAAHOAAFCBZ0bAAHOAAEuAADYAAA-BajPBZ6XAAAiBaSJBaNHBaEDBZ_FAAHcBaDBBaCjAAIeAAFOAAA6BaGTAAAQBaMBBaLFBaKbAAEAAAEsAAAsAAASBaRNBaQhAAB2AAF0AAAEBaiTBabDBaWFAAGWBaaBBaZbAAHgAAEsAAA6BahBBagFBafbAAEAAAEsAAACAAJGAADYBbFHBamXAAAiBa0JBatFBasNBarhAACEAAByAAAEBazBBayNBaxhAACEAAByAAAEAAA6BbETBa_BBa-NBa9bBa6FAAEABa8hAACEAAByAAEsAAAEBbDDBbCFAAGWAAA6AAJGAADYBbHXAAAiAAA-BeMHBeLNBcsJBb9bBbkRBbPZAABoBbRPAAFyBbTTAAGEBbjhBbcDBbXBAAEGBbZjAAD6BbbFAAAqAABUBbiFBbfBAAEABbhjAAD6AAFqAAI8AAGyBbmZAABoBb4PBbpXAABMBbxFBbsDAAAqBbuBAAEABbwTAAAQAAASBb3BBb0DAAEGBb2TAAAQAAAsAAA6Bb8jBb7hAAD6AAGyAAEqBb_ZAABoBcXPBcMFBcDXAABMBcLRBcGBAAAKBcITAAAQBcKDAAAqAAEuAAEsBcWBBcPXAABMBcVRBcUhBcTjAAA8AAB0AAGyAAEsAAFCBcrRBcqhBcpjBciBBcdDAADGBcfFAACmBchTAAIIAAI8BcoFBclDAAAqBcnTAAIIAACoAAFCAAB0AAGyAAAkBdEXBcvPAABMBcxZAABoBdDhBc-RBc1jAACgBc5DBc4bAAAoAAB0Bc9BBc8FAAA6AAACAAC8BdCjBdBbAAD6AAAkAAEqAAGyBeKTBdxFBdkRBdTbBdKZAABoBdMBAAEABdODAAFuBdSjBdRhAAD6AAGyAAC8BdbBBdWPAAAKBdahBdZjAACmAAB0AAByBdjDBdePAACWBdihBdhjAAIWAAB0AAByAACyBdwbBdnBAAEABdvDBdqPAACWBduhBdtjAAD6AAFOAAByAAJGAAEsBeJDBd-BBd1RAAASBd9bBd4ZAABoBd8hBd7jAAD6AAFOAAGyAAEsBeIbBeHRBeCPAAFyBeGhBeFjAAD6AABUAAByAAA6AAFCAAACAADYAAAEBeuPBetZBeshBeRXAABkBenRBeUbAAAkBeYBBeXjAAA8AAB0BeiDBehNBegFBedJAAAqBefTAAE6AADYAAFCAAAEBemJBeljAAA8AAB0AACyBerjBeqbAAAyAAEsAAFOAACMAACKBfWRBfVXBfUhBfTNBe0bAAAoBfGBBe9JBe4DAABGBe8ZBe7jAAFQAAB0AACKBfFZBfAFAAA6BfEDBfDTAAASAAAQAAACAACKBfODBfNFBfKJAAAqBfMTAAAsAAAQAAFCBfSJBfRTAABYAACuAACyAAAEAACMAAA-BfujBftNBfshBfrXBfqbBffBBfeZAAAyAACKBfpFBfmJBfjDAAAqBflTAABYAAASBfoZAAAyAACKAAA2AACcAAA-AACMAAAEAAEkBkFRBkEXBiHPBgwNBf1HAABMBgTTBf4JAABYBgKFBf7BAAA6Bf9DAAAsBgFLBgAlAAAGBgCZAABkBgEbAAAoAAD0BgJjBgIZAABkAACKAAFaBgMZAABkBgSDBgPBAAASBgRbAAAoAAFCAAH2BgVZAABkBgvJBgkBBgdlBgaDAABGBgcFAAA6AAAYBgjhBggDAABGBgiFAAA6AAAYAAGyBguLBgnlAAAGBgpbAAAoBgtFBgsDAAAqAABWAAFCAACKAADcBgyZAABkBiGHBhdlBhIJBg_DBg4FAADqBg6BAAAOBg-LBg9jAAEkAABUAAAEBhBTAAAQBhDjAAFSBhHBBhGFAAA6AAAYAAJUBhcLBhLjAAEkBhNbAAAoBhVBBhQFAAA6BhUDBhTTAAASAAJCAAAqBhbDBhaFBhZTAAAsAAJCAABUAABSAAAEBhxTBhmDBhhFAAAsBhjBAAASBhlbAAAoAAFCBhoJAAAQBhwLBhrbAAAoBhvBBhuFAAA6AAAqAAE4AAAEBiFJBh-FBh1DAADqBh3BAAA6Bh9jBh8LBh7bAAAoAABWAAAEAADIBiEDBiBBAAAOBiDbAAAoAAFCAAAYAADSAAEwBjJTBiiNBiLJAABYBihhBiSjBiPHAACgBiRZAAFQAAA0BiUbAAAoBiglBiXHAACEBibBBiaLAAAGAAAaBifDBieFAAAsAABUAAJSAAB0AAJaBjIHBi1lBi0LBinJAAHMBipjAAFSBivBBisbAAAoBiuhAACMAABOBixbAAAoBizhAACMAABOAAAEBi3bAAAoBjHhBjGjBi_FBi8DAAAsBi-ZAAFQAAA0BjFBBjCDAAASBjEJAAIIAAAqAAFCAAB0AAB2AAIiBkDhBjkNBjRHBjOjAACgBjQZAABoAAA0BjjZBjUjAAFQBjcBBjbJBjYDAABGBjaFAAA6AAAYAAAQBjiDBjhFBjgJAAAqAAAQAABUAAJUAAA0BkCJBkBHBj4DBjvlBjqFAAGuBjsBAAHABjuLAACMAAAEBjxbAAAoBj3jBj0FAAIOBj2BAADGAAFCAAB0BkAFBj7BAAA6Bj_jBj-ZAAFQAAA0AAJUAAAYAAIiAAJCAAJaAAAeBm_jBlYNBlXXBk8PBkLHAABMBkrBBkOZAABkBkeJBkVlBkSDAAFoBkULAAAGAACKBkdhBkYDAAH4BkaFAABCBkcTAABYAAAYAAGyBkqTBkpLBkilAAAGBkohBklDAABeBknFAABCAAH2AAGyAACKAADcBk7FBkyJBkvTAABYBkxDAAAqAAASBk0ZAABkBk6LBk5DBk4TAAAsAADcAAH0AACKAAAUBlWhBlBHBlAZAABoAAA0BlVZBlGBBlFbAAAyAABaBlUFBlTLBlODBlLJAAAqBlNTAAAsAAAQBlSTBlRJAABYAAAOAAASAAAaAAAUAAA0AAJaAAAeBm-LBmZBBmMPBlvlBlmJBlfDAAC8BllXBliTAAHMBlkFAAEeAAAYAAAeBluTBlrDBlqXAAFeAAAeBltFAAEeAAAqAAJCBmLXBlyZAABkBl-TBl9hBl2DAABeBl4FAABCBl8HBl7JAAAQAAAqAAEwAAGyBmKJBmJbBmCFAAEABmIDBmHHBmGhAADGAAGyAAEwAAAYAABaAADSAAAeBmYHBmRlBmQZAAHwAAA0BmXhBmWbBmVZAAAyAAA0AABaAAB2AAIiBm9FBmyJBmnPBmmXBmjHBmgDAADqBmiTAAAQAAASBmlZAABkAAEwAAAeBmxHBmwhBmvbBmslAACMBmuZAAAyAAA0AABaAAJaAAIiBm8DBm7TBm4PBm3XAAAsAAAeBm6XAAAsAAAeAAJCAAJAAAAUAAAEAAEgCSQdB-_nBuUVBp_RBnGjAAEgBouNBnJLAAAEBnvBBnMFAAAUBnYJBnPDAAJABnRTAAJCBnVPBnUXAAAeAAAsBnXXAAAeAAAsBnkPBnbHAAIiBndhAAJaBnfbAABaBnjlBniZAAA0AAAyAACMBnmXAAAeBnqHBnpZAAEwAABkBnuDBntTAAASAAAQAADqBn9PBnyHAAIiBn6lBn1hAAB2Bn3bAABaBn5ZAAA0AAAyBn8ZAAA0AAHwBoblBoAXAAAeBoaZBoPTBoEJAADSBoGbAABaBoOFBoJDAAAYBoLHAAEwBoNhAAGyAADGAAEABoRhAAGyBoZDBoYFBoVHAAEwBoXJAAAqAAAQAABCAABeAABkBolJBoeTAAJCBoiDBohFAAAqAAEeBokXAAAeAAFeBotDBooXAAAeBosTBorFAAAYAAEeAAHMAAC8BowXAAAeBpMPBozhAAJaBpJHBo2ZAAA0BpGBBo5FAAAUBo7LAAAaBpBDBo-TAAASBpAJAAAOAABYBpFJBpETAAAQAAAsAAAqBpIbAABaAAAyBpLZAAA0AABoBp-HBpfBBpQFAAAUBpaJBpZZBpULAACKBpWDAAH0BpYTAADcAAAsAABkBpeTBpdDAAASAAAqAABYBp9ZBpuJBpjTAADcBplLAACKBptlBpohAAGyBpsDBprFAAH2AABCAABeAAAGBp4lBpxhAAGyBp3DBp2FBp1TAAAYAABYAABCAAH4Bp8DBp7LAACKAAAGAAFoAABkAABMBqBXAAAeBr_PBq-TBqFhAAJaBqlNBqIJAAJCBqKHAAIiBqUDBqNFAAAYBqTBBqQjAAJUBqSZAAA0AAFQAAA6BqelBqdbBqYjAAB0BqcFBqbBAAFCAADGAAIOAAAoBqkFBqjBBqiLAAAEAACMAAHAAAGuBq5HBqoZAAA0Bq4jBqxBBqsDAAJUBquFAABUBqwJAAAQAAAqBqzJAAAQBq3DBq2FAAAYAAA6AABGAAFQBq9jBq8ZAAA0AABoAACgBrmNBrBHAAIiBrVlBrUbBrFhAAB2BrHjAAB0BrPFBrKBAAFCBrODBrNJAAAqAAIIAAASBrTDBrSZAAA0AAFQAAAsAAAoBrXLAAAEBrlJBrkjBrfBBrebBrdhAABOAACMAAAoBrjbBrihAABOAACMAAAoAAFSAAHMBr-JBrphAAJaBr5jBr4bBrtlAAB0Br3HBr0BBrxDAAJSBrzFAABUAAAsBr2LAAAaAAAGAACEAAAoBr9HBr8ZAAA0AAFQAACgAABYBtXNBtWZBsDHAAEwBstlBsaTBsHJAADSBsPFBsKDAAAYBsOBBsNbAAFCAAAoAAAOBsZDBsYBBsTjAADIBsVLAAAEBsXbAABWAAAoAAA6AADqBsmDBslJBseLAAAEBskbBshBAAE4BsjFAAAqAAA6AAAoAAAQBssFBsrBBsqbAAFCAAAoAAASAAAsBtDJBswLAAAEBtCjBtBbBs6BBs1DAABSBs3FAABUBs5TAAJCAAAsBtAFBs9DAAAqBs_TAAJCAAASAAA6AAAoAAEkBtNDBtMTBtLjBtIBAAJUBtKFAAAYAAA6AAFSAAAQBtVFBtUBBtRLAAAEBtTjAABUAAEkAAAOAADqAABkBuTHBt2TBt1ZBtcJAADcBtoBBtfLAACKBtnlBtmbBtjFAAFCBtlDAABWAAAqAAAoAAAGBtwlBtrhAAGyBtvDBtuFAAAYAAA6AABGBt0DBtzFAAAYAAA6AABGAABkBuSJBuBFBuAZBt7DAAH2Bt_BBt-bAAFCAAAoAAASAABkBuRBBuQDBuJLBuGjAAFaBuIZAACKAABkBuPlBuOZBuNbAAD0AAAoAABkAAAGAAAsAAA6AABYAABMB1mLBy9lBv6HBvZPBuyRBubjAAEkBudNAAAEBufhAACMBuhXAAA-BujbAACcBuvBBumFAAA2BuqJBupZAACKAAAyBuuDButTAAASAABYAAAqBuxZAACKAAAyBu0XAAA-Bu2hAACMBu4NAAAEBvYbBvHBBvADBu9JAACyBu_TAACuAABYBvCFAAFCBvGJBvFTAAAQAAAsAAAqBvRJBvKZAACKBvQFBvNDAAACBvPTAAAQAAASAAA6BvXDBvUZAACKBvWjAAB0AAFQAABGAAAoBvbZAACKBvdhAACMBv5XBvkRBvhjAAFOBvjbAAEsAAAyBv4bBv1BBvsDBvpJAACyBvrjAAB0AAA8BvuNAAAEBvwFAAFCBv0JBvzTAADYAAE6AAAqBv3jAAB0AAA8AAAkAABkBv8NAAAEBxcJBxFXBwATAADYBwaFBwDDAAACBwPBBwGbAAFCBwIRAAA6BwOPBwLhAAByBwNjAABUAAD6AAFyBwZRBwSbAAEsBwYZBwVhAAGyBwXjAAFOAAD6AABoAAASBwoRBwdbAAEsBwnBBwgDAAJGBwmPBwjhAAByBwljAAFOAAD6AACWAAEABw6bBwzBBwsDAACyBwyPBwvhAAByBwxjAAB0AAIWAACWBw5PBw2hAAByBw4jAAB0AACmAAAKBxEZBxDBBxCDBw_jAAC8BxBhAAGyAAD6AAFuAAEAAABoBxbPBxaZBxJhAAGyBxPRBxMjAAEqBxObAAAkAAD6BxZjBxWDBxTBAAC8BxVFAAACAAA6BxYbAAB0AAAoAACgAABoAABMByMbByLZBx0PBxhRAAAkBxjhAAGyBxljAAB0BxtBBxoFAAFCBxsDBxrTAACoAAIIAAAqBxzDBxyFBxxTAAI8AAIIAACmAADGByAFBx3BAAFCBx_XBx6RAAEsBx8hAAGyBx-jAAB0AAA8AABMByKXByDRAAEsByJBByITByHDAAEuAAAqAAAQAAAKAABMAABoBymRBylZByUPByRjAAEqByThAAGyAAD6BykXBydFByYBAAA6BycDBybTAAAsAAAQAAEGByjDByiBByhTAAASAAAQAAEAAAAqAABMAABoBy8ZBy7PBy6TByrhAAGyByzDByuFAAI8ByyBByxjAAFqAAD6AAEABy5BBy4jBy3FAABUAAAqAAD6AAEGAAGEAAFyAABoB0PRBzkPBzDHBzCXAAA-AAAiBzjXBzWJBzHTAADYBzNBBzKDAAJGBzMFAAA6AAGWBzPNAAAEBzRbAAEsBzVFBzUhAAByAACEAAEABzeFBzZBAAA6BzbNAAAEBzdhAAByAACEBzgNAAAEBzihAAByAACEAAAiB0OXBz3JBzoTAADYBzwDBzrBAAJGBztFAAACBzvbAAEsAAEABz2FBzzBAAA6Bz1bAAEsAAHgAAGWBz9HBz6NAAAEBz8hAAF0AAB2B0HDB0GTB0BBAAASB0DFAAAsB0FbAAEsAAEAAAAQB0NFB0KBAAA6B0MjAAFOAAIeAAHcAAAiB1lXB08PB0THAAA-B0rTB0WJAADYB0iBB0bDB0abAAEuAAHOB0fFB0ebAAFCAAHOB0hNAAAEAAAqB0qFB0lDAAAsB0nNAAAEB0phAAByAACEAAAgB0xBB0uNAAAEB0whAAByAACEB07DB00NAAAEB06FB03JAAACB05hAAByAACEAAAgAAASB1AHB0_ZAACKAAE0B1SBB1RbB1KJB1FDAACyB1HFAAFCB1JTAADYAAGWB1QTB1NDAAEuB1PFAAFCAAHcAAAQAAHOB1kFB1fJB1WNAAAEB1ebB1djB1cZB1bhAAAyAAB2AABoAACGAAFyB1jDB1iTAAAsAAAQAAAOAAAgAAAiB9ClB6JNB2wHB1rZAAEwB2PPB10RB1vhAAF2B1xbAAIyB1zjAADaAAAyB12XAABMB1-FB15hAAF2B19bB18jAAB0AAFQAAAoB2ObB2HJB2GBB2DDAAE4B2FTAAAQAAAsAAA6B2NDB2KhAAF2B2MjAAB0AAFQAAB-AAAoB2ZbB2SjAAB0B2YXB2VRAAEsB2XhAAF2AAA8AABkB2vRB2uXB2djAAFOB2rBB2gFAAA6B2mDB2jJAABGB2lTAAASAACwB2qJB2pTAABYAAE6AAFEB2thAAF2AAAyAABkAAAkB6IPB4vRB3cbB21hAACSB23jAAB0B3JBB26FAAFCB3ADB29JAAE4B2_TAAASAACwB3GJB3DTAAIcB3FXAAEsAAAsB3IXAAEsAAB-B3TJB3MTAAIcB3SDB3PFAAAqB3RXAAEsAACkAADKB3bDB3YFB3XTAAIaAACwB3aXAAEsAACkAADGB4IBB3lFB3gjAABUB3ihAAGAB3kZAAH-AAAyB3xDB3uJB3pjAABSB3rhAAF8B3tZAAI-AAAyB3wTAAASAACwB4BJB36TB31hAAGGB33jAADUB35ZAAIoAAAyB4AZB39hAAGyB3_jAAEqAAEWAAEUB4HZB4EhAAGyB4GjAAEqAAEYAAESB4iTB4hFB4SDB4NhAAF4B4PjAAFAB4RZAAI8AAAyB4aJB4VhAAGGB4XjAADUB4ZZAAIoAAAyB4gZB4dhAAGyB4fjAAEqAADGAAD0AAEAB4oDB4nFB4mJAAAqAACwAAEAB4uZB4rhAAGyB4tjAAEqAADKAAGaB5bbB5EBB5BhB40FAAFCB46DB43TAACqB45JAAE4AACwB48ZAAGyB5AJB4_TAAGGAAEUAAESB5DjAAB0AACiB5YhB5PTB5IJAAGGB5ODB5LFAAF4B5NXAAByAAA6AABKB5XDB5WJB5TFAAAqB5VXAAByAAA6AACwAAASB5ajAAB0AACiB6HZB5yTB5fJAAIoB5pDB5iFAAI8B5oBB5lhAAGyB5njAAFqAACiAAEAB5xFB5shAAGyB5wBB5vjAABUAACiAABKAAGwB5-DB51hAAGyB59JB54FAAAqB58BB57jAABSAACiAAEAAACwB6GFB6FBB6ChAAGyB6EjAABUAACiAAASAAFuAAAmAAAaB7nbB7GZB6pFB6OBAAFCB6URB6RPAAAkB6TXAAEsAACCB6WhAAGyB6YjAAB0B6oHB6hDB6cJAAH2B6gTB6fPAAI8AAA8AACwB6nJB6mTB6lPAAAQAAA8AAASAABKAACiB7FXB6sRAAEsB7EBB65DB6wTAAEuB6yhAAGyB60jAAB0B64HB63JAAD0AACwAACiB67hAAGyB7DTB6-jAAB0B7CHB7BJAADkAAAqAACiAAD8AADsAACCB7mXB7RFB7KRAAEsB7MjAAB0B7QhB7PPAAByAABiAADuB7lPB7URAAEsB7kBB7dDB7YTAAEuB7ahAAByB7cjAAB0AADuB7jHB7iJB7hTAAAQAAD8AAAqAABoAADsAABiAACCB9BRB8aZB8ZXB8GFB7tBAAA6B77DB7wTAAAsB76JB7zHAAH2B75PB72hAAByB74jAAEqAAD6AAAaAACwB79jAAFOB7_hAAGyB8FHB8EJB8DTAADkAAEKAAEGAAD6B8IjAAFOB8KhAAGyB8YBB8XHB8SJB8PDAAJEB8RTAADkAAD8B8WDB8VTAAASAACwAAAqAAD6AAEAAACCB9APB8vBB8uXB8fFAAA6B8hjAAFOB8tHB8oDB8lJAAAOB8nTAAASAACwB8sJB8rTAAAQAAD8AAAqAABoAACCB85DB84FB83XB80hAAByB82jAAFOAAAyAACCAAEAB8_TB8-HB89JAAAQAAEGAABoAAEKAABiAADwB-ORB-NNB9MHB9JPB9IXAABMAAAiB9LZAAEwAAE0B9sJB9rPB9YTB9VBB9SDAAASB9UXAABYAAAiB9XXAABYAAAiB9iBB9dFB9cXAAA6AAAiB9hDB9gXAABGAAAiAAGWB9qXB9ljAAFOB9pDB9oFAAAqAAEeAADIAAAiAAAaB-MTB99DB98PB91FB9yBAAASB90XAAAsAAAiB93BAAASB97XB96jAAFOAAEeAAAiAAAaB-LFB-EBB-DPB-CXAAA6AAAiAAAaB-KPB-JjB-IXAAFOAAAiAAC8AAAaAAAMAACwAAAGB--NB-XHB-WXB-TPAABMB-VZAAEwAAE0AAAiB-9PB-qJB-pXB-cTAABYB-kBB-jbB-gFAAFCB-iDAAE4AAGWAAHOB-oDB-nFAAAqAAAgAAASAAAiB-8TB-1DB-0XB-vFAAAsB-zBB-ybAAEuAAHOAAAgAAAiB-7BB-6FB-5bAAFCAAHOAAAMAABKAACwAAAaAAAGCEZlCBojCAJhB_EbAAB0B_eRB_HPAAA8B_THB_KVAACGB_MLAACMB_OZAAGyB_SNB_RXAACgAABkAABiB_VZAAGyB_dXB_cNB_ZLAAIAB_bVAACGAAAaAABoAABkB_gZAAGyCAIPB__HB_sBB_lVAAB2B_nLAACMB_rNB_qXAABMAAAoAADwB_-XB_vNAABMB_3JB_yTAAAQB_0LAACMB_2VAAB2AADwB_9DB_6LAACMB_8VAAB2AADwAAEGAAAoCAHNCAGXCADVAAB2CAFLAAG0AAAmAAAoAABoAAAkCALbAAB0CBRRCBQZCAPPAAEqCA1HCAiJCATTAAIQCAbDCAWBAAIUCAaFCAZXAAISAAByAAEACAhXCAgBCAfFAAA6AAF4AAHiAAByCA0XCAlLAACKCAnVAACGCAvDCAuTCArBAAASCAtFAAAsAAEAAACwCAzBCAyFAAA6AAHmAAHkAAByCBPXCBONCBJJCA6LAAIACBCBCA9DAABGCA_FAAA6CBBTAABYAAF4CBIFCBFDAAAqCBHTAABYAAHiAAEACBLVAACGCBNLAAIAAAAaAAF2AAByAADoCBnPCBmZCBdHCBWLAACKCBYVAAA0CBcNCBbXAABMAAAoAADwCBfVAAA0CBlLCBkXCBjNAAGSAAF2AAAoAAHUAADoAAFsCDEhCBrZAAGyCCfRCCebCBvPAACSCBxVAABaCB5LCB4XCB1NAAG-CB3HAACMAABoAABkCCdNCCKDCCJXCCCJCB_BAABGCCBFAAAqAABUCCITCCFBAAASCCHFAAAsAABUAACwAABkCCWFCCPBCCOXAAA6AABkCCVJCCUTCCTXAABYAABkAAE8AAFGCCcJCCbTCCaXAABYAABkAAE6AAFEAABiAAD4CDDPCCqHCCpXCCkNAABMCCmVAAB2CCoLAACMAADmAAFOCDCbCCtVAAB2CDBLCC0TCCzXCCyNAAG0AABoAAFOCDAJCC7DCC6NCC5XAAG0AAFOAABoCC_XCC-NAAG0AABoAAFOAAGQAAGUAAD4AADeCECRCEBbCEAZCDJPAAAkCD3HCDgBCDfXCDUDCDPJAAD0CDRTAAASCDTNAAAuAAGGCDWFAAA6CDYLAACKCDeTCDbJAAAwCDdNAAAuAAAqAAF4AAByCD2XCDjLAACKCDtTCDmJAAAwCDsFCDpDAAAsCDrNAAAuAABSAABUCD1DCD0FCDxJAAHECDzNAAAuAAGGAABUAABeAAByCD_XCD-NCD7LAAG-CD9VAABaAAAaAAF2AAByAADoAAD4CEYZCEXPCEOHCENXCEILAACKCEKNAABMCEMVAAA0AADmAAFOCEWNCEVXCESLAAGSCEUVAAA0AACiAAFOAAF2AAA8AADoCL1VCG8LCFhRCEebAABaCFMZCEhHAACKCElhCEkjAAIKAAD4CFLNCE4FCEpXAACCCExTCEsJAACwCEuBAADsCEwDAAD8AAHaCEzBAADsCE3DCE2JAAAqAADiAAFWCFCJCFBBCE8PAAA0CE-DAABKCFATAACwAACQAAEACFKDCFJBCFGPAAA0CFITAAASAAAQAAEAAAGuAACECFghCFfjCFQHAACiCFYBCFTPAAA8CFXNCFWXAACCAABkAABoCFeNCFbXAACCCFdPAAA8AABkAABoAAD4AADoCF3PCFkHAAAaCFwjCFnZAAA0CFvhCFqbAABOCFuNCFtXAACCAAAoAABoAADoCF2XCFzNAACCCF1ZAAA0AABoAAFOCGzjCGchCGTbCF8HAABICGQXCF_NAACCCGNFCGCBAABQCGIDCGFJAAB-CGHTAAAsAAAQCGMJCGLTAACwAAASAAAOCGPZAAAyAABoCGSZAAAyAABkCGbZCGWHAACKCGaNCGZXAACCAAAoAAFyAAAkCGybCGxXCGgNAACCCGwHCGlBCGkZAACKAADoCGvFCGqJCGpZAACKAADoCGuDCGtTAAAsAAC6AAF8AAGAAACEAAByAAFsCG7XCG2NAACCCG6HCG5ZAACKAADeAADaAAFOCL0NCHnPCHAZAAA0CHSjCHRhCHQHCHFXAABMCHHRAAA8CHLTCHKbAABOAAAoCHPJCHObAABOAAAoAAG2AAHwAADoCHmbCHjXCHYFCHXHAABMAAHwCHiBCHdDCHcHAABMAAHwCHhJCHgHAABMAAHwAAAMAABUCHlRAABaAAFOAAD4CJfRCIyXCIRFCHsBAAA6CIEHCH5JCHwDAAAqCHyTAABYCH0bAABaCH4hCH3jAACgAAD4AAHiCH7bAABaCIDDCH-TAAAsCIChCIBjAACgAAD4AADEAAHSCIKDCIHJAAAqCIJTAAAsAAAQCIMbAABaCIQJCIPTAABYAAHoAAHSCIjDCIgBCIVJAABGCIXTAAASCIfZCIehCIbbAABaCIdjAAIKAAD4AADEAAHyCIibAABaAAEACIxJCImTAABYCIwhCIrjCIqZAAIKAAE6CIvBCIubAABaAAD4AABUAACQAAAMCJATCI_ZCI-HCI3bAABaCI5JAADcCI9jCI8hAAIKAAByAAD4AABAAABkCJeJCJPDCJOZCJNHCJGBAAH0CJIFAAAqCJMjCJLbAABaAAEAAABUAABAAABkCJZBCJYhCJXZCJUbAABaCJWjAAIKAAD4AABkAAByCJdjCJcbAABaAAFWAAFcAAG2CLLjCKmbCKBhCJkZAAAyCKAXCJzFCJoBAABQCJuJCJrDAAAqCJtTAABYAAASCJyDCJxTAAAsAAHyAAHuCJ7DCJ6BCJ3JAAGICJ5TAABWAAHyAABcCJ_JCJ-TAABYAAE6AAAMAABkCKVFCKUXCKNJCKGDAAAqCKMHCKJBAABQCKLTAABYAAASAACMCKTTCKQBAABQCKSDAAAsAAHsAADEAAByCKlBCKeDCKdXCKaJAAGICKcTAABWAADEAAByCKkJCKjTCKiXAABYAAByAACQAAAMAAGACLKhCLJHCK4JCK3XCKsTAABYCKyDCKvFAAAqCKxBAADGAAEACK2BCK1FAACmAAFuAAASAAAoCLITCLBFCLAXCK9BAACmCK_DAAAsAAHSAAAoCLHBCLGDCLFXAABgAAAoAAAMAAEAAAHWAAHQAAFsCLzXCLiFCLhbCLaJCLRDAAAqCLZHCLYZCLVBAABQCLXTAABYAAASAADeAAEkCLgTCLdBAABQCLfDAAAsAAC8AAE2AAD4CLyBCLrTCLqbCLnDAABWCLpJAABYAAAMAAD4CLxDCLwJCLvbAAGIAAD4AAE2AAFAAABUAAFOAAAGCQRRCQQXCOdNCNIPCL7HAABMCMrFCMQJCL_DAAAqCMHLCMCTAABYCMEbAAG-CMGBAAA6AAHgCMJBAAA6CMPZCMMTAABYCMObAAAkAAHgAAHwCMeZCMTbAAAkCMVBAAA6CMbDCMYLAAGSCMaTAAAsAACwCMdLAAGSAAHSCMqhCMhBAAA6CMpLCMkbAAG-CMoDCMnTAAAsAAEcAAD0AAHwAADoCM_DCM2BCMvJAABGCMxTAAASCM1ZCM0LAAGSAACwAAEcCM-jCM7ZCM6bAAAkAAEACM9hAAA8AADoAABUCNDJCNCTAABYAAGWCNHLCNGZAAGSAAESAAAMCN0FCNZJCNMDAAAqCNYZCNPTAABYCNRBAAA6CNXbCNUHAAAuCNWLAAG-AAAaAAHgAAE0CNpHCNoZCNdbAAAuCNfBAAA6CNlDCNiTAAAsCNkLAACKAACwCNnLAACKAAHSAAE0CNzTCNyLCNtBAAA6CNvDAAAsCNxbAAG-AAHYAAAaAAAQCOSDCORZCOGBCOBHCN6bAAAuCN8JAABGCN-TAAASCOALAACKAACwCODJAABGCOFTAAASAAAQCOQjCOLHCOKbAAAuAAEACOPLCOObAAG-AAEAAAAaAABUAAE0COcTCOVJAABYCObLCOaHCOZZAACKAAE0AAHcAAAMAAGWCQPLCPCHCO_PCOibAACcCOyBCOrJCOmDAAAOCOoTAAAQCOqFAAA6AAGWCOtFAAA6COxDCOwTAAASAADSAAAqCO-FCO5JCO2DAADqCO4TAAAQAAHgCO9DCO8TAAAsAADSAAEGAAEACPBZAACKAAE0CQOhCQNZCPqjCPXJCPITAAIGCPQDCPLBAAFgCPNFAAIMCPPbAAAyAAEACPWFCPTBAAA6CPVbAAAyAAHgAAGWCPZPAAA8CPpTCPiDCPdBAAASCPfFAAAsCPhbAAAyAAEACPoFCPlBAAA6CPnbAAAyAAEGAAAqAAAQCP8BCPtFAAA6CP1DCPwTAAASCP0JCPzbAACyAAD4AADSCP7TCP6JCP5bAAC0AAD4AAAqAAGWCQGDCQFFCQCJCQBbAAHGAAD4CQETAAAsAADSAABUCQMJCQLTCQKbAAC0AAD4AADIAABSAABoAACEAAAGAAAiCSPjCRQLCRPbCRAhCQXZAAAyCQ_XCQuBCQbHAABICQlTCQkPCQfDAABeCQhJAAC-CQjFAABCAAESAAE0CQtJCQoDAACyCQsFCQrPAABCAAE0AAGWAAEcCQ-FCQxHAABICQ5JCQ4NCQ1TAABYCQ3DAAAqAAASAABoCQ9DCQ8TAAAsAAEcAAH6AAAgAAAiCROPCRHHCRGXCRFZAACKAADoAAAiCRNNCRMXCRLZAAGSAADoAAAiAACEAAB2AAHOCSONCRvPCRuXCRdFCRWHAABMCRcbCRbZCRahAAAyAACMAAHwAAHOCRpDCRoBCRhHAABMCRnhCRkJAAH4CRmTAABeAACwAACMAAAgCRtJCRsTAABYAAGWAAAMAAAiCSNbCR6FCR5XCR4HCR3ZCR2hAAAyAAB2AAE0AAAaAAAiCSGDCSFXCSEBCSDHCSCZCSBhAAAyAAB2AAE0AAAaAAAgAAAiCSMJCSLTCSKXAABYAAAiAAGWAAAMAAHOAAAGAACGC68VCmVLCYwlCVLnCSWNAAAICUaHCSZPAAAaCTZRCScjAACGCS-JCSfTAACwCSrFCSiDAAGiCSkBAADMCSmXAAEiCSqbCSpZAAAmAABkAABsCS1DCSuBAABKCS0bCSxZAAAmCSzXAAEiAABkAAB8CS9ZCS4bAAAmCS8BCS7XAAEiAAAsAAB8AACOCTKBCTBFAADMCTFTCTEDAAASAAAqCTJZCTIXAAEiAABYAAC4CTQbCTNZAAAmCTPXAAEiAABkCTYDCTXFCTUTAAGgCTWXAAEiAABYAAB8AABuCTvTCTcXAAEiCToBCTfhAACMCTnjCTiDAADICTmZCTlbAAICAAAoAABkAAA8CTuFCTrJAACwCTtDAAGgAABGAAA6CUNbCUKZCUBBCT4FCT1hAACMCT3jAABUAAA8CT6jAAICCT8XAAEiCUADCT_JAAD0AABYAAAsCUDXAAEiCUJDCUIFCUHJAAGiAABYAAA6AAASCUMXAAEiAABkCUZJCUSFCURXAAEiAAAoCUYDCUXBCUWXAAEiAAAoAAB8AACAAAB6CUcXAAEiCVKPCVBRCUwBCUhFAADMCUnJCUkDAABKCUmTAACwAAAsCUvZCUqjAACGCUsbAAAkCUuhAAB2AABwAABoCU0bCUzZAAAkAABoCU8DCU7FCU4hAAB2CU6jAACGAABwAAB8CVAJCU_TAACwAABsAABuCVJbCVIZCVFhAAB2CVHjAAIsAACgAABoAAAoAABMCWlRCVOjAACGCWKhCVRHAACMCWFNCVqFCVVXAACCCVfTCVYJAACwCVebCVbPAAB2CVdZAAHKAABkAAD4CVhBAADsCVpDCVkJAAAqCVoZCVnPAAB2AAAQAADgAAFcCWEBCV3JCVuPAAB2CVwDAABKCVyTAACwCV2ZCV1XAACCAAAsAACOCV9ZCV6PAAB2CV8bAAHKAAD4CWDDCWAXAACCCWCTAAASAADgAAEQAABUCWJZCWIbAAHKAAD4AABoCWYBCWXZCWWbCWPHAAAmCWRPAAAkCWVNCWUXAACCAAByAAF2AAD4AADoCWkbCWjZCWcHAAAmCWiNCWfXAACCCWhPAAAkAAByAAF2AADoAAD4CX1bCXIPCWpHAAAaCWzZCWsjAAIsCWyXCWvNAACCCWxhAAB2AAF2AAFOCXHNCW2XAACCCW6JCW5hAAB2AADoCXADCW_TCW-hAAB2AADoAADgCXGFCXFTCXEhAAB2AADoAADgAAEQAABoCXcZCXTjCXMHAAICCXOhAAAyCXSNCXRXAACCAAByAAF2CXbhCXWHAACMCXaNCXZXAACCAAFOAADaAAA8CX0XCXfNAACCCXzHCXkTCXjhAACMAADoCXqFCXpJCXohAACMAADoAAC4CXyDCXxBCXwJCXvhAACMAADoAAC4AABcAACOAABoAABkCYNPCYMXCX5NAACCCX_JCX8HAAAaCX-hAAB2AAF2CYLTCYGBCYDHAAAaCYFhAAB2AAF2CYKDCYJFAAAsAAB8AABuAAB6AAAoCYRNCYQXAACCAAAoCYvHCYgTCYXBCYWhAACMAAFsCYfFCYeXCYbJAACwCYdDAAAsAABuAAAoAAB8CYuJCYnFCYmXCYlhAACMAAFsAAAoCYtDCYsBCYrhAACMAAFsAAB8AACAAAB6AACaChObCedZCa-HCY1RAAAmCZ_BCY4PAAAaCZsjCZPFCY8NAAE-CY-hAAAyCZGJCZBDAAD0CZDXAAFmCZFnAABUAAByCZOTCZJDAAGaCZLXAAFmCZNnAABUAAByAAC6CZfDCZSTAAGaCZUJAAD0CZcNCZXhAAAyCZZXAACCCZbnAAD2AAByCZehAAAyAAC6CZhhAAAyCZrTCZkJAACwCZqNCZnXAACCCZpnAAD2AAByAAAqAACQCZ-XCZvFAAFmCZ3TCZyNAACCCZ0DAAGaCZ2JAACwAAAqCZ9DCZ6NAACCCZ8JAAD0AAJKAAFkAAFSCatjCaCPAAAaCaEhAAAyCasFCafDCaQJCaJNAAAqCaLTAACwCaNXAAB-CaPnAAGeAAByCaYNCaTTAAD8CaVXAACCCaXnAAD2AAByCaeTCabXAAAsCadnAAGYAAByAAC6CanNCamTCajXAACCCalnAAD2AAByAAASCarJCaqTAACwAAASAAG6AAG4Ca9XCa8FCaxNAACCCa3JCa0DAAB-Ca2TAACwAAASCa7DCa6TAAAsAAJKAAFoAAEeAAFSCdQNCb3JCbCXAACCCbaRCbLBCbGDAABKCbIFAADsCbKTAACwAAAsCbTjCbOnAADmCbQPAAAkCbShAAAyAAByCbZFCbWTAACwCbYDAAAqAAFeAAEeCb2jCbvBCbkDCbfPAAGqCbhnAABSCbjhAAAyAAByCbsFCbnhAAAyCbpPAAImCbrnAABUAAByCbuTAACwAAAsCb1FCbyDAAAqCb0TAACwAAASAAA6AAFSCctFCcKBCb7PAAImCb9RAADsCcHjCcGTCcBnAABUCcDXAACCCcFhAAAyAAByAAAQCcJXAACCAAFSCcMXAACCCckRCcZhCcQjAAAyCcWDCcTTAAD8CcVPAAAkAAAQCcYPAAAkAAI4CcjTCccDAAD8CcePAAAkCcijCchnAADmAAByAADGAADiCcsjCcnhAAAyCcrDCcqTAAD8AADiAAHAAAFSCcvXAACCCdDjCcyhAAAyCdCDCdBTCc6BCc3PAACoCc5nAAECAAByCdARCc9PAAAkCc_nAADmAAByAAA6AADiAAGuCdPRCdMDCdLBCdITAAASCdKPAAAkAAAQAAEeCdOPAAAkAADqAAFSCechCdzPCdUjAAAyCdWRAAAkCdyXCdlFCdaBAAGOCdgDCddJAAB-CdfTAAAsAAJKCdkJCdjTAACwAAASAAFoCdxBCdsTCdpDAACoCdrJAACwAAAqCdwDCdvJAAGqAAJKAAFkAAEeAAFSCd1jAAAyCebRCeKBCeBJCd6DAABKCd-FCd9XAAA6AABMCeATAACwAACWCeJTCeEDAAASCeIFCeHXAAA6AABMAAAqAAAQCeWDCeVFCeQTCePXAAAsAABMCeUJCeTXAAB-AABMAAAQAAEeCeaJCeZTAACwAAHIAAFoAAJIAACECf1PCegHAAAaCf0hCfLJCfKNCelXAACCCe3jCeuDCepBAAH8CerFAAAqCetRAAA8AAA6CewRAAA8CeyTAACwCe2BCe1FAAIuAAAsAAASCfBFCe6DAAAqCfARCe9BAADsCe_TAACwAAFeAAFSCfJBCfIRCfFDAABKCfHTAACwAAAsAAFSAAEeAABoCfzNCfOXAACCCfijCfZFCfSBAAIuCfURAAA8CfYDCfXTAAD8AADgAAHCCfhDCfgTCfdBAABeCffRAAA8AAA6AADgAAEQCfsDCfrTCfmFAAD8CfqBCfpRAAASAAFSAAEeAADgCfyFCfxBCfwRAADsAAFSAAGcAAEQAABoAAGyCf5NCf4XAACCAABkChNHChMhCgljCgSJCf_RAACiCgLFCgEDCgDXAAB-AABkCgIBCgHXAACkAABkCgKTAACwAAASCgRBCgODAADGCgQTAACwAACOAABcCgkTCgVRAACiCgdBCgYDAADKCgcFCgbXAACkAABkAAAqCgjDCgiFCghXAAAsAABkAABcAAG8AAC4ChLRCg6TCgxBCgqDAAASCgsJAACwCgwFCgvXAAA6AABkAAAqCg5FCg0JAACwCg4DCg3XAAAsAABkAAFoAAEeChEDChDJCg-BAABKChCFChBXAAB-AABkAAEeAAC4ChKFChJBChIXAAA6AABkAAFqAACOAAEqAAGyAABoCkuRCjJBCjIjCiNNChUFAADsChsDChXJAABKChZnAADmChhhChcHAACiCheTAAASChgPAAA8AAAQChjXAACCChrZChqPChnHAAAaChpTAAASAADiAAByAADoCh4HChvPAAAaChxhAACiCh3TCh0XAACCCh2nAADmAAByAACQCiEJCh7TAACwCh_PCh-XAACCAAAsCiDZCiCXAACCAAAsAACOCiMZCiHXAACCCiLhCiKPAAA8AADqAAGuAAEQCijhCiQHAACiCiSPAAA8CiiXCiZDCiWJAABKCiYTAAASAAAQCibFAAA6CihZCigJCifTAACwAACWAAAqAABoAABMCjHHCi0JCinDAABKCipPAAAaCixFCisXAAA6CiwZCivnAABUAAByAABkCizTAACwAACQCi2PAAAaCjGTCi9XCi6DAAASCi8FAAA6AAAqCjFZCjADAAASCjEFCjDnAABUAAByAAAqAABkAAC6AACEAAB0CktjCksFCj5NCjOXAACCCjkTCjRnAADmCjbhCjUHAACiCjWDAAD8CjYJAACwCjaPAAA8AADyCjjPCjeDAAD8CjgHAAAaCjiJAACwAAHaAAByCj4DCjnnAADmCjvhCjqHAACiCjsJAAAqCjuPAAA8AAAQCj3ZCjyJAAAqCj2HCj1PAAAaAAByAADiAADoAABsCkbDCkQHCj9hAACiCkFJCkAXAAB-CkCPAAAaCkEnAAFMAAByCkHPAAAaCkPTCkKXAAAsCkOZCkNnAAFAAAByAABkAAC6CkahCkTPAAA8CkZXCkWJAAB-CkYTAAAsAAAQAABMAACECkrJCkeTAACwCkqXCklhCkiPAAA8CkkHAACiAACsCkpHCkoPAAAaAACqAACEAABsAABuAAB8AAB0CmUjClrBClOPClNXCk0NAACCClCTCk_hCk4DAABeCk6HAAAaCk8FAABCCk-JAACwAAAqClBHAAAaAACEClMJClJhClGDAAH8ClIFAABCAACAClLHAAAaAACEAAB6AAAoClSNClRXAACCAAAoClqHClfTClehCldXClYDAADKClaFAACkClcJAACwAAAqAAAoAACSClpJClohCljDAADGClnFClmXAACkAAAoAACAAACSAAB6AACaCmTFClwNClvXAACCAAAoCmGJCl9PCl0HAAAaCl8XCl7hCl4DAAB-Cl6TAACwAAASAACEAAAoCmFHCmEXCmBDAAB-CmDTAACwAAASAAAoAACaCmSDCmRTCmMPCmLXAAAsAAAoCmQHCmPXAAAsAAAoAACaAAB6AABuAAB8AAB0CvNlCqCnCmZXAAEiCqBNCoWFCndRCmeBAADMCm6TCmvHCmiJAADSCmkDAAGgCmubCmnZAAFYCmtPCmqhAAB2CmsjAACGAAFgAABkAACyCm5PCmyhAAB2Cm0jAACGCm2DAAGgCm4JAADSAADGAAJgCnSPCnJbCm-ZAAAkCnIHCnBhAAB2CnDjAACGCnHDCnGJAAAqAABqAAFiAACKCnRDCnMhAAB2CnOjAACGCnQJAAAqAABqAABsCncHCnbZCnWbAAFYCnaDCnZJAAAqAABqAABsAABkAAJgCn7JCnuPCnhTAADSCnjDAAAqCntBCnsbCnnZAAIgCnphAAB2CnrjAABUAAFQAAAoAAASCn6HCnxhAAF2Cn5jCn0DAAAqCn4bCn3ZAAD2AABkAAAoAAA8AAJgCoVTCoKPCn_DAAGgCoJBCoIbCoDZAAIgCoFhAAB2CoHjAABUAAFQAAAoAAFUCoUHCoTZCoSbCoPBAAE-CoRDAAGgAAFUAAAoAABkAAJgAABqCpGJCoZTAADSCpFDCowBCodRAADQCopPCoobCohZAAIkConHCokhAAB2ComjAABSAAFQAACKAAAoCovHCouZCotbAAD0AAAoAABkAAJgCpEbCo7ZCo6RCo1jAACGCo3hAAHKCo5HAAFYAAEaAAA6CpDPCo-hAAB2CpCjCpBRAACGAAA6AAD-AABkAAB8AAAsCqADCptPCpaRCpLjAACGCpNhAAB2CpVbCpQZAAAkCpUBCpTTAAASAABqAAD-CpZBCpYTAAASAABqAAB8CpsbCpdhAAB2CplZCpgjAAIsCpkBCpjTAACoAABqAAA6CprjCpqTCppBAADIAAA6AABqAAFQAAAoCp_ZCp4bCp3HCpyRAAFYCp0jAAD2Cp2hAAF2AAA8AAJgCp-RCp9BCp8TAAASAABqAAB8AAAoAABkAAAAAAAWCvMNCs5XCrWFCqrHCqIhAACeCqKPAABMCqcRCqNBAAA6CqVTCqQDAAAsCqSJAABYCqUjAACGAAFaCqXjAACGCqbDCqaJAAAqAAF-AABeCqqjCqfBAACICqlJCqiDAAAqCqkTAABYAAASCqpDCqoTAAAsAAF-AAF6AAA8CrVhCq-jCqvBAACICqxPAAB2CqzRAACGCq5JCq2DAAAqCq4TAABYAAASCq9bCq8ZAAAyAACKAACcCrAPAAB2CrURCrNJCrEBAAA6CrGDAAAqCrITAABYCrMZCrLbAAHKAACuAACKCrTTCrQBAAA6CrSDAAAsAAFaAAAQAAEmAAF0Cr8HCrZhAACeCrzBCrsDCrjJCrePAABMCrgRAABGCrijAADAAAA8CrlPAABMCrrTCroRAAASCrqjAADIAAA8AAF-CruPAABMCryTCrxJAABYAAAAAAF4Cr7bCr2PAABMCr6ZCr5RAAAuAAGAAADoAAB8CsgDCsVBCsKjCsJhCsCPAAB2CsERAACGCsGJAADACsITAADIAAAQAAF0CsUhCsNPAAB2CsTRCsQJAABGCsSTAAASAAAQAAEmAAF0CsfbCsehCsZPAAB2CsdRCscZAAHKAACKAAA2AAF0AAB8Cs4JCstbCssZCsrhCsmPAAB2CsoRAAHKCsqTAABYAACYAAF0AACKCs3BCswTAABYCs2RCs1PCs0hAAB2AAF0AACYAACAAAB8AAAACuDPCtiRCs9hAAB2CthHCtSBCtLJCtCDAAAOCtKZCtFbAAAkCtHFAAAKCtJTAAAQAAAsAADoCtRTCtODAAASCtQFAAAKAAAAAABqCtWbCtVZAAAkAADoCtgFCtbTCtajAACGAAD4CtfDCteJAAAqAABqAABsAAB8AAF0CuCbCtrJCtmhAAB2CtqZCtpjAAIsAAFOAADoCt1DCt0TCtzjCtwZAAIsCtyhAAB2AADoAAFOAABqCuBBCuAFCt7ZCt6jAAIsAAFOCt_TCt-hAAB2AADoAABqAAAAAAFUAAAoCuzRCuyHCuZTCuYhCuPBCuKJAAGmCuMFAADOCuODAAASAAAACuTbCuSZAAHKAABkCuXFCuWjAACGAAD4AAB8AAByCunDCumJCulhCueBAAGoCugFAAAqCukbCujZAAHKAABkAAB8AAByAABqCuxFCusBCurhAADOAAByCuwbCuvjAACGAAFcAABsAAAsAAA-CvLbCvKHCvJZCu8BCu7hCu6jAAAyAAFOAAByCvCJCvBhCvAjAAAyAAFOAAByCvIDCvHhCvGjAAAyAAFOAAByAAFUAABkAAA-AAAoAAAEC67NC3KHCzhJCxSFCwFXCvUDAAAqCvWPAABMCvsRCvjjCvahAACgCviZCvdBAAA6CvfTAABYCvhbAAAuAACqAAGyCvrbCvmZAAAuCvoBAAA6CvqTAABYAAFqAAB0Cv8hCvzjCvwBAACmCvyTAABYAAASCv7ZCv6bCv3BAAE-Cv5TAABYAAASAAB0AAEqCwEbCwDZCwABAAE-CwCTAABYAAASAAGyAACSCw1RCwIDAAAqCwWBCwLPAAAKCwVZCwObAAE-CwUjCwRhAACmCwTnAABUAAByAAB0AABkCwkTCwZPAAAQCwjZCwcbAAAwCwijCwfhAAIICwhnAADUAAByAAB0AABkCw0bCwzjCwuZCwpPAAAkCwrhAAAyCwtnAAD2AAByCwyhCwxPAAA8AABkAAGyAAFeAABsCxRjCxQbCxFZCw6BAAE-Cw8nAAD2Cw-DAAAqCxETCxBPAAAQCxDhAAAyAAByAAASCxPhCxIDAAAqCxKBAACmCxOPCxNTAAAQAAASAABkAAGyAAAoAAFSCy6BCyDRCxcPCxXDAAAOCxZTAAAQCxbXAABMAAAsCxqTCxfXAABYCxpZCxibAAAwCxojCxlhAAIICxnnAADUAAByAAB0AABkCx4DCxtXAABGCx3ZCxwbAAD0Cx2jCxzhAADGCx1nAABSAAByAAB0AABkCyCZCyBhCyAXCx9jAACgCx_bAAAuAAB0AAAsAACQAACOCytjCyQDCyHhAADGCyPZCyKbAAD0CyOXCyNPAABMAACSAAAoAAGyCyeTCyTPAAAQCyVXAABYCydbCycZCyZhAAAyCybnAAD2AAByAABkAAAoCysbCynZCyihAAAyCymPCylXAABMAAAsAACQCyrPCyqXAABMAAAsAACOAACACy5bCy4XCyxPAABMCy3ZCy0DAAD0Cy2TAABYAAFkAAEqAAFSAAB0CzgbCzfjCzWRCzLZCzATAAAwCzCXAAAuCzEPAAAkCzGhAAAyCzKDCzJnAAD2AAByAAAsCzVhCzOPAAA8CzQTAAIICzUDCzTXAACgAABkAACOAAGyCzaPCzZXAABMAAA6CzeZCzdhAAAyAAG4AABcAAEeAAB8C2lTC1YDC0RFCz6RCzxjCzohAAIWCzqnAAFACzwZCztPAACWCzvXAAAsAAByAADoCz5bCz0ZAAIYCz2PAACWCz4XAAAsAABkAAB0Cz8XAAAsC0QjC0HhC0GbC0BBAACmC0DPAACWC0FZAAAyAABkAAAoC0JPAACWC0PbC0OZC0NnAAD2AAByAABkAAAoAAFSC01BC0URAAASC0kXC0XPAABMC0fjC0ahAABgC0eZC0dbAAEoAACSAAGyC0jZC0ibAAEoAAB0AAEqC00jC0zbC0uZC0phAAAyC0rPAACoC0tnAAD2AAByC0yhC0xPAABeAABkAAGyAAAoAAFSC1XbC1WjC1JZC1CRC07PAAAkC09XAAAuC0_hAAAyC1BnAAD2AAByC1EhAAAyC1IPC1HXAABMAAA6AAG4C1VhC1QPC1NRAAA8C1PXAABMAAA6C1URC1TXAACgAABkAABcAAGyAAEeAAB8C2kFC2BBC1ujC1dhAACmC1tZC1gbAAE-C1oRC1jPAAAKC1lXAAA6C1nnAABUAAByC1sPC1rXAABMAAAoAACSAAGyC14RC13bC1yZAAE-C10PAAAKC12XAAA6AABkAAB0C2AbC17ZAAE-C1_PC1-XAABMAAFSAAEqAAB0C2jbC2ijC2VRC2OZC2HPAAAkC2JXAAAuC2LhAAAyC2NnAAD2AAByC2UhC2RPAAA8C2TXAACgAABkAAGyC2dZC2YhAAAyC2cPC2bXAABMAAFUAAHsC2hPC2gXAABMAAFUAAGkAAC8AACyAAAAC3JXC2oPAABMC3IZC25bC24hC2tjAAAyC2zFC2wBAAE-C2yRAAAuAAE2C23DC22RAAAuAAE2AAAAAADEC3HRC3AFC2_jC2-hAACgAADEAAB0C3GDC3FjC3EhAACgAADEAAB0AAAAAAC0AADCAABqC4uJC4FPC4EhC3tjC3QRAAA8C3oXC3dBC3UDAAH4C3cZC3XFAABCC3ZTAABYC3bbAAAyAACAAACKC3fTAABYC3nZC3ibAAAyC3mFC3lDAAAqAAASAAB8AACKC3sbC3rZAAAyAACKAAAoC4DbC4CZC3xRAAAkC4BXC36FC31DAAAqC33BAAGOC35TAABYAAASC38TAABYC4ABC3_DAAGMAAFkAAEeAAFSAACKAAB0AACMC4lRC4kXC4JTAABYC4XDC4WZC4NBAABGC4PFAAAqC4VbC4UjC4ThAAAyAACMAAEeAAB8AACKC4jFC4aBAAA6C4ibC4hZC4ghC4fjAAAyAAGKAACMAACKAACuAACYAAJgC4tbC4sZC4rjC4qhAAAyAACMAAEkAACKAACcC6CDC5rTC5qZC5NbC5APC4_hC42BAACoC44jAAAyC4-FC47RAAAkC49XAAAsAAFSAAEeAACMC5MXC5LhC5EjAAAyC5GFAAAsC5KBC5JRAAASAAEkAAEeAACMAAJgC5dRC5cjC5RBAAASC5bFC5UnAAFAC5WXAAAsC5aPC5ZhAAA8AACMAAA-AAB8AAB0C5pPC5ojC5nXC5iFAAAsC5mBC5lhAABeAACMAAB8AAAoAAB0AACcAACKC6BXC6AZC53bC52hC51PC5yjAAAyC50RAAAkAAE2AAAQAACMC5_RC5-hC59jC58PAAA8AAAQAAB0AACMAAC0AACKAABqC66FC6pBC6oZC6VXC6UhC6NPC6KbAAGOC6MjAABCAAB0C6PRAAA6C6TbC6SjAAAyAAEkAACcAACMC6nTC6mPC6fbC6ehC6bRAAAkC6djAAAyAAFSAACMC6ljC6kRC6jhAAA8AACMAAAoAAB0AAJgAABqAACKC65ZC64bC6xXC6wjC6vhAAAyAACMAAC8C63TC62PC61RAAAkAAFUAAJgAABqAACyAACKAAAAAAAGDFmRDFlXDAWPC9jNC7CHAABMC8gFC7FBAAA6C7thC7YTC7JnAAByC7LjAAA8C7NJAABYC7PDAAAsC7XLC7WbC7TZAAAkC7VlAAG0AAGcAAD4AAFaC7ajAAA8C7kDC7dJAAAqC7jZC7gbAAAkC7inAAByAAD4AADcC7slC7nLAAG0C7rbC7qZAAAkAACKAABWAADIC8PLC78JC7xTAABYC7zDAAAqC77bC72ZAAAkC76lC75nAAAIAADoAAGyAABWC8KTC8HjC8AnAAFOC8GZC8DDAAAsC8FbAAAkAAHaAADoC8JDAAAsAADGC8OlC8NnAAAIAAJYAAGmC8fZC8YJC8TTAABYC8VDAAAqC8XbAAAkAABWC8cDC8bTAAAsAACwC8ebAAAkAACyAACKC9KDC85BC8kJAABGC8mTAAASC8whC8vZC8qjAAA8C8sbAAAkC8unAAByAAD4AADcC84ZC83LC82lC81nAAAIAAJYAAGmAACwAADcC9JbC9AhC89jAAA8C8_nAAByAABUC9CZAAAkC9ILC9HjC9GlAAIAAAGyAAD-AACKAAB8C9OJC9NTAABYAAEOC9iZC9hLC9WnC9TlAAAIC9VhAAByAAGuC9gTC9ZbAAAkC9fBC9ehC9djAAA8AAD4AAHeAAB8AAAYAAAAAAEQC-xnC-WFC9nBAAA6C93DC9qTAAAsC9uHC9tJAADqAAEMC92LC9xhAAByC91lC90JAAGiAAEMAACEAAAWC-VLC96jAAFOC-MJC-FlC9-HAABAC-AhAAByC-EbC-DZAAAkAABoAABwC-LbC-IZAAAkC-KhAAByAAGyAAB0C-UbC-TlC-QHAABAC-SZAAAkAABoAAFoAABuAAAWC-wLC-ZjAAFOC-pHC-clAABAC-oBC-jDC-gJAAAOC-iTAAASAAEMC-nTC-mJAAAQAAAqAAEOAAEeC-rhAAByC-vbC-uZAAAkAABoAABwAAAWDAVLC_-HC_hTC_MBC-3DAAASC_BjC-6hAAA8C_AZC-9JAAAQC-_FAAA6AAAqAADoC_LbC_EZAAAkC_KhC_HJAAAQC_JFAAA6AAAqAADoAAD4C_abC_PJAAAQC_VjC_SZAAAkC_UhAAA8AADoC_ZDC_YFAAAsAABUAABSC_gFC_dJAAAQC_fDAAAsAABuAAB8C_9JC_wFC_lDAADqC_nBAAA6C_vjC_ubC_rZAAAkC_thAAA8AADoAABWAAJUC_8DC_zBAAAOC_7bC_6jC_3ZAAAkC_5hAAA8AADoAABUAAB8AAAYAAEMDAUZDABbAAAkDAHBDAGhDAFjAAA8AAD4AAF2DATFDAOJDANjDAMhAAA8AAF2AAD4DASDDARTAAAsAAEMAABuAAB8AABoAAAEDDQNDB_TDAaJAABYDBMFDBLZDAujDAfnAAFODAthDAiHAACgDAkBAAA6DAsLDAnDAAAsDApbAAAyDArlAAIAAAHYAAAaAAJaDA-bDAxHAAAuDAzBAAA6DA1DAAAsDA9LDA8hDA7lDA6nAAAIAAJSAAIeAADGAAAaDBKhDBBBAAA6DBDDAAAsDBJLDBIlDBHnAAAIAAD4AAB0AACyAABOAAA0DBoDDBPBAAASDBnbDBmZDBbjDBUHAAAuDBWhAAAyDBaLDBZlAAIAAAB2AAAaDBlhDBeHAAAuDBkLDBjlDBinAAAIAABUAAEeAAAaAAJOAAA0AAB8DB-HDB9LDB0hDBtjAACgDBvlAACMDBzbDByZAAAuAAA0AAB0DB8ZDB3bAAAuDB7jDB6nAAFOAAJaAABOAAA0AAAAAAJWDCvDDCuZDCVHDCEbAAAuDCKjDCHhAACgDCJnAAFOAAJaDCUhDCPFDCOnAAF2AAD4DCTBDCSnAAF2AAD4AAB8AABODCtJDCYBAABGDCaFAAAqDCsbDCjjDCehAAAyDCiLDChlAAIAAAB2AAAaDCrhDCqLDCplDConAAAIAABUAAEeAAAaAAJOAAB8AAAQAAA0DDPFDCyBAAA6DDAjDC_ZDC-bDC3HAAAuDC5hAAAyDC9LDC8lAAIAAAB2AAAaAABWAAA0DDOlDDNhDDGLDDFnAAAIAAJUDDMZDDLHDDKbAAAuAABWAAAaAAA0AABeAADIAAEODFkHDEVTDEULDDrjDDWnAAFODDqhDDZJAAIIDDhBDDgZDDdDAAASDDfFAAA6AAAqAAA0DDlbDDkZAAAyAAA0DDpDDDoFAAAsAAB8AABuAAJaDEBhDDulAACMDEAbDD_ZDD4FDDzDAAAsDD1BAAA6DD3JAAAwAAFoDD-BDD7DAAASDD9JAAAwAAAqAAEeAAA0AAB0DETbDESZDELBDEGDAAASDEIJAAAwDEKFAAA6AAAqDERFDEOJAAAwDEQDAAAsAAJQAAJOAAA0AABOAAAWDFjJDFAFDE_ZDEsnDEbjAAFODEdBAAA6DElDDEkLDEhhAAHeDEjbAAHEAABOAAAWDErlDEqLDEphAACMAABeAAAWAADIDE-LDE9hDE2jDExDAAIODEzbAAAyDE1BAAA6AABWDE8bDE5BAAA6DE7DAAHEAAJUAAD4AAJaAAAEAAA0DFiDDFhZDFSBDFRLDFKjDFHhAADGDFJlAAC8AAB2DFMbAAD0DFQhDFPlAACMAAB0AABOAAAWDFgbDFfLDFajDFXhAAAyDFZlAAICAAB2DFehDFdlAACMAAEeAAJOAAAWAAB8AAA0AAEOAAEMAAGsAAAcDN-bDKvnDIWlDGzLDFsNAAAIDF4HDF3XDFwPAABADF2ZDFzhAACMDF1jAAICAAA8AAA0AAAcDGyPDGTJDF-hDF9XAAByAAAcDGSjDGJBDGCDAAC8DGEFAABUDGITDGHXAAG2AAAcAAEODGRFDGMDAAGiDGQTDGPXAAG2AAAcAAASAAEyAAJMDGxZDGmBDGdhDGYFAAIqDGcTDGbDAACoAAAqAAEMDGlTDGkXDGhDAACoDGjFAAGOAAAqAAAcAAEMDGwXDGvDDGqhAAByDGuFDGtTAAAsAAEMAAEyAABEAAAcAABoAAGsDIVNDIOZDHlBDHIHDG5FAAE-DHBDDG8JAAD0DHAXDG_TAAEoAACwAAAcDHHXDHGJDHFTAABYAAEOAAAAAAAcDHkPDHVhDHMFAAIqDHSDDHPJAAJeDHRTAACoAACwDHUXAAByAAAcDHjXDHcDDHZJAAGMDHbTAACoAACwDHeFAAGODHiJDHhTAABYAAEOAAAAAAAcAAAaDINXDH6HDHxJDHqPAABMDHwFDHtDAAAqDHvTAABYAAASAAEyDH5DDH0hAAF2DH4FDH3TAAAsAACwAAEyAABKDICJDH9TAABYDIBDDIAFAAAqAAEyAAASDIMDDILPDIGhAAByDIKFDIJTAAAsAACwAAEyAAAaAABKAAAcDIUPDITHDISXAABMAAAcAACKAAA0AAAWDKujDKBZDJGFDItNDIcHAAD2DIsXDIfhAAAyDIhBAABUDInJDIkDAAAqDImTAABYAAASDIrDDIqTAAAsAAGmAAGoAAAcDJFXDIwhAAAyDJEHDIzBAABUDI9JDI2DAAGeDI8LDI7PDI6TAAAQAAASAAB2AAAGDJDLDJCDDJBTAAAsAAEMAABEAAAGAACEAAAcDKABDJhDDJgXDJXNDJMHAAD2DJUPDJPhAAAyDJRJAABSDJTTAACoAAGmDJWhAAAyAAB2DJZhAAAyDJfHDJcTAAFcDJeJAAD0AAEMAACEAAAcDJ_TDJyNDJlHAAD2DJpJDJoXAABYAAAcDJxPDJwLDJvXDJuhAAAyAAGuAAAcAAAAAAHcDJ-LDJ9XDJ2hAAAyDJ8HDJ7JDJ6PAAAQAAB2AAAqAACEAAAcAAAGAAEOAAAgDKtPDKYHDKXXDKGNAABMDKKFDKJhAAByAAGyDKWBDKPDDKOhAAByAAGyDKVLDKUTDKTJAAAQAAAqAAEOAAAGAAAgAAAcDKgJDKfNDKeXDKdhAAByAAGyAAAcAABoDKsTDKnDDKmXDKlhAAByAAGyAAAcDKrBDKqFAABUAAEQAAH0AADcAAA0AACGDN9XDMcNDLlFDLePDK1HAABMDLJZDLIjDK5hAAAyDLBJDK8DAAAqDK-BAAGODLATAABYAAASDLHTDLEBAAGODLGDAAAsAAJcAAJYAAEgDLdhDLcjDLVJDLODAAAqDLULDLRTAABYDLTBAABCAAASAACKDLbTDLYBAABCDLaDAAAsAAH0AADcAAEgAADoDLkZDLjjDLihAAAyAAJaAAEgAAA0DMbBDMGDDL5ZDL0PDLrHAABMDLzjDLuhAAAyDLwJAAGMDLyTAACoAAJYAAEgDL4hDL3jAAAyAAEgAAJaDMFPDL8HAABMDMEhDMDjDMAJAAH4DMCTAABeAADcAAEgAADoAAA0DMaTDMJJAABYDMZLDMUZDMPhDMOjAAAyAAEgDMTPDMSHAABMAAHeAAJaDMYHDMXPAABMAAA0AAEQAAAAAAAYAAAUDN8LDNzPDNWJDM5FDMyHDMxjDMkDAADqDMqhDMnBAABCDMpTAAAQAAASDMwZDMtBAAGODMvTAAAQAAASAADoAAEgDM4ZDM3jDM2hAAAyAAF2AAEgAABoDNVBDNGHDM9TAAAQDNFDDNEjDNBZAAD0DNDhAADGAADoAAEgAAAYDNUhDNNTDNMZDNLjAAAyAAEgAABoDNTDDNSZDNRjAAAyAAEgAABoAAAYAAF2AAAUDNyTDNtBDNiZDNhjDNchAAAyDNeDAACoDNgFAAGOAAAqAAEgDNsHDNrhDNqjDNnDAABeDNpFAABCAAAqAAEgAADoAABoDNxDDNwFAAAsAAAUAABEAAEMDN7HDN6ZDN5jDN4hAAAyAAJaAAEgAAA0AAGsAAAEAAAcAABa"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1461
