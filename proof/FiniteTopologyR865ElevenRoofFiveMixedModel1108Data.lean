module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1108

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1856, 1856, 448, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [65], [66], [132], [257], [136], [513], [258], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49212, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨92, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨387, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨858, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨774, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨50442, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541962, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨729, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨542288, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541369, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541833, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨542220, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540732, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543280, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2572, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨14474, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨12672, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨55424, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨546944, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨553658, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21168, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨553785, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25392, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨62729, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53257, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2314, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨645, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨14601, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨544777, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2261, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨57354, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548874, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨249866, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49978, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨394496, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨425994, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328832, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨196992, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨541498, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1205, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592000, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1386, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨12291, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨21763, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1334, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨360457, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨208896, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨406656, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨297141, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296202, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40970, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨233482, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417792, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨329952, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨22752, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨36873, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327733, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨328368, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨20533, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51381, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787722, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨679936, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362624, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53642, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360842, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨405557, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨407045, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨408661, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨330837, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨329221, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨36949, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39429, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37258, ⟨[(1,6), (4,6), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨626688, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨24682, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨696320, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨24630, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨26976, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨37516, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543030, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37584, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328499, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨394032, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨362755, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51510, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428288, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393270, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨296528, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296278, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41046, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50518, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328963, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨407776, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨41808, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22716, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨42336, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2185, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨23561, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨23097, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨406192, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨407740, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨329916, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,10), (3,10)], [68]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3132, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨38076, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788048, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329305, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨2390, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨38112, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327785, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1257, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨360533, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361299, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426070, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426832, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414080, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨692608, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨299696, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [132]⟩⟩,
  .edge ⟨299061, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨53718, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37334, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20918, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨299446, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [66]⟩⟩,
  .edge ⟨548950, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300160, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨692227, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨551168, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692870, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨12934, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨300291, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨39171, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413699, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨197941, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788661, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786492, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨304384, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨197814, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨198794, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨13494, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨296073, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41353, ⟨[(0,6), (4,6), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426377, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352640, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨13621, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨198921, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨43139, ⟨[(0,6), (1,6), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428163, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394371, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨304259, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (3,8), (1,9), (4,9)], [65]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨607360, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨246922, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222336, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨657664, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨236038, ⟨[(1,6), (2,6), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233558, ⟨[(1,6), (2,6), (2,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨252160, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426764, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨235776, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428550, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217142, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨59910, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549587, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41740, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42300, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨234848, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨234252, ⟨[(2,6), (4,6), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789040, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50700, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨234320, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50389, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340074, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨342586, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨395616, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨342368, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨340022, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨920070, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917590, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788790, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341248, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨866560, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41683, ⟨[(0,6), (1,6), (2,7), (4,7), (0,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨866822, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21299, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨352259, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨615173, ⟨[(3,5), (4,5), (0,6), (2,6), (1,8), (2,8), (1,9), (3,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨606261, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨671798, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨544853, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545619, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨430853, ⟨[(3,5), (4,5), (0,6), (2,6), (1,8), (2,8), (0,9), (4,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨353029, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨631168, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨352902, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨414342, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨361168, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25267, ⟨[(0,6), (1,6), (2,7), (3,7), (0,8), (2,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨393907, ⟨[(0,6), (1,6), (2,7), (3,7), (0,8), (2,8), (1,10), (3,10)], [65]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426707, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328118, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨360918, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426453, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393653, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨13061, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨197381, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨49849, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨303158, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨303795, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (0,8), (2,8), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨295609, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨246458, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197338, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨656208, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨672560, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨655446, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655753, ⟨[(0,6), (4,6), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨672181, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (1,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨655829, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589833, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655370, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14550, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨198870, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨361100, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14677, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨198997, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨590544, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606896, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨590294, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606646, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨197254, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨57813, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25013, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨589909, ⟨[(0,6), (2,6), (2,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41429, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303541, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (1,8), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨303920, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨631557, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨13673, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨13145, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨632117, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨693557, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨656736, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692997, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨673024, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨631430, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨630787, ⟨[(0,6), (1,6), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨591072, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨631990, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨864342, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨547075, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨800950, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545238, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787798, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545488, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363013, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨545162, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨852362, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨354569, ⟨[(0,6), (4,6), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨340784, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨342332, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨395580, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨197866, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨13018, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13546, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨234812, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨236598, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197993, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨197465, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨218368, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨800009, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787980, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨799882, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BggfAu5RAJMXAC5lAAGVAABiAAQPAAJZAABkAALhAACaAANjAADKAAPbAABOAABwAASjAADKAAUbAABOACmdABnLAA-JAAZTAAB4AArFAAcNAAACAAiBAAfZAACOAAhhAACKAABwAAkDAADIAAmHAAAAAAqhAApZAABSAABoAAByAA9BAA2ZAAvHAAA8AAxDAAEqAAzNAAACAA1hAABSAAHsAA4NAAACAA8DAA7hAADGAABwAAEmAABAABANAAACABaBABHHABEZAAA8ABGhAABuAABwABNDABKZAAEqABMhAADGAABwABZFABUhABRZAABSABTTAAIeAAIuABYTABXZAACsAABwAAHIAAAGABiDABdHAAA-ABhFABgTAAAMAAASAAAGABmhABlZAABSAABoAAByACRBAB8ZABrHAAA8ABtDAAEqABvhAABSAB7NAB2FABzJAACqAB1TAACsAAAaAB6JAB5TAAAoAAHsAAE2AAIsACQhAB_DAADGACBHAABuACJFACINACFJAAECACHTAAIeAAAaAAIwACPJACONACNTAAAoAAEmAAIwAAE6AABwAChDACUHAAA-ACgNACbFACYJAAD4ACaTAAAMAAAaACfJACeTAAAoAABAAABeAAEAAClhACkZAABSAABoAAByAC4nAC3hACuBACrHAABuACtZAACyAACuAC0LACxNAAB6ACzZAACyAACuAC2ZAACyAACuAAFUAACWAH1dAEKZAC9PAAAsAC_VAACYADfBADCHAAA8ADInADFbAABOADHhAACyAABYADYFADLTAACsADRJADONAACqADQLAACOAAD8ADXhADUjAAFcADWDAAEqAAHYAABYADehADbjAAFcADdDAAEqAAHYAABYAEJhADijAAFcAEIDADlbAABOAD1LADsJADpFAADIADrTAACSAABAADuNAAACADwHAAA-AD0TADzFAAAMAAAGAAASAD_TAD4FAAAMAD6HAAA-AD-JAD9NAAAoAAEAAABeAEHJAEGFAEDNAAD4AEFHAAA-AAEAAABAAAAaAAFMAABYAEMbAABOAEOVAACYAGiPAFbBAESHAADkAE6nAErJAEeFAEXLAACQAEZNAABGAEbhAABgAEdDAAAIAAF6AEghAABgAEoLAEjTAAAiAElNAAACAEnjAAFWAABwAEqjAAFWAABwAEthAABgAEzLAEwNAAACAEyjAAFWAABwAE1DAAAIAE5FAE4TAABAAAAaAAGCAFOFAE9DAAAIAFHNAFAJAABGAFGjAFDTAABAAFFLAAACAAAaAAHYAFNLAFKTAABAAFMJAACQAAD0AAD8AFWJAFVTAFSLAACSAFUNAAAoAAD8AAI-AFaNAFZLAAACAAEyAAAGAGhDAF6JAFpFAFgLAADIAFiNAAD4AFkHAAA-AFohAFnnAABgAAD8AAD-AF1TAFsLAACSAFuNAAAoAFyhAFxnAABgAAD8AF0HAAA-AAD-AF5hAF4jAABaAACiAACoAGOhAF9jAABaAGHFAGATAAAMAGGLAGDNAAACAGFnAABgAAD0AAAaAGNLAGKNAAACAGMHAAA-AAAGAACgAGaFAGRHAAA-AGXNAGULAAACAGWTAAAMAAAaAGZTAAAMAAD2AGgLAGdNAAACAGfHAAA-AAAGAACKAABoAHWLAG5TAGmJAACSAG4jAGvDAGqHAAA-AGsNAAACAGuFAAAMAAAGAGxnAAFWAG3HAG2hAG1BAAFGAABoAABYAAJAAAB0AHJDAHIjAG9nAAFWAHHhAHAHAAA-AHGFAHDJAADIAHFNAAACAAD0AAI-AABYAAB0AHVjAHMnAAFWAHUFAHTHAHQJAAAAAHSNAAACAAD0AAJAAAEmAAB0AH0jAHrDAHaHAAA-AHqhAHdBAAByAHpNAHkFAHhJAAD4AHjTAAAMAAAaAHoJAHnTAAAoAABAAABeAAEAAABYAHzhAHyBAHvHAAFGAHxnAAFWAAJAAABoAABYAAB0AH3bAABOAJLjAIIhAH7ZAAFgAH9nAAFWAIDHAIADAAA-AICBAAFGAABoAIHDAIGBAAByAABEAABKAIKnAAFWAIuHAIPPAIOZAABkAABSAItVAISDAAA-AIgJAIZFAIWNAAAGAIYLAADwAAAEAIfTAIcLAAAaAIeNAAAoAAAEAAGmAIoLAIjNAAAwAInFAImTAAAkAAHkAAEcAIsTAIrFAAAkAAC4AACMAABYAJKBAIzPAIyDAAAIAABKAJJVAI6LAI5DAI4ZAAEqAABSAABKAJCJAJBNAJADAI_ZAAEqAABSAABKAAAEAJIFAJHTAJGDAAAMAABKAACMAAAgAABYAAHWAACCAWcPAOBVAJilAJZHAJSDAAB8AJUBAAE8AJWZAAEeAJYbAAE0AABoAJbZAAEeAJdbAAE0AJfjAABUAJhhAABYAABwAL2dAKbHAJmDAAAOAJunAJpBAAAYAJrjAAIIAJthAAFQAAByAJwZAACuAJybAADQAKCFAKBBAJ2TAABAAJ8LAJ5JAAAAAJ7NAAACAAAoAKAJAJ_NAAAGAAD8AAFyAABoAKOJAKJTAKGNAADOAKILAAAaAAD8AKNhAKMjAABaAAGEAAGQAKWNAKRLAAACAKVhAKUjAABaAADMAAGCAKajAKZhAABaAAISAAGGAK7nAKejAAIIAK0NAKrJAKiTAAAUAKqFAKlDAADYAKnBAAF4AKphAAFQAAByAAAkAKtLAAACAKvhAAFQAKxZAACuAKzbAADQAABwAK2hAAFQAK4ZAACuAK6bAADQAABwALfJAK-ZAACuALAbAADQALQDALJFALEBAAAIALGLAABsALINAADYAAD8ALPTALMLAAAaALONAADOAAD8AAAkALeBALXFALULAABeALWNAAF4AAD8ALdTALaLAAAaALcNAADOAAD8AAAkAABoALxFALiZAACuALsTALlBAABAALrhALoDAAAMALqbAADQAABoAAHWALwLALvNAAACAAAoAAFyAL1NAL0LAAACAAEyAAAGANMbAL5ZAAAqAL9nAL8hAAGkAABSAMnLAMSHAMBNAADiAMHFAMEJAAFsAMGTAAFqAAAoAMJBAAE-AMRJAMMDAAB-AMQjAMPhAABaAABSAAEsAAGcAMmBAMdFAMWJAABeAMYDAAAIAMaTAABAAMcNAADiAAAoAMfDAAAIAMhNAADiAMlJAMkTAAAaAAAkAAAGAABEAM_JAM-NAM1HAMsTAADeAMuDAAB-AMwBAAE-AM0jAMzhAABaAABSAAEsAM9BAM4DAAAIAM6FAAH0AM8TAADeAAAkAABEAAAEANHFANGTANDBAABAANFHAAFqAABEAAAiANLHANKBAAE-AACOAAAgAOAjANPhAABaAN_ZANSnAAEMANgLANbHANWNAAD6ANYBAACIANaDAACwAAGUANfBANeDAAAIAABKAAHWANwHANvNANoJANlBAACIANnDAACwAAGUANqBAACIANuFANtTAAC8AAAiAACKAAAEAN-NAN3JAN2BAN1DAAAIAABKAAHWAN9FAN8TAN7BAABAAAHWAAAiAAAgAAAEAABSAACCAQ9HAO2DAOFZAACwAOHbAAB-AONlAOKjAABWAOMhAACeAABwAO1nAOQjAAHYAOSBAAAIAOkFAOjdAOcLAOXJAAAAAOZNAAACAObTAAAMAAAoAOiNAOfJAAAGAOhTAAAMAAAaAAAwAACCAOuJAOtTAOsdAOpLAABQAOrNAAAKAAAwAACCAACiAO0LAOzNAOydAAACAACCAACkAACgAAEOAPyBAPBnAO6ZAACIAO8hAAHWAO-jAAHQAPAbAAE-AABwAPxlAPaTAPFFAABAAPLJAPILAAHEAPKNAAASAAAwAPZdAPOZAAA8APQjAAFAAPYNAPTLAAACAPVbAAE-APXhAABuAABwAAHOAAAeAPwdAPdZAAA8APnNAPgLAAACAPibAAE-APkhAABuAPmjAAFAAABwAPpjAAFAAPvJAPsbAAE-APuhAABuAABwAAAoAAAeAAEOAQAnAP5jAP2bAAC2AP4ZAAEMAABoAP_hAP8ZAACyAP-bAAGkAABoAAByAQ8lAQ7dAQcTAQPZAQKJAQHLAAA0AQJNAADAAAAwAQMhAABSAQOjAAEKAAByAQbbAQWJAQTLAAA4AQVNAADeAAAwAQYhAAFCAQajAACCAAByAABoAQsNAQfLAAACAQlZAQihAABSAQkjAAEKAAByAQrbAQohAAFCAQqjAACCAAByAABoAQyhAQvZAABSAQxbAAFCAABoAQ6JAQ5jAQ2ZAAEKAQ4bAACCAABoAAByAAAoAAAeAAEOAU_nAToJARxNARKTARDZAADAARFhAAHkARHjAAHKARJbAADeAABwARwFARVDAROZAAEWARQjAAHOARSbAADWARUhAAHoAABwARfBARYbAAH0ARajAAHUARcZAACqARehAAHyAABwARlZARijAAEMARkhAACyAAByARvdARubARpjAACWARrLAAACARthAAGkAAByAABoAADmAAAkATnLASgTAR9bAR2ZAAAqAR4dAAA4AR6lAAH4AR8hAAGkAABSASFZASAjAAEMASCdAAA0ASElAAEQAACCASThASQBASJFAABAASLjAABaASNlAACMASPdAAHmAACCASSdAAHmAADmASfjAScBASXFAABAASZlAADEASbdAAHMAABSASedAAHMAADmAABwATmFAS3ZASkjAAEMASmbAAAqASohAACyASwBASrDAAAIAStdAACOASvlAAESAACCAS2DASzdAAEYAS1lAAEaAACCAAByATJbATCdAS7jAACWAS9hAAGkAS_BAAHwATBDAAC4AAByATIBATFhAAGkATHlAAH2AABSAADmATdBATUhATNjAABaATPDAAAIATRdAAGYATTlAACKAACCATcjATXDAAAIATZdAAHSATblAAG4AABSAABwATlDATkdAThhAAHqATjjAAGaAABwAADmAABoAAAkAAAwAUoFAUPTAT-bATthAAGkATvZAAAqATxBAABAAT9dAT0jAACWAT6LAT3NAAACAT5DAAAMAAByAT8DAAAMAAByAADmAUGjAUBZAAEMAUDBAABAAUFDAAAMAABoAUIBAABAAUKDAAAMAUOZAUNhAACyAAByAABoAUnLAUmNAUTdAAACAUbZAUWbAAAqAUYlAAB6AUajAAEMAACCAUdlAAB6AUlhAUkBAUhbAAGkAUjjAABaAACCAADmAABSAAAoAAAaAU-LAU9NAUsdAAACAUulAAB6AU0ZAUxbAAAqAUzjAAEMAACCAU8hAU7BAU4bAAGkAU6jAABaAACCAADmAABSAAAGAADwAWbdAWalAWFJAVmLAVNTAVGbAAA4AVIZAAA0AVKhAACMAVMjAADEAABwAVlFAVYDAVRZAAEYAVTbAAC4AVVhAAGyAVXjAADMAABwAVgBAVbbAAHwAVdZAACOAVfjAAG4AAHYAVkhAVjjAABaAAHYAAHWAAAkAWENAV5FAVwDAVrBAAAIAVtZAAEUAVvhAAG0AAHWAV0BAVzjAAG2AAHYAV4hAV3jAABaAAHYAAHWAWDTAV8hAAGqAV-jAAEIAWCBAWBDAAAIAAHYAAHWAAAkAAAwAWVFAWQTAWJBAABAAWPhAWMjAABaAWODAAAMAAHYAAHWAWULAWTNAAACAAAoAAAaAWZNAWYLAAACAADwAAAGAAEOAAAeAkcVAdVHAXIDAWhdAAAOAWjlAAB8AWpnAWmjAAHYAWobAAB-AACCAWzLAWsbAAB-AWyjAWxhAWwZAACAAAAuAABgAACCAXHNAW-JAW3bAAB-AW9jAW8hAW7ZAACAAAAuAABgAACCAXGTAXBFAAAMAXFBAXEZAACIAAAuAAEwAAAiAAAEAZkdAXLbAADQAYfZAXOBAAA8AX4TAXjnAXcNAXTJAAAUAXVLAAACAXXFAAAcAXZhAACyAXbjAAIIAAByAXeFAAAcAXgjAAIIAXihAACyAAByAX3hAXmjAAI6AXuJAXpNAADOAXrLAAAaAXtlAABSAAD8AXwFAAF0AX2NAXzLAAACAX1lAABSAADMAABGAABgAYMhAX7jAAI6AYLFAYCLAX_NAAACAYBJAAAAAAAoAYElAABSAYKJAYHNAAAGAYJnAACyAAD8AAGuAABAAYeFAYTLAYQNAAACAYSJAAAAAAAoAYZJAYYjAYXnAAIIAABgAAByAYdlAYcjAABUAAByAACMAABAAY5FAYiTAAF0AYoLAYlNAAACAYnJAAAAAAAoAY0hAYzBAYslAABuAYunAAHWAYyJAYxNAAAGAAD8AAFyAABoAY4jAY3nAAIIAABgAABwAZPNAZOTAY9JAADOAY_LAAACAZHlAZCjAABUAZGhAZFBAABuAABoAABwAZNBAZMhAZLnAAHWAAIWAAGCAABoAAEmAZjJAZiTAZZjAZULAAAaAZWlAABUAZYnAAIIAAD8AZhhAZgBAZdLAAAaAZflAABuAADcAABoAABwAAEmAAHaAbYlAarnAaABAZphAABuAZrbAAE0AZ7NAZuLAAB6AZ0TAZxJAADSAZzFAAI-AAC4AZ2ZAACIAZ6FAZ5JAAAGAAA0AAEmAZ9ZAACIAZ_jAABUAABwAaYTAaLNAaEJAADSAaGLAAB6AaIbAAE0AaKFAAI-AAC4AaNFAAI-AaPbAAE0AaXJAaWZAaTjAABUAaVhAACyAAByAABoAABGAaabAAE0AaqFAahLAaeNAAB6AagJAAEyAAAoAapZAaoJAalhAACyAanjAABUAAByAAGsAABoAABAAa_JAa4NAavTAADSAazBAayhAABuAABgAa1bAAE0Aa3jAABUAACWAa-ZAa7bAAE0Aa9jAABUAACWAAAuAbNNAbCLAAB6AbMTAbJFAbGjAABUAbIbAAE0AACWAbLbAAE0AAC4AAAiAbXTAbUFAbRjAABUAbTbAAE0AACWAbWbAAE0AAEcAAAoAdGZAchhAbcnAACyAcALAbtjAbgNAAFuAbmFAbjJAAIyAblTAAFwAAAoAboBAACIAbsJAbrTAAAaAABAAABGAb_bAb4FAbxJAAFsAbzBAACIAb1NAADiAb3TAAFqAAAoAb6NAADiAb-JAb9TAAAaAAGEAAGGAACCAcSJAcRNAcKjAcFTAAF2AcHBAACIAcJFAAAGAABAAcQbAcNFAAAGAcPTAADeAAGEAACCAAAEAcgTAcZFAcWbAAFqAcYjAAFwAACCAcfjAceNAcdBAACIAAEwAAAEAADMAAAiAcjBAACIAczJAcybAcrNAcoTAADeAcqFAAAGAABAAcxLAcuFAAFsAcwTAAAaAABAAACEAAGUAc9LAc8bAc3NAADiAc7FAc6TAAFqAAAoAABGAAGUAdFnAdEFAdDTAdCbAAFqAAGUAACMAACKAABgAdUnAdPbAdKjAAC2AdOhAdNBAAHWAAEsAABSAdThAdSBAAHWAABoAABSAAAuAhhnAfqNAeDjAdalAABUAdcdAAIIAdwZAdvBAdghAACyAdoFAdjJAACqAdlTAAIGAdnLAAIEAACMAdqLAAIEAduJAdtTAAHKAAAkAADuAADkAdybAAC2AeCDAd7FAd2JAAHOAd4TAAAMAd6LAAIEAAA0Ad9LAAIEAeBJAeATAAHKAAAkAADgAAAmAehlAeGLAAB6AeSJAeJTAADSAeRFAeMDAADUAeQhAePBAAECAADkAAE4AAAkAegBAeVbAAE0AebZAeYDAAEoAeahAACyAAE4AefDAeehAADaAABwAAAmAADkAfFdAekLAAACAeyJAenTAAAUAexFAeqDAADYAewBAetZAACqAevbAADQAAAmAADkAAAkAe-hAe1bAADQAe3ZAACyAe9FAe8DAe7TAAAMAADqAAAmAADsAfEFAfDDAfCTAAAMAACMAAE4AADuAfpbAfoBAfXFAfShAfLJAAHyAfNTAAH6AfPZAACyAfRLAADiAAA0AfWZAfVDAABoAAE4AABSAfhhAfgTAfbJAADeAfdDAAIMAffLAADiAADMAAAkAfnTAfkJAADeAfmLAADiAADuAAAkAADkAACCAgabAftjAAC2AgZBAgGhAf7FAfyTAAH6Af0ZAACyAf6JAf3LAAIAAf5dAADQAACGAAAoAf9ZAACyAgFJAgETAgBLAAAaAgDdAADQAACGAAAkAAAGAgYDAgJZAABoAgTJAgQLAgNFAABsAgPTAAAaAAAkAgSdAADQAACGAgXFAgWTAAAMAAAoAAAGAAE4AADkAhEZAhDBAgyjAgfDAAEgAgpFAgiTAAIGAgoJAglLAAICAgndAAIIAAC0AAAoAgrdAAIIAgxJAgwLAgvTAAAaAAAkAAC0AAAGAg0hAACyAhCDAg3lAAEoAg9JAg8LAg7dAABqAACCAACEAhBFAhATAAAMAAAoAAAGAAE4AADkAhgDAhbJAhMLAhJFAABsAhLTAAAaAAAkAhUjAhTBAhQhAAByAhSdAAIIAACGAADkAhalAhZBAhYhAADaAABwAADkAADcAhfFAheTAAAMAAAoAAAGAAAmAitdAhulAhlbAADQAhtBAhqDAhphAADaAABgAhsjAABUAAHYAADkAiOJAh9LAhyTAAAaAh8FAh1DAABsAh7BAh4ZAACOAh6bAADQAAAmAADkAAAkAiNhAiMNAiBTAADOAiLFAiEDAADYAiIZAiHjAAI6AAHYAiKbAADQAAAmAAAkAAD8AABgAigNAiRLAAACAifFAiehAidBAiYDAiXTAAAMAAFyAicjAibTAAG8AAFyAAHYAADkAABgAAEyAisFAirhAiqTAipBAimDAAAMAiojAAG8AAHYAADkAAAoAABgAAAGAjfJAi4lAixbAAE0Ai3DAi2BAi1hAADaAABgAADkAABKAjeZAjLbAjKBAjBNAi-FAACqAjATAADeAAAkAjJLAjEFAAFEAjGDAABoAjITAAAaAAAkAAAEAADkAjdjAjchAjVLAjUBAjRFAAEuAjTTAAAaAAAkAADkAjbNAjaBAjZDAAByAABKAADkAAAEAABgAACCAAAuAkHLAjuNAjjbAADiAjtDAjsBAjnlAAB6AjrjAjqhAAByAABgAACCAADkAABKAkGBAj5DAj4TAj1lAj0hAADaAABgAj3FAAAMAAAGAAAoAkFjAkEbAkDTAj-lAABUAkCZAkBFAAG6AAAGAAAuAAAoAABKAAHYAADkAkbFAkaTAkZBAkQlAkNDAAAMAkPbAAE0AABKAkYNAkTDAAAMAkXbAkWZAAG6AAAuAABKAAAEAADkAAAiAAAgAsMnAozHAl6DAkhbAAB-AkjjAAHYAlTZAkmBAACIAlALAk1dAkqNAAACAkwJAktFAAAAAkvTAABQAABAAk0FAkzTAAAMAAAoAABGAk_lAk4NAAB6Ak8FAk7hAACyAAFUAk-hAACyAAFUAACCAlChAACyAlSlAlLFAlKNAlHJAAAGAlJTAAAMAAAaAAAwAlRJAlQNAlPTAAAKAABAAAAwAABeAABYAl5lAloLAlXNAAB6AlnhAlaBAABuAlgFAldJAAEyAlfTAAAMAAAoAlmJAllTAlkdAABQAACuAABAAABGAABwAl4hAlrBAABuAlzJAlyNAlvFAAAGAlxTAAAKAABAAAAwAl3FAl2TAAAMAAAaAABeAABwAAB0AnIBAl9ZAACIAl_hAAHWAmjLAmidAmDNAAACAmRbAmGjAACWAmMJAmJFAAAAAmLTAAA4AAHsAmQFAmPTAAFqAAAoAAHcAmbFAmUJAAAAAmajAmZTAmYlAAFeAABYAAAoAABwAmhjAmgJAmfTAAHMAAEmAAHaAABwAACuAm1bAm0dAmnjAACWAmvJAmuNAmrFAAAGAmtTAADeAAHsAAAwAmzFAmyTAAFqAAAaAAE2AACuAnHlAnAJAm_NAm-jAm7TAAEIAm9FAAAGAAEmAABwAAAwAnGFAnFTAnEjAAFeAABwAAAaAAE6AABYAoGLAntlAnMNAAB6AngFAnPJAAEyAnXjAnSbAAC2AnWZAnVTAAFeAAAoAABoAnfhAnaZAACyAneTAndbAAFqAABoAAAoAAByAnsJAnrTAnkbAAH4AnqZAnnhAACyAnpjAADEAAByAABoAABAAABGAoFjAoAdAnxbAACWAnzNAAACAn7FAn2JAAAAAn6ZAn5hAACyAABYAABoAn_JAn-TAAHMAABAAABGAoEhAoDZAACyAACuAABYAAFMAoeJAoRjAoKbAAC2AoQNAoNTAAHKAoPFAAAGAABAAAAwAodhAoUZAACyAocbAobNAoYFAAAGAoaTAADeAABAAAAwAABoAAByAoyFAoxTAoqjAojbAAC2AopZAomhAACyAoolAAFeAABYAABoAowhAotZAACyAovbAAFqAABoAAByAAAaAABeAqVNAo-LAo3dAAACAo5lAAB6Ao9ZAo8hAACyAABYAACuAp0JApNjApCTAAHKApMFApFDAAHOApJZApIBAACqAADkApLbAAC2AAAmAAAkApzBApehApRFAAHyApTZAACyApXbApWTAADeAAAkApdDApclApbTAAEEAAAkAAB0AAAmApqZAphFAACqAppDApkbAABoApodApnTAAGeAAAkAAFUAAE4ApybApxDApuFAADWApwTAADeAAAkAAE4AABwAADkAqUFAqTTAqSBAp_hAp6bAAH6Ap8ZAACyAp-DAAAMAAAmAqFZAqCjAAIGAqEDAAAMAAE4AqNbAqMdAqJjAACWAqLDAAAMAAE4AACuAqRjAqQDAAAMAAAmAABwAADkAAAaAADwAsLBArEZAqZhAACyAqtjAqsLAqjFAqeTAAIGAqiJAqhlAAESAABYAAAoAqlbAAC2AqrTAqqJAqplAADEAABYAAAGAAAkAAAwArDLArCDAq5FAqybAABoAq4dAq1JAACOAq3TAAAMAAAoAAFUArBJAq8bAABoArAdAq_TAAGSAAAkAAFUAAAGAAE4AAAwAsKLArlbArkdArJjAACWArVhArQFArNTAAGWArPJAAGYAAAoArUJArTTAAA4AAAkAAAGArdJArYTAAA4ArcDArbFAAC4AAAkAAE4ArjDAriFArhTAAAMAAAoAAAGAAE4AACuAsJDAr4jArxFArqhAAByArwdArtJAAGaArvTAAAMAAAoAACuAr3JAr2TAr1dAAHMAACuAAAkAAAGAsIhAsBFAsAlAr9JAACKAr_TAAAMAAAoAAB0AsHJAsGlAsFTAADCAAAkAAB0AAAGAABwAAAmAAAwAADkAu4dAu3lAtmHAtlhAsSBAABuAs0DAsVbAABIAsXjAABWAslLAsaNAAACAsgFAsdJAAAAAsfTAAAMAAAoAskJAsjTAABQAABAAABGAstFAssNAspJAAAGAsrTAAAMAAAaAAAwAszJAsyNAsxTAAAKAABAAAAwAABeAtKLAs3NAAACAtBJAs-TAs7bAAA4As9ZAABSAABoAtAFAAAAAABAAtJFAtITAtFZAABSAtHbAAFqAABoAAAoAABGAtaFAtVTAtOjAAFeAtUNAtRbAAFqAtTZAABSAABoAAAwAtZJAtYNAAAGAAAwAAAaAtkJAtdZAABSAtjbAtiNAthTAADeAABAAAAwAABoAABeAABgAuKNAtpLAAACAuJhAuIBAt3DAtyFAtvJAAECAtxTAAAMAAAaAt2JAt1TAAEEAAAkAADwAuBFAt6ZAABSAuAbAt9TAAGiAt_JAAECAAAaAAAmAuHJAuGTAuFjAAEIAAHYAAAkAADwAADkAABgAu2hAu1BAueDAuVFAuULAuRJAACKAuTTAAAMAAAoAAAwAudJAuYbAAGUAucLAubTAADCAAAkAAAwAAAGAuqFAuhZAABSAupbAukTAAGiAuoJAunLAACKAAAwAAAoAAAmAu0JAutZAABSAuzbAuyLAuxTAAA4AAAkAAAwAAAmAAAGAADkAABgAAEOAAAeBKvdA5WXAzdPAu-ZAAAsAvAVAACYAxwlAwrLAvwJAvFTAAB4AvbFAvIBAAB2AvKNAAACAvMHAAAAAvUDAvPbAAC4AvRhAACaAvTjAADMAABwAvWhAACaAvajAvZbAACCAABoAAByAvdNAAACAvvDAvobAvhHAABIAvjBAAFIAvlhAACaAvnjAACCAAG8AvqhAACaAvuBAvtjAAFKAABwAAG6AAAMAvyNAAACAwEHAv7DAv2bAABIAv4hAACaAv6jAABWAABwAv9hAACaAv_BAADkAwDjAwCbAACCAABoAAByAwGhAACaAwYjAwJbAACCAwRBAwMDAAFKAwQFAwPTAABAAAAKAAAGAwXFAwWDAwVTAAFiAAH-AABoAAAGAwiBAwdDAwcbAAFIAABwAwhFAwgTAABAAAAKAAAGAwqTAwpDAwoFAwnbAAFmAABwAAAGAAByAAI4AxZDAxCbAwvjAACCAwxHAABIAwzhAACaAw1BAAFIAxBNAw8FAw5JAADWAw7TAAFmAAAaAxAJAw_TAAAoAAG8AAEuAAI2AxEhAACaAxYjAxHBAAFKAxJHAABWAxRFAxQNAxNJAAEGAxPTAAFiAAAaAAH8AxXJAxWNAxVTAAAoAAG6AAH8AAFEAABwAxbhAACaAxrBAxeHAADkAxqNAxlFAxiJAABGAxkTAABAAAAaAxpJAxoTAAAoAAAMAABsAABmAxvjAxubAACCAABoAAByAyiDAyXbAx0HAABIAx4nAx3jAACWAABUAyKTAx7BAAFIAyDLAx-JAACSAyAFAAFmAyCNAAACAAAGAyJNAyGFAAFmAyIJAAAoAAEyAAD8AySJAyRFAyONAADWAyQLAAC4AAD8AAI-AyWNAyVLAAACAAAaAAD0AyhhAyanAABgAygjAydHAAE4AyfBAAByAAI8AABUAAGKAy6nAylhAABgAy5BAy0LAytJAyqTAAAiAysFAACQAAAMAyvNAAACAyzbAyyjAACWAABUAAGKAy4bAy3jAACWAABUAAGKAADaAzcHAy9BAADkAzPFAzILAzBJAAAAAzHhAzENAAACAzGTAAAkAAD0AADaAzKTAAAkAzOJAzNNAAAGAAD8AAAaAzXJAzWTAzTLAACSAzVNAAAoAAD8AAAMAzbLAzaNAAACAAIaAABsAACUAzfVAACYA3XlA1iLAzjNAAACA0ZJAzmTAAB4A0CFAz1DAzqbAAC4Az0ZAztBAACOAzvjAADMAzxHAAAAAzzhAABSAABaAAAqA0BBAz4ZAACOAz6HAAAAA0AbAz9jAACCAz_hAACKAABaAAAqAAAIA0YBA0XDA0KHA0HZAAA8A0JbAABIAAAqA0QbA0NjAACCA0PhAAGUAABaA0WZA0ThAABSA0VjAAEsAABaAAAqAAAMAABAA0xHA0mDA0djAABWA0fbAABIA0lZA0iBAAA8A0khAABSAABaAAAqA0wBA0pZAAA8A0rhAABuA0vjA0ubAACCAAAqAABaAAAIA1HjA00bAACCA1GZA09BA04DAAEsA08FA07TAACsAAAKAAAGA1FTA1AhAABSA1EFA1DDAAFiAAAIAAAGAAASAAAqA1hhA1UBA1PDA1MZAABSA1ObAAGUAAAqA1TTA1SFAAIeAAAGAAAKA1gTA1fnA1YZAABSA1eDA1dFA1cbAAFmAAAqAAAGAAAIAAHQAAASAABaA2gDA19jA1mbAACCA18ZA1pBAAEsA1rHAABWA1zFA1yNA1vJAAEGA1xTAAFiAAAaAAEAA17JA12hAABSA16NA15TAAAoAABAAAEAAABeAAAqA2HBA2GhA2BHAABuA2DZAABSA2FbAAGUAAAqAABaA2fhA2OHA2LbAABIA2NZAABSAAAqA2eNA2RZAABSA2ZFA2YbA2VJAADWA2XTAAFmAAAaAAAqA2dJA2cTAAAoAABAAABeAAEAAABaA3WBA2rHA2kZAAA8A2mhAABuA2qjA2pbAACCAAAqAABaA3VNA3CFA23ZA2whAABSA2yJAACqA22jA21TAACsAAAaAABaA3BbA26jAACCA3AhA29JAAECA2_TAAIeAAAaAABaAAAqA3MjA3FbAACCA3LZA3KJA3JTAAAoAAAMAABsAAAqA3UhA3PZAABSA3TJA3STAAAoAAAMAABsAABaAABmAAAIA4nDA4CbA3bHAABIA4BjA3enAACWA4AhA3xFA3iZAABwA3qNA3lJAADWA3nLAAACA3pTAAFmAAAaA3wLA3tJAAC4A3vTAAFmAAD0AAD8A3zBAAByA3_TA36LA33JAACSA35NAAACAAAGA3-JA39NAAAoAAD8AABeAABAAABYAABUA4mZA4lhA4kjA4HHAABMA4JnAACyA4XFA4QJA4NLAAFkA4PNAAFaAAD8A4STAAFYA4WNA4VLAAACAAAaAAD0A4jTA4eLA4bJAACSA4dNAAACAAAGA4iJA4hNAAAoAAD8AAEyAAI-AABUAABYAAAqA5VBA40nA4vZA4sHAAA8A4uhAACyAABYA4zbA4yjAACWAABUAAAqA5UHA43ZAAA8A5HJA5GhA4_FA48LAAAAA4-NAAAGAAD8A5FTA5CLAACSA5ENAAAoAAD8AAAMAABYA5PFA5KTAAAkA5OLA5NNAAACAAD0AAAaA5TLA5SNAAACAAIaAABsAACUAAAIBDMHA_LnA7cDA5bbAABIA6hZA5eBAAA8A5gjAAHYA6ENA5jLAAACA5zVA5uTA5nJAAAUA5pFAAAcA5rPAACuA5thAACyAABaA5wPAACuA5yhAACyAABaA51hAACyA59JA58PA55TAADAA57FAAAGAAG8AABaA6DFA6CPA6BTAAC8AAAaAABaAAEuA6GhAACyA6WFA6NVA6KTAAAcA6MPAACuAABaA6VLA6QJAAAAA6UPA6TTAAC8AAAoAABaAAAwA6gPA6ZVAACuA6fJA6eLA6dTAAA0AAG8AAAwAAHiAABaA6jjAAHYA6_LA6mNAAACA6-hA6pBAAHWA63FA6sJAAAAA6wVA6vTAAAcAAAoA62PA61TA60lAAHeAABUAAAoAAAqA69PA68JA67TAAHmAAG6AAHgAAAqAABwA7bhA7EVA7DPAAFQAAAqA7alA7HBAABuA7RFA7QNA7LJAAAGA7PPA7OTAAHeAAAaAAAqAAAwA7ZJA7YPA7XNA7WTAAGqAAG6AAAwAAAqAAFEAABUAABwA9KBA7fZAAA8A8BLA7iNAAACA70FA7lJAAAAA7zTA7oVAAAcA7qhAAHWA7wbA7tjAACWA7vPAABAAABaA7yPAABAAAAqAAAoA76PA75JA74TAAAWAAAMAAD4A8AbA79jAACWA7_hAAHWAABaAAAqA8fVA8EPAAAYA8YTA8HFAAAcA8RNA8KJAAAUA8MhAAHWA8QbA8PjAACWAABaAAAqA8XbA8UjAACWA8WhAAHWAABaAAAqA8ebA8bjAACWA8dhAAHWAABaAAAqA8hhAAHWA83bA8kjAACWA8uJA8tNA8sPA8pFAAAGA8rTAAASAAAMAABaAAAwA82FA81lA80TA8zPAABAAABaAAAaAABUAABsA9JlA9IPA9BFA9ANA89JAAAGA8_TAABAAAAaAAAwA9HJA9GNA9FTAAASAAAMAAAwAABsAAAqAAGKA_KPA9zVA9qTA9bJA9QNAAAUA9SFAAAcA9UhAAFQA9WZAACuA9abA9ZjAACWAAByAABoA9dFAAAcA9fhAAFQA9pNA9iLAAACA9ojA9lbAACWA9nZAACuAABoAAByAAD4A9shAAFQA9yjA9vbAACWA9xZAACuAABoAAByA-hLA92NAAACA-KFA95JAAAAA-BjA98bAACWA-AZA9_TAAC8AAAoAABoA-JhA-EZAACyA-ITA-HlAAHeAABUAAAoAAByA-WhA-NZAACyA-VbA-QjAACWA-UJA-TTAAHmAAAMAAD4AABoA-gjA-ZbAACWA-fJA-eTA-dZAAA0AABoAAAMAAD4AAByA-3jA-kbAACWA-2ZA-tTA-sNA-pJAADAA-rFAAC8AABsAAAwA-1JA-whAACyA-0FA-zNAAAGAAAwAAAMAAAaAABoA_JhA_AJA-_NA-8TAAHkA--FAAAGAAAMAAAwA_IFA_HTA_EZAACyA_GlAAHeAABUAAAaAABsAAByAAAIBA5lBAwPA_1ZA_QBAAA8A_SVAACuA_0jA_VDAABWA_lLA_eTA_ZJAAA0A_bNAAACA_dFAAC8AAD4A_gNAAACA_kFA_jJAAAAAAAoAAAMA_tFA_oTAAC8A_sJA_rNAAAGAAAwAAAaA_zJA_yNA_xTAADAAAAMAAAwAABsAAFWA_5DA_4jAABWAAFWBARNBAKBA_9LAAACA__VAAE8BAFFBACJAAAGBAETAABAAAAaBAJJBAITAAASAAAMAABsBAMLAAACBAQjBAPbAACCAABoAAFWBAhFBAcBBAVTAABABAXVAAE8BAbJBAaLAAAAAAAwAAAoBAgjBAfbAACCAABoAAFWBAvJBAqBBAlVAAE8BApLBAoTAAG-AAAMAAAwBAujBAtbAACCAABoAAFWAAD4BA4hBAzBAABuBA3DBA2jAABWAAFWAAAIAABgBB9NBB8VBBbPBA-ZAACuBBALAAACBBOJBBDFAAAGBBFTAADOBBNDBBIbAABIBBMhBBLjAAFSAAFWAAGMAAAMBBaTBBRFAAF0BBZDBBUbAABIBBYhBBXjAAFSAAFWAAGMAAGIAAFyBBnDBBebAABIBBmZBBhBAAA8BBlhBBkjAABMAAFWAABgAAAqBB1FBBqJAAAGBB0BBBtZAAA8BBzhBBwLAAACBByTAAF0AAFyAABgAAAIBB7TBB4JAADOBB6LAAACAAGIAAAMAAEOBDLLBCiJBChVBCMZBCDPAACuBCFBAAA8BCLDBCKhBCJjAABMAAFWAABgAAAIBCUbBCPDAABIBCRFAAAABCTTAAAaAAAMBCgPBCXFAAAABCZTAAAaBCfDBCehBCdjAAFSAAFWAAGMAAAMAAAqAAEOBDKjBC9DBCyhBCnZAABMBCpbAABIBCxTBCwPBCtFAAHsBCvBAAByAAHgAAAqAAAoBC0bAABIBC8ZBC3BAAA8BC7PBC6VAACuAAEOAABgAAGMBDJFBDIVBDFPBDCZAACuBDETAAF0AAAoBDHTAAF0AAAoAAEOAAD4AAFWAAD8BIanBGPNBDQLAAACBEcJBEbDBDwjBDVbAACWBDhZBDYFAAHOBDgTBDbPAADABDdVAAAUBDfBAAEgAADkAAAkBDjFAAHOBDvTBDmVAAAUBDuPBDphAAHkBDtBBDslAAGwAAGKAABCAAAqAAAkBEGhBD9TBD0PAAHkBD2VAAAUBD8BBD5ZAACyBD7bAAIMAAAqAADkBEFFBEABAAHyBECbAADWBEEZAACyAABCAAAkBEaPBERTBEKVAAAUBEMZAADABEQbBEPBAAFoAAFGAABwBEZFBEUbAADWBEYZBEXBAACqAAFGAABwAAAkAABaAAA-BFEjBEfbAACWBEtZBEsDBEjBAAEgBErPBEmVAACuBEqFBEpTAAEkAAAaAADwAADkAAA-BFDDBFCBBExhAAByBE7lBE6PBE1VAAFMBE5FBE4TAABAAAAaAADwAAAqBFBFBFAPBE_TAABAAAImAAAqAAIoAABCAAA-BFwhBFhlBFIZAABSBFgDBFVBBFMbAAGUBFUPBFPVAABYBFTFBFSTAABAAAAaAADwAAAqBFfPBFYVAABYBFeFBFdTBFcbAAGmAABCAAAaAADwAADkAAA-BFvFBFmPBFlVAAFQAABUBFuBBFpZAACyBFtbBFsDAAIMAAA-AAAqAADkAAIqBGOPBGBFBGABBF1TAABABF_VBF4ZAACuBF-bBF9DBF8lAAFOAADEAAA-AABwAAAaAAFGBGNlBGMVBGFZAACuBGLBBGKDBGJbAAFOAABwAAA-AAFGAADwAAIqAABaBIZDBHMjBGTbAACWBGtZBGWBAAEgBGsPBGZhAACyBGjFBGcTAAEkBGeVAACuBGiJBGhLAAGaAAAwAAAoBGlVAACuBGrJBGqLBGpTAAA0AAAkAAAwAAAGAADkBHLBBGwhAAByBHELBG9JBG0FAAGaBG8PBG7TBG4VAAAaBG6lAAGuAAGKAAAkAAAqBHDFBHCPBHBTAABAAAAoAAAqAAAGBHKlBHJVBHIPAAFMAAAqAAAwAAGAAABCBH4hBHPZAACyBHjBBHSbAAIMBHiPBHVVAAFQBHhLBHcJBHZFAAGYBHbTAAHmAAAkBHgFBHfTAABAAAAoAAAGAAAwAAAqBH3PBHmVAAFQBH2LBHvJBHqTAAHmBHuFBHtbAAC4AABCAAAkBH1FBH0TBHzbAAIKAABCAAAoAAAGAAAwAADkBIYBBIXPBIOLBIJJBICZBH_FAACOBIBTAAA0AAAkBIIbBIFFAAC4BIHTAAGsAAAkAABwBINFBIMTAABAAAAoAAAGBIWVBIRZAACuBIVlBIUbAAFOAABwAAF-AAAwAABaAAFGAAA-BJilBJZPBJYjBJXDBIyZBIhVAACuBItJBIoLBIlFAADMBInTAAA0AAAkBIqBAAEsBIshAABSAAHWBIvhAABSBIxBAAEsAAHWBJUBBJFJBI8TBI3LAAGuBI5NAAGwBI7VAAFMAAAwBJEFBI_LAADMBJBVAAFMBJDNAAEGAAAwAAAkBJHVAAFMBJPLBJKNAAACBJOFBJNTAABAAAAoAAAGBJTFBJSTAABAAAAaAADwBJWbAACCAABCAAA-AAFWBJhBBJgDBJfhBJejAAByAAFWAABgAAA-AADkBKuVBKlPBKEJBJzLBJoTAAAaBJyFBJrBAABeBJxDBJuZAACuBJwbAAC4AABCAAA-AAAkBKDNBJ2TAADOBKCFBJ5BAAF4BKBjBJ8ZAACuBKAbBJ_DAADWAAA-AABCAAFWAAAkAAD8BKYNBKHLAAACBKXFBKWjBKPhBKODBKNTAAHsAAFyAAA-BKRZAACuBKVBBKUTAABAAAFyAAHWAAFWAAEyBKkFBKjTBKijBKfhBKeDAAHsAAA-BKhBAABAAAHWAAFWAAAoAAAGBKthBKsDBKrBBKqjAAByAAFWAADkAAA-AABgAAEOBVhnBTilBP9PBLUXBK1hAABgBK3VAABiBK5ZAABkBLTjBK-DBK9bAAC2AADQBLQLBLPBBLGJBLDFAAB2BLFTAAB4AAAMBLINAAB6BLKHAADkBLOFBLNTAABAAAAKAAAGAABqBLSbAAC2AADQAAI6BOAHBMHBBLYhAABuBLaVAAE8BL0LBLnJBLeFAAEyBLgTAAHEBLmDBLjjAABWBLlZAACIAAI6AAAMBLpNAAB6BLvDBLsjAABWBLuZAACIAAI6BLzFBLyTAABAAAAoAAD4BMGbBL3DAAB-BL_FBL6TAABABL-JBL9NAAAGAAAwAAAaBMFJBMENBMDTAAASAAAMAAAwAABsAADQBM5DBMKjAABWBMwNBMNLAAB6BMlTBMWJBMRVAADSBMThAAGqBMVZAADAAAI6BMeZBMZVAAEeBMbFAAC8BMdbAAB-AADQBMkFBMhhAAHeBMjVAAI-AAI6AACOBMnbAAB-BMvVBMqZAAEeBMuFBMtJAAAGAAA4AAG6AADQBMybAAB-BM4VBM1ZAAEeBM3hAABYAABwAADQBNhVBM8ZAAEeBNQTBNFNBNAJAADSBNCLAAB6BNEFAAI-AACOBNHFAAI-BNPJBNObBNLhAABYBNNjAAC2AAByAABoAAD4BNgFBNXLBNUNAAB6BNWJAAEyAAAoBNfbBNeJBNbhAABYBNdjAAC2AAByAAGSAABoAAAMBNxLBNkNAAB6BNwZBNrTBNoJAAEQBNqFAAC8AAD4BNvFBNuJAAEyAAAoAAAMAABqBN_ZBN6JBN5NBN2TAADABN4FAAAGAAAMAAAwBN-FBN9TAAC8AAAaAABsAABqBPQNBODLAAB6BOrJBOWTBOHhAAGqBOJVAADSBOVDBOSjBONFAAEGBOPBAAGwBORZAADAAADmBOUZAADAAAI6AAA-BOqFBOpDBOajAAEGBOihBOdBAAECBOfZAACyBOhVAABYAADmBOmZBOlBAACqAAFGBOobAADWAABwAAA-AAAkBPDVBOuZAAEeBO6BBO5DBOybAAFOBO4TBO1hAABYBO3jAAFMAABwAAA4AAA-BPCbBPBTBO-hAABYBPAjAAC2AAFGAADoAABCBPPFBPOTBPHBAABABPNZBPMDBPLbAAEmAADQAAA-AADmAAAaAADwBP8DBPxbBPoBBPVVAAFOBPXZAABoBPhFBPahAAIMBPgLBPdJAAHABPfTAABAAAAoAAAwBPnJBPkhAAIMBPmjAAC2AAI6AAAGBPqjAAC2BPwhBPtVAABYBPvZAACyAADmAAFGBP7VBP0ZAAEeBP6BBP3hAABYBP5jAAFMAABwAABCAADQAAA-BR_DBQ-jBQBHAABWBQpZBQEBAAEgBQoXBQZFBQQJBQJNAAEGBQLTAAFiBQNVAABiBQPbAAC2AADQBQSTAAFiBQUVAABiBQYLBQXNAAB6AAASAAAaBQbVAABiBQjLBQeNAAB6BQiJBQhTAAB4AABAAAAGBQnJBQmbAAC2AADQAABeAADkBQtXBQsVAABiAACuBQ9BBQ6NBQ1JBQyFAAEGBQ0bAAC2AAAqBQ3LAAB6BQ5bAAC2AAAqBQ8bAAC2AAAqAADkBR-hBRjBBRCHAABuBREZAACyBRiVBRHXAABiBRVNBROJBRLFAAECBRNTAADSAAAkBRQLAAB6BRUTBRTFAACoAADgAAA0BRhLBRcFBRZJAACKBRbTAACoAAAoBRgJBRfTAAAaAAAkAAAGAACGAACuBRlZAACyBR9VBRoXAABiBR4NBRrLAAB6BRzJBRuTAADSBRyFBRxHAAAGAADkAABABR3HBR2bAAB-AAAqAADkBR8HBR7bAAB-AAAqAADkAACuAABaBThBBSKhBSDHAABuBSJXBSGVAABiBSIZAACyAACuAAA-BS0VBSNXAABiBSzHBSgNBSRLAAB6BSZTBSUJAADSBSWZAACIBSYFAAI-AAEYBSfFBScZAACIBSeJAAAGAAA0AAAMBSqFBSjZAACIBSpLBSmJAAEyBSoTAAI-AAAoAACGBSyJBStZAACIBSxbBSwjAAC2AABaAAAqAAD4AAA-BTgZBTNLBS4NAAB6BTMjBTDJBS8FAAESBTCTBS_XAAB4BTBHAACIAAA-AAAMBTFHAACIBTLFBTKTBTJXAACsAAA-AAAKAAAGAABaBTPHAACIBTfNBTWFBTVjBTUbAAC2AADQAABaBTeJBTdjBTcTBTbXAAAoAAA-AAAMAABaAABsAABmAACuAAAIBUUZBTlhAACyBUPPBTyBBTpHAACIBTvDBTsbAABoBTujAAEgAACCBTxXAABkAAA-BUKDBT7bBT2HAAB-BT4jAAC2BT6XAABkAAFGBUJjBUCTBT_HAAHYBUBXAABkAAIkBUIFBUFHAAHYBUHXAABkAAIkAAGiAACCBUOjBUNbAAC2AAGUAAByBUTjBUSbAAC2AAFCAABaBVKbBUXjAAC2BVJhBVIPBVBDBUcBAAIMBUeXAABgBVAVBUxLBUoJBUjFAAIQBUlTAAAaBUnHAAB-AAAkBUqNAAIOBUsHAAB-BUwFBUvTAAIKAAAoAAAGBU7JBU6NBU1FAADWBU3HAAB-BU5TAAHkAAAkAAF-BU_TBU-FAAIKAACOAADEAABUBVHBBVEXAABgBVGHAAHWAAA-AAEsAAEKAABSBVghBVfPBVWBBVVjBVQHAAHWBVSDAAByBVUXAABgAAA-AACCBVeDBVdjBVaXAABgBVcHAAHYAABCAACCAABoAAAqAABSBfjVBaoPBV5lBVmXAABiBVwHBVpBAAE8BVrZAAEeBVvDBVubAAB-AAEiAAIUBV4DBV1BBV0bAAFOAAEiBV3ZAAEeAABEAAA-BYRLBW2XBV9ZAABkBWZBBWAHAADkBWIDBWDbAAFIBWHjBWGhAAByAABSAACCBWYjBWRFBWMJAABeBWONAAAwBWQTAABAAAAKBWTNAAAwBWXJBWWTAAAaAAAMAAAGAAHYBWjDBWiHBWdbAAB-BWhjBWghAAE4AABSAACCAABEBW1bBW0HBWtFBWoJAADwBWqNAAAwBWsTAAAkAAGeBWvNAAAwBWzJBWyTAAAaAAAMAAGcAABEAABoBYQbBXnDBXQZBW7HAAB-BXFFBW-JAAE6BXABAABoBXEjBXDhAABwAAHWAAFWBXHBAABoBXPhBXKNAAD6BXOJBXNTAAAaAAAkAAAGAAHWBXSHAAB-BXmBBXdFBXWJAABeBXYTAABABXcjBXbhAAByAABSAAFWBXlTBXgJAAAaBXkhBXjjAAByAAFWAABSAAAkAABEBYPHBX-ZBX1FBXsJAADyBXuBAACIBX0jBXxNAAD6BXzTAAC8AAAoAAFWBX3NAAD6BX9jBX8JBX7TAAAaAAAMAAD4AAFWBYOBBYHFBYCJAABeBYENAAEABYGTAABAAAAoBYJNAAEABYNJBYMTAAAaAAAMAAD4AAIUAAA-AAEiBZfJBZeNBY7XBYWZAABkBYoBBYZHAADkBYhbBYcDAAFIBYeFAABGBYgTAAAoAAAMBYnjBYmDBYlhAAByAABSAABKAACCBYybBYxHBYsDAAB-BYuFAAAGBYwTAAAoAAAMAABEBY6jBY5hBY4DBY3HAAE4AABEAABoAABSAACCBZdbBZODBY_HAAB-BZHBBZCZAABoBZEFAADWBZGTAAGOAAAkBZNZBZKFAADWBZMTAADAAAAkAABEBZcHBZVZBZSFAAAGBZUTAADAAAAMBZbBBZYFAAAGBZaTAAASAAAMAAIUAAA-AAEiAAAEBaPFBZ4TBZpXBZkHAAAkBZmBAABABZoZAABkAABEBZ3bBZwZBZtHAAC8BZvDAAEmAAA-BZyBAABABZ2DBZ1HAAB-AABEAAIUAAEiBaOXBaNjBaEHBZ9ZAABkBZ_BAADkBaDDBaCbAAB-AAA4AAGSBaMDBaHZAABkBaLBBaKbAAFIAAA4AABEAABcAADEAAAiBadDBacHBaTbAAB-BabjBaaXBaXBAADkBaZhAAE4AACKAAEiAACCAAAgBanjBamXBalHBaiBAADkBakZAABkAACOAAAgAAC-AADMBe-XBarlAABiBcbJBb0bBa_HBa2NBaxFAAAGBazDAAB-Ba1TAAAoAAAMBa-LBa5DAAB-Ba7FAADwBa9TAAAaAAAMAAAEBbhDBbQBBbDZAABoBbJNBbIhBbHjAAByAAEKAABSBbPLBbOhBbNjAAByAAEKAABSAAAEBbYNBbXhBbWZBbVjAABwAAHQAABEAAHWBbgLBbfhBbeZBbdjAABwAAHQAABEAAHWAAAEBbzBBbyZBbpNBbmTAAAoBboFAACqAAAMBbxLBbsTAAAaBbwhBbvjAABwAAHYAAIiAAAEAAIgAAAIBcajBcZZBcYhBcJDBb-FBb7NAAFaBb9LAAI0AAAEBcABAAByBcELBcDTAAAaAABABcINBcHTAAAoAABAAAAEBcRNBcMTAAAoBcQFBcPHAAAGAABKAAAMBcXLBcWHBcVBAACIAAAIAABKAAAEAAFCAAAqAACCBdvLBdajBdFDBc4ZBcrhBciBAAByBckHAACABcmNAAAwBcqFBcpTAAFYAAASAAAGBcvBBcubAABoAAFCBcxNAAAwBc3FBc2HBc1TAAAkAAHkAAHWAAHyBdEhBc7BAAByBc9NAAAwBdDHBdCFBdBTAAAkAAIcAAGcAABEAABSBdRZBdQBBdJHAACIBdLNAAAwBdPFBdOTAACsAAAKAAAGAAAIBdTNAAAwBdZFBdYHBdXTAAAkAAIcAAIgAAIYBdkDBdjbBdiZBdfBAABoBdhHAAB-AAHQAAEKAACCBdmNAAAwBduFBdtHBdsZBdrBAACIAAAIAAEKAAHYAAGGBelTBeGFBdzHAAAkBd9ZBd2BAACsBd8hBd7jBd6DAAFYAAAIAAHQAAHWBeFDBeEjBeDhBeCBAAByAABEAABSAAEKAAIgBeaDBeRBBeQHBeLbAAB-BePjBeOZAACIAAAqAACCAAAgBeZjBeYhBeXHBeWZAACAAACOAAAgAACKAAG4BekjBejhBeiZBehHBegbAABwAAC4AAAgAAEYAAGyAADMBexDBewjBevhBeuZBerHAACABetBAAByAAAWAAA0AACMAADEBe9FBe8jBe7hBe6ZBe5HBe4BAACIAAAIAABcAAA0AACMAADEAAAMBfIDBfHbBfCHAAB-BfGBBfFZAABoAAAuAADkAAEiBfiHBfPJBfOZBfNBAACIAAAIAAAuBfXLBfWZBfVjBfUBAACIAAAIAAFWAAAuBfhFBfgTBffZBfehBfdBAACIAAAIAABgAAAuAAAiAAC-AAA-BgfXBgKPBf1HBf0jBfvDBfqBAADkBfshAAE4BfubAAB-AADQBfxBAADkBfzZAABkAABqAAIIBgJDBgIjBgFBBf6lAAFKBgAFBf9ZAABkBf_hAAByAABSBgETBgDbAAFIAADQAAAcBgHZAABkAABEAAIIAAAQBgejBgVDBgUhBgTZBgQHAACABgSBAAByAAAYAACuAAFQBgdHBgcZBgbhBgaBAACIAAAIAAFQAACuAAAQAAIIAAAeCSIRB2TdBrinBhhVBgmXAAAeBg8PBgpjAAIIBgzDBgsHAAAQBguZAACuBgwhAAFQBgyBAAAIAACIBg1hAAFQBg3ZAACuBg7HBg6BAAAYAAByAACABhSHBg_DAAAQBhBjAAIIBhFBBhEZAABEAABkBhRlBhMFBhJTAAAcBhLbAADQAAFIBhQZBhPhAABSAAByAABkAAFKBhUjAAIIBhaDBhZBBhYZAABqAABkAADkBhgBBhfhBhebAADQAAB-AAE4AADkBmdPBiIXBh_DBhmHAAA-Bh6JBhzLBhqFAAC-BhsTAAAiBhuZAAAuBhwhAABgBhyBAAAIAACIBh1ZAAAuBh3jAAFWBh5BAAAIAACIBh8ZAAAuBh-BAAAIAACIBiBbAAEiBiHHBiEBAADkBiGZAAAuAABoAAB-BmclBktJBjaLBilTBiaDBiPFAAAMBiRjAADEBiThAACMBiVZAAA0BiXHAABcBiZBAAAIAACIBicjAADEBiehAACMBigZAAA0BikHBijBAAAWAAByAACABjFFBiyDBipjAADMBirhAAGyBitZAAEYBivHAAAgBixbAAC4AABwBi8BBi1jAAG4Bi3hAACKBi5HAAAgBi7ZAACOAACABi-HAAAgBjEbBjBjAACCBjDZAAAqAACIAAB-BjZHBjQZBjJDAAIgBjLjAAEKBjNhAABSBjPBAABEAAByBjYBBjThAAHWBjVjAAHQBjXDAAAIAAFYAACsAAAkBjwjBjnDBjmNBjfFAAGGBjhHAAHYBjjZAAEKBjlBAAAIAACIAAAwBjpbAACCBjrZAAEKBjvBBjuHAAHQAAB-AABoBkGDBj7ZBj6NBj1FAAIYBj3HAAIgBj5TAAIcAAAkAAAwBj9BAAAIBkFHBkENBkBFAAAGBkDTAAAKAACsAAAwAACIBkUZBkJhAABSBkTBBkSNBkNHAABEBkPFAAGcBkRTAAIcAAAkAAAwAAByBkihBkfBBkeNBkZFAAHyBkbHAAHWBkdTAAHkAAAkAAAwBkhbAAFCAABoBksBBkrHBkqNBknFAAAGBkpTAAASAAFYAAAwAACAAAByBlVbBkwjAACCBkyZAAAqBk0hAAFCBlEDBk9NBk4LAAAEBk6HAABKBk8BAAAIAACIBlDTBlAFAAAMBlCHAABKAAAGAAAoBlQFBlPBBlMLBlJNAAAEBlLTAABAAAAoBlOTAABAAAAaAAByBlUNBlTLAAAEAAI0AAFaBmLHBlqDBlZBAAAIBlbZAAIgBllNBleLAAAEBlkTBlhhAAIiBljjAAHYAABwAAAaBlpTBloFAAAMAACqAAAoBl8BBl1NBluLAAAEBlwhAAHWBlyZAABEBl0jAAHQAABwBl3hAAHWBl5ZAABEBl7jAAHQAABwBmKZBmFNBmALAAAEBmChAABSBmEjAAEKAAByBmHhAABSBmJjAAEKAAByAABoBmVNBmOLAAAEBmUDBmTFBmSTAAAMAAAaAADwAAB-BmbFBmaDBmZTAAAMAAAoAAB-AAAGAABiBrNlBo2LBnpJBm6FBmtDBmkjAADMBmmXAAC-BmoHAAAgBmsBBmrZAACOAABkAADkBmvHAAAgBm5bBmyjAACCBm0XAAEiBm4BBm3hAACKAAE4AADkAAB-BnSTBm9XAAAiBm_jAADEBnJHBnCDAABcBnIZBnFBAABEBnHbAAA4AAFIAABkBnRZBnQBBnNDAAGSBnPbAAA4AAB-AADkAABkBniXBnVbAAEiBndZBncBBnZDAAIUBnbHAABEAAB-AABABnhHBngDAAA-AAEmAAC8BnoHBnnBBnmZAABEAABkAABAAAAkBnrNAAAEBoPXBnubAAEiBn-DBnxHAAA-Bn5ZBn0BAAIUBn4FBn3TAAAMAAASAAAGBn9FBn8TAAAMAADAAAAGBoOHBoHBBoCZAABEBoGFBoFTAAAkAADAAADWBoNZBoMFBoLTAAAkAAGOAADWAABoAAB-Bo1ZBokBBobbBoUjAACCBoWhAABSBoYDAABoBoaHAABEAAE4BodHAABEBojDBoiFBohTAAAMAAAoAAAGAAB-Bo0HBotbBoojAACCBoqDAABKBoshAABSAAByBozDBoyFBoxTAAAMAAAoAABGAAFIAADkAABkBqSXBo5bAAEiBpjDBo8HAAA-BpOZBo_BAAIUBpHFBpGNBpDJAAD4BpFTAAAMAAAaAAEABpNJBpMNBpLTAAAoAABAAAEAAABeBpYFBpXNBpSjAAFWBpUJAAD4BpWTAAAMAAAaAAD6BpiJBphBBpcjAAFWBpgNBpfTAAAoAAC8AAD6AACIAADyBp7ZBp6HBpnBAABEBpxFBpqTAAAkBpwJBpthAABSBpvjAAFWAAByAAAaBp5JBp4TBp1jAAFWBp3hAABSAAByAABAAABeAAB-BqRHBqIFBqHBBqAhAAHWBqGNBqDJAAAGBqFTAAAkAAAaAAD6AABoBqQJBqPBBqMjAAFWBqOhAAHWAABwAABoAAE6AAB-BrMZBqxBBqoDBqXbAABoBqZHAABEBqhFBqgNBqdJAAGcBqfTAAAMAAAaAAAwBqnJBqmNBqlTAAGeAAAkAAAwAADwBqqHAABEBqwbBqtjAACCBqvhAABSAAE4AAB-BrLHBrEDBq1jAAHYBq9FBq8NBq5JAAAGBq7TAAAMAAAaAAAwBrDJBrCNBrBTAAAKAABAAAAwAABeBrKbBrHjAACCBrJhAABSAAByAAFIAADkAABkBrhXBrYHBrRDAAA-BrVBBrUZAABEAAEeBrXbAAEiAAFOBrgBBrfZBrcDAAIUBrebAAEiAAB-AAEeAAE8AABiBtilBsxZBr8bBrnhAABSBrpPAAAqBrzBBrsDAABoBrujAACCBryXBrxHAABCAAHYAABgBr1jAACCBr7HBr6DBr5XAAA-AABgAAByAAHWBswjBr_hAABSBsBPAAEKBsJDBsEBAAEsBsIXBsHHAAA-AAHWAABgBsvBBsuXBsNVAABUBsdLBsUJBsRTAADEBsTFAACOAAIKBsWNAAF-BscFBsbHBsaTAAAkAAHkAAB-AADWBsnJBsmNBslHBsiFAAAGBskTAAAoAAIKAAB-AAIOBstFBssTBsrHAAAkAAB-AAAaAAIQAABgAAIMAAC2BthhBs4PBs1jAABaBs3bAAFCAAC2BtWBBs_DBs8jAAByBs-bAAGUAAC2BtPbBtCjAACCBtKTBtFFAAGiBtJHBtIXAAIkAABkAAHYBtOHBtNXAAIkAABkAAHYBtVHBtUjBtTXAAFGAABkAAC2AAB-BtgHBtbDBtaXAAA-AABkBtfbBtejAACCAAEgAABoAACIAACyBxIPBvHDBtmBAAAIBu-hBuVVBtqZAACuBt-LBt9HBtuNAABmBt4FBtxJAABsBtzjAABaBt1TAAAMBt3XAAA-AAAoBt6jAABaBt8bAADQAAC2AACIBuUNBuBjAABaBuLJBuKHBuFFAAAGBuHTAAAKBuJXAAA-AACsAACIBuTFBuOTAAAMBuSXBuRHAAA-AACIAAB4AAESAAB6Bu9XBuYHAAA-BusNBujFBucJAAD4BuiZBufbAAAqBuhjAABaAAC2AACIBurZBumLAACGBuqJBupTAAAoAAI-AAEyAACIBu8LBu1TBuwFAAAMBu0ZBuzJAAA0AAAGAACIBu7JBu6ZBu5FAAEYAAI-AACIAADSAAB6AABiBvGHBvBXAAA-BvFVBvEZAACuAACyAABiAABuBwJjBvKhAABaBvmBBvlZBvOVAACuBvkXBvVNBvSHAADkBvUbAAAqAAB-BvjLBvcJBvZHAADkBvbbAAAqAAB-BviTBvfFAABABvhHAADkAAAGAADSAAB6AABiAACyBwIHBwHZBvqVAACuBwGXBv5NBvuLAACGBv0FBvxJAAAGBvzTAAAkAAAaBv4JBv3TAAAoAACoAACKBwBJBwALBv9TAAA0Bv_FAADgAACoAAB6BwFFBwETAAAkAADSAAECAABiAACyAABuBxHHBwgZBwdXBwOBAADkBwSNBwRbAAAqAAC2BwYJBwXLBwWbAAAqAAC2AAB6BwcFBwbbAAAqAAC2AAEGBwfVAACuAABiBxGBBwjXAADkBwzFBwyVBwrLBwoJAABeBwqbAADQAAC2BwxNBwuJAAAGBwwTAABAAAB4AAB6AABiBw9JBw8TBw7VBw4LAAAaBw6NAAASAAB6AABiAAFiBxFNBxETBxDVBxCbAADQAAC2AABiAAFiAAEGAAEgAABWB1yXBzHHBx4NBxNDAAA-BxZbBxQVAADQBxYZBxTBAABCBxXhBxWjAABwAAFMAABYAAEeBxjBBxijBxdhAAFGBxhVBxgZAADmAACyAABYAAC2Bx3VBx2ZBxtFBxoJAAAGBxshBxrjAAI6AAC2AAIMBx1hBxwLAAAwBx0JBxzTAAAoAABAAAHAAAIMAABoAAFOBzGLByfJByIVBx9FAADwBx_TAAAaByHBByCZAADmByEDAAA-ByGbAADQAAEmAABAByeZByTBByMbAABCByOTAADoByShByRjAAFGAAC2AABYByVDAAA-BydbByYTAAA4BychBybjAABwAAFMAABYAAFOAAEeBy1TByiFAAAkBykDAAA-By0jBythByqZBypbAABwAADWBysBAAFGAACqByzBByyZByxVAADmAABYAACyAAECAAEGBzFhBzEVBy5DAAA-By9jBy8ZAAI6AADABzDFBzCBBzBZAADmAADAAAGwAAEGAADSAAGqAAB6B1BBB0QDBzpVBzaLBzNZAABqBzTJBzQFAABsBzSTAAAaAAC8BzVNAAAwBzZTBzYFAAAMAAAGAADABzoNBzdZAABqBzjTBzgFAAAMBziJAAAoAAEyBznJBzmFAAD4AAC8AAEQAAB6B0PZBz8TBztFAAAMBz3LBzwbAABoBzyJAAGSBz2hBz1jAAByAAC2AABYBz7NBz6JAAAoAAEyAAB6B0INB0HFB0AJAAD4B0CbAABoB0GhB0FjAAByAAC2AABYAAI-B0OJB0NLB0MFAACOAAI-AAB6AADSAAEeB1AjB0bNB0abB0VVAADQB0ZZB0YhAABwAABYAAEeAAB-B0_LB0oTB0nbB0gVAADQB0mZB0jFAAG6B0lJAAA4AAAGAAEeAAB-B04JB0xZB0sFAACOB0whB0vVAAI6AAI-AAHeB03VB02FB01bAADQAAB-AAC8AAEeB0-VB09hB08ZAAI6AADAAAGqAADSAAB6AABWB1xhB1wVB1XLB1GbAADQB1WDB1PFB1KJAABsB1MNAAAwB1OTAAAMAAASB1VTB1SJAAAaB1UNAAAwAAAGAABAAAB-B1lJB1kNB1fDB1cFAAD4B1eTAAAoAABAB1jjB1iZAAI6AACIAABWAAB6B1vFB1uTB1pDAAAMB1tjB1sZAAI6AACIAABWAAHEAAEyAAE8AABuB2ShB2RVB2QZB13jAAI6B2NDB18LB17bAADQAAC2B1-BAABqB2IJB2HNB2GHB2DFAAAGB2FTAAAKAABAAADkAAB6B2MFB2LTAAAMAAB4AAB2B2PbAADQAAC2AABkAABiAABgCHtXB94HB4rnB3klB2ZVAAEOB2jPB2chAABgB2eDAAA-B2gBAADkB2ijAAFWAAByB3FJB2yNB2nFAAAGB2pTAAAoB2rjAAFWB2vhB2uBAAHWAABAB2xDAAA-AAHsB3ELB21FAAEyB23jAAFWB2_hB2-ZB27BAAHWB29TAAFyAABAAACuB3BDAAA-B3DTAAFyAAHsAAACB3XLB3INAAD8B3WTB3LFAAAkB3VBB3OjAAFWB3UZB3RbAABCB3TDAAA-AADWAACuAAF4AADOB3jTB3aFAAAkB3iBB3dDAAA-B3hZB3gbAABCAAC4AACuAABeAAAaB3uPB3nBAADkB3pDAAA-B3rhAABgB3tjAAFWAAByB3wjAAFWB3yDAAA-B4YZB33BB32bAABCAACCB4HJB4GVB3_LB38FAADwB3-TAAAaAABAB4FNB4CFAAAGB4ETAAAoAABAAAACAAFMB4RTB4KFAAAkB4QLB4PVB4ONAAAwAAEGAAFMAADMB4XLB4WNB4VVAAAwAAFMAAGwAAGuB4qVB4fJB4ehB4dBAAHWAAEsAABSB4lLB4kBB4jhAAHWAABSAAEsB4pFB4oTAAAkAAA0AADMAACuB63NB4uDAAA-B58jB5RhB4yBAAFGB40PAABaB4-LB43VAAAwB49ZB46lAAF-B48bAABwAAFOAACuB5EJB5BFAAAGB5DTAAAoAABAB5MZB5HbAABwB5LFB5KTAAAkAAGsAAC4B5QFB5PTAAAkAAA0AACOB57ZB5oBB5VPAADkB5nVB5YLAAAwB5gJB5bFAAAGB5dTAAAoB5fbAABCAAIKB5mTB5jFAAAkB5lbAABCAAC4AAHmAAFQB56bB5rPAAAqB55VB5uLAAAwB50JB5xFAAAGB5zTAAAoAABAB54FB53TAAAkAAHmAAGYAAFQAAIMAACyB62bB6dZB6ABAABCB6chB6JLB6ElAAGAB6GVAAAwB6IPAAAqAAFMB6RJB6MFAAAGB6OPAAAqB6QTAAAoAABAB6bFB6UPAAAqB6WTAAAkB6aVB6ZlAAGKAAGuAAAaAAGaAAByB61BB6gPAADkB60hB6rFB6qVB6lJAAAGB6nLAAAwB6pTAAAkAAA0AACuB6zTB6yVB6vJAAAoB6xLAAAwAAGaAACuAAEkAACyAAEgAACWB93LB8sJB8FjB7ahB69PAABaB7LFB7AlAAIqB7CVAADwB7KZB7FBAAFGB7HDAAA-B7JbAABwAAFOAACuB7NBAAFGB7ZTB7QVAAAaB7YZB7TbAABwB7VDAAA-B7XlAADEAAFOAACuAABAB7qlB7dFAAIqB7nPB7gBAADkB7mZB7jbAAAqB7lDAAA-AAIMAACyB7pVAABUAAFQB8EZB7tDAAA-B75BB7wPAADkB74VB7zFAADwB71TAAAaB73bAABCAAGmAABYB8DbB78PAAAqB8CVB7_FAADwB8BTAAAaAABAAABYAAGUAABSB8rbB8eZB8JDAAA-B8LBAABCB8dhB8UlB8PFAAIoB8RPAAAqB8TTAAImAABAB8WPAAAqB8cVB8ZFAADwB8bTAAAaAABAAAFMAAByB8gDAAA-B8qBB8jPAADkB8pVB8mFAADwB8oTAAAaAAEkAACuAAEgAACWB8uDAAA-B9ajB9FhB8yPAABaB88TB81FAAAkB87bB84ZAABwB86BAAFGAACqAADWB9EVB9DZB9AbAABwB9CBAAFGAAFoAADAAAAUB9PTB9IFAAAkB9OBB9NbB9MZAABCAACyAADWAAHyB9ZPB9YVB9TBAADkB9XZB9WbAAAqAAIMAACyAAAUAAHkB92bB9rZB9qFB9fTAAAkB9pVB9iPAAAqB9ohB9lBAABCB9nlAAGKAAGwAAHkAAAUAAHOB91FB9uTAAAkB90PB9zVB9yBAADkAAEgAAAUAADAAAHOAACWAAACCB6nCANlB_KNB99LAAD8B-nJB-AjAAFWB-ODB-DFAAD4B-FVAAEOB-JPB-ITAAAoAAF0B-NZB-MTAAAoAAF0AACuB-ahB-ZbB-SZAAGMB-YBB-VPAABgB-XVAAEOAACuAAA8AABIB-mZB-lbB-eTAAAoB-gPAAAqB-kFB-jBAAHgAAByAAHsAABIAABMB-pVAAEOB-_ZB-4bB-tPAAAqB-3FB-2TB-xDAAAMB-zhAAGMB-1jAAFWAAFSAAAaAAAAB--DB-9FB-8TAAAMAAAaAAAAAABIB_JPB_IBB_DDAAAIB_FhAABgB_HjAAFWAABMAAA8AACuB_MVAAEOB_uPB_jDB_WFB_RTAAAMB_VJB_ULAAGIAAACAADOB_iJB_ZBAAAIB_hZB_chAABgB_gLB_fTAAFyAAF0AAACAAA8AAAGB_tbB_mZAAAqB_sBB_phAABgB_rjAAFWAABMAAA8AABICAMZCALLB_-JB_zTAAFyB_9FB_2DAAGIB_8bB_5hAAGMB_7jAAFWAAFSAABIAAF0CAKFCAJTCACDAAAMCAIbCAFhAAGMCAHjAAFWAAFSAABIAADOAAAGAAACAACuCAXPCAQhAABgCAWBCATDAAAICAVjAAFWAABWAABuCBTZCBQDCA5NCAqFCAdJAAD4CAjBCAgjAAFWCAibAABoAACCCApVCAmLAAAwCAoTAAAMAAG-AAE8CAwBCAtjAAFWCAvbAABoAACCCA4TCA3VCA0JAAAoCA2LAAAwAAAAAAE8AABACBBBCBALCA9jAAFWCA_bAABoAACCAAACCBPLCBOVCBJFCBGJAABsCBITAAAMAAASCBNJCBMTAAAaAABAAAAGAAE8AAACCBSjAAFWAABWCB5BCB4VCBXjAAFWCB3DCBoLCBhFCBcJAABsCBeNAAAwCBgTAAAMAADACBnTCBkJAAAaCBmNAAAwAAAGAAC8CBwTCBvNCBsFAAAMCBuJAAAoAAAAAAACCB2JCB1NCB0FAAD4AAC8AAACAAA0AABWAACuAAA8CFqDCD9BCB-PAAAICDWVCCpLCCUjCCDhAAByCCNJCCGFAABsCCITAAAaCCMZCCLlAABUAAHeAACyCCPNAAAwCCTTCCSFAAAMAAAGAAHkCCobCCXZAABoCChTCCaJAAAaCCghCCdFAAAMCCfNAAAwAAAGAACyCCjNAAAwCCnJCCmFAABsAAC8AADAAACWCDVNCDCFCC3hCCujAAByCC2bCCxJAAD4CCzTAAAMCC1ZAABoAAA0AACWCDBZCC6bAABoCDAjCC9JAAD4CC_TAAAMAAHmAACWAACyCDUJCDNjCDGhAAByCDMZCDJTAAAoCDLlAABUAAHeAACyCDTbCDQZAABoCDSTAAAoAAC8AACWAAAAAAACCDgTCDfhCDajAAByCDebCDdZAABoAACuAACWAAFQCDwJCDvFCDuhCDlNAAD4CDtLCDojAAByCDsbCDrZAABoAACuAACWAAACAAFQAAAcCD8NCD7FCD6hCD5ZCD2bAABoCD4jAAByAACWAACuAAFQAAAcAAAUCFpZCFILCErVCEqhCEVbCEElAAGKCEGPAAAqCEOFCEJJAABsCELNAAAwCENTAAAMAAASCEQNAAAwCEUJCETTAAAaAABAAAAGCEpjCEgJCEZFAABsCEblAABUCEdTAAAaCEfPAABaAABACEiNAAAwCEkPAABaCEoFCEnTAAAMAAASAAAGAACWAAHWCFHPCE0TCEvbAAAqCEzjCEyhAABaAAHWAACWCFGFCE9NCE4bAAAqCE8jCE7hAABaAAHWAACWCFFJCFEhCFBbAAAqCFDjAABaAACWAAHWAAAUAAAcAAAYCFoNCFXFCFSPCFNbAAAqCFRjCFQhAABaAAHWAACWCFUJAAD4CFWTAAAMAAAWCFnJCFaTAAAoCFmVCFlhCFgbCFfPAAAqAABACFkjCFjPAABaAABAAACWAAHWAAAcAAAAAAACAAA8CHsbCGnZCGmjCGLLCFwhAABwCGIVCFzlAABUCGHBCF-FCF3JAAFECF5PAAAqCF7NAAAwCF9TAAG6AAGqCGANAAAwCGGJCGDPAAAqCGFTAAAaAAHeAAAGAABuCGKPAAAqAAFQCGlNCGOhAABwCGkBCGXFCGSPAAAqCGUJAAHgCGWTAAG6AAHmCGjJCGgVCGbPAAAqCGdTAAAoCGflAABUAAHeCGiTAAAoAAAcAAAAAAHWAAACAAHYCHrBCHqjCHHNCHGhCG3FCGuPAABaCG2VCGxJAAHiCGzLAAAwCG1TAAG8AAA0AACuCHBVCG6LAAAwCHAJCG9PAABaCG_TAAAoAAC8AAAACHFTCHEPAABaAACuAAAcAACyCHpLCHaVCHZhCHSJCHNFAAEuCHPPAABaCHRTAAAaAAC8CHUPAABaCHYTCHXFAAG8AAAGAADAAACyCHgTCHfPCHehAABaAACyAACuCHoJCHnFCHmPCHlhAABaAACyAACuAAAcAAAUAAACAAHYAAA8AABICNnPCNmVCJvlCIgDCHzBAAAICIVnCH2HAACUCIUZCIFJCH-FCH7LAABsCH9NAAIaAAACCIETCIBLAAAaCIDNAAD0AAACAAAkCIHhAABYCIPFCIKTAAAMCIOLCINNAAD8AAAoAACSCITLCISNAAD8AAAGAAAAAAA8CIbZCIYbAAAqCIajAABUAACWCIfHCIehAABYAACyAAA8CJGbCIjZAAAqCIlhAABYCInjAABUCJFHCJEnCI3FCIsTAAI-CIyLCIvJAAEyCIxNAAD8AAAoCI2JCI1NAAAGAAACAACSCI_JCI-TCI7NAAD0CI9LAAAaAAACAAFYCJDLCJCNAAD8AAFaAAFkAACyAABMCJuHCJJjAABUCJtnCJMhAABYCJcFCJbBCJQTAABACJWLCJTJAABeCJVNAAD8AAAoCJaJCJZNAAAGAAACAACSAAByCJsZCJlNCJgLAAD8CJkJCJjTAAD0AAFmAAC4CJrJCJqLCJpTAAAaAAFmAAACAADWAABwAACWAABICLlLCKoDCJzBAAAICKfHCJ2NAABmCKKFCKBjCJ6hAABaCKAZCJ9JAABsCJ_TAAAMAAAoAABSCKJbCKEZAAAqCKGJAABsCKITAAAMAAAoAACCCKWZCKNbAAAqCKVjCKQhAABaCKUJCKTTAAAaAAIeAAECAACCCKehCKdJCKajAABaCKcTAAAaAACsAACqAABSCKnZCKmhCKjjAABaCKlbAAAqAACCAABuAAA8CLMjCLDBCKshAABaCK-HCKvNAAEACK9ZCK2FCKzJAABeCK1TAABAAAAoCK4bAAAqCK8JCK7TAAAaAAFmAADWAABSCLCbCLBZAAAqAABSAABICLFhAABaCLLHCLKZCLJbAAAqAAGUAABSAABuCLkbCLPZAAAqCLjBCLiHCLbFCLUJAABeCLahCLXNAAEACLZTAABAAAAoAABSCLdNAAEACLhJCLgTAAAaAAFiAAEGAABWAAEsAACCCNlNCMwJCMZHCMEjCLrhAABaCL5BCLuTAAASCLwnAAHQCL4ZCLzDAAAICL1FAAAGCL3bAAAqAAFmAABSCL_DCL8TAAAKCL-FAAAGAAIeCMDZCMCbAAAqAAGUAABSCMYbCMHZAAAqCMRBCMKTAAASCMQhCMNFAAAGCMPDAAAIAAFiAABSCMXDCMUFAAAGCMWTAAAKAACsAAEsAACCCMlDCMcBAAAICMkZCMjhCMgjAABaCMibAAAqAACCAABuAAA8CMvjCMubCMpZAAAqCMtBCMshAABaAABSAAA8AABIAABWCNkTCNJFCM0BAABACM2DAAAMCNEHCM_bCM6ZAAAqCM-hCM9jAABaAAEsAABSCNDjCNChAABaAAGUAACCCNIZCNHbAAAqAABIAAA8CNXDCNMBAAAICNWZCNVHCNQbAAAqCNUjCNThAABaAACKAACCAAAAAACOCNjbCNaZAAAqCNiBCNhjCNgHCNfhAABaAABSAAAAAADMAACOAAC4AAB4AAACAACYCSHZCSGVCPXlCOmDCOPnCNuHAACUCOOBCN9FCN2JCNzLAABsCN1NAAIaAAACCN4TAAAMCN8LCN7NAAD8AAAoAACSCOFLCOETCOBJAAAaCODNAAD8AAAGAAAkCONJCOIhAADaCOMNCOLTAAD0AAAkAAACAAAAAADkCOlhCOSBAADaCOYLCOVbAAGKCOXjAABUAACWCOgJCOfNCOcbAAGKCOejAABUAACWAAACCOkTCOjFAAAMAACQAAAiAABgCOybCOphAAGKCOxnCOsjAABUCOwHCOvBAAI8AAByAAE4AABgCPWHCPTnCPCTCO7JCO4NAAD0CO6LAAAaAAACCO9FAAI-CPBNCPALAAD8AAC4AADWCPSBCPLLCPGNAAD8CPKFCPJJAAEyAAAoAAFmCPRJCPQFCPPNAAAGAAACAAFmAACSAAFICPVjAABUAACWAABICQdLCPwDCPvhCPgBCPdjAAByCPfbAABoAACCCPuHCPjNAABmCPpFCPmJAABsCPoTAAAMAAAoCPtJCPsTAAAaAABAAABGAADkAACaCQIbCQHhCP0jAABwCQGBCQFHCP-FCP5JAAFECP7NAAH8CP9TAAG6AAAoCQANAAH8CQEJCQDTAAAaAAFiAAEGAABWAAFKAACaCQcjCQbHCQahCQZBCQONAAI2CQUFCQRJAAEuCQTTAAG8AAAoCQYJCQXTAAAaAAFmAADWAAFIAACaAABIAACCCRZJCRYNCRHHCRGhCQ1jCQsBCQlTAAI4CQnDAAByCQpFAAAGCQrbAABwAAFmCQyDCQvFAAAGCQxTAAAKAABACQ0bAABwAAFICRFbCQ-BCQ5FAAAGCQ7DAABoCQ9TAAH-AAFiCREDCRBFAAAGCRDTAAAKAABAAAFKAACCAACaCRRDCRQhCRPBCRMjAAByCRObAABoAACCAADkAACaCRXbCRWhCRVjAABwAABWAACaAABIAAACCSFTCRwFCRvNCReDAAAMCRmbCRlhCRiBAAG6CRkjAABwAAFKAACaCRuHCRtBCRshCRrjAAG8AACCAACaAAFIAABIAAACCSEBCSDNCSCHCR7DCR6hCR3jAAByCR5bAABoAACCAACaCSBbCSAhCR_jAABwAADMAACaAAC4AAAAAAACAAB2AAB4AACYAAAsC32XCqnPCcoVCU5nCSOdAAAeCSQlAAEOCTiHCS_NCSUhAABgCSWBAADkCSuDCSjFCSaJAAAGCSiZCSdbAAAmCSfLAAAwCShTAAAkAAA4AABSCStZCSmbAAAmCSsTCSpJAAAoCSrLAAAwAACKAAGiAABSCS4FCSxJAAAGCS3bCS0LAAAwCS2TAAAkAADCAAGUCS6LAAAwCS-JCS9TAAAoAAAMAACKCThLCTChAABgCTEBAADkCTWDCTNFCTIJAADwCTKTAAAkCTMjAAHYAAEICTVZCTQbAAAmCTUTCTTJAAAaAAECAAGiAABSCTcFCTZJAADwCTbTAAAkAAEECTgJCTfTAAAaAAAMAAECAAACCTkhAABgCU4BCUXDCUCLCTzFCTqJAABeCTyZCTtbAABoCTvNAAAwCTxTAABAAADeAABSCT5TCT2JAAAaCT4NAAAwAAAGCUBjCT8NAAAwCUAbCT_ZAABoAABSAAFqAAFeCUWNCUNJCUGFAABGCUITAAAoCUMZCULbAABoAAFqAABSCURTCUQFAABAAAAACUVbCUUZAABoAABSAAA4AAACCU3bCU2jCUpLCUiFCUdJAABeCUfNAAAwCUhTAABAAAAKCUkNAAAwCUoJCUnTAAAaAAAMAAAGCU1NCUwFCUtJAABGCUvTAABAAABQCU0JCUzTAAAoAAAMAAAAAAACAABWAABIAABuCYTHCWyNCU9BAADkCWFZCVALAAAwCVmbCVDDAAAmCVVjCVGhAABwCVOFCVJJAAAGCVLlAAB0CVNTAAAkAADCCVQlAAB0CVUJCVTTAAAoAAAMAACKCVdFCVYJAAAGCVaTAAAkCVcdAACuAAHMCVlhCVgdAACuCVkJCVjTAAAoAAAMAAGaAAByCVodAACuCWEjCV5hCVyJCVtDAAE4CVvFAAAGCVxTAAAoAAAMCV4TCV1DAAE4CV3FAAAkAAC4AAA4CV_FCV8JAAAGCV-TAAAkAAA4CWDTCWCJAAAoAAGYAAGWAACWCWxhCWejCWJLAAAwCWLDAAE4CWVFCWOJAAAGCWUbCWRdAAFUCWTTAAAkAAGSAABoCWdbCWYdAAFUCWcJCWbTAAAoAAAMAACOAABoCWgLAAAwCWqFCWpbCWkTAAAkCWmJAAAGCWolAABYAADEAAC2CWwTCWtJAAAoCWvlAABYAAESAAIGAACyCYKLCXVJCW2FAADwCW4TAAAaCW6BAADkCXOhCXJZCXCbCW_jAABwCXBDAAAmAAAMCXEdAACuCXIjCXHDAAE4AAAMAACWCXNjCXMDAAE4AAAMAAIGCXUbCXTZCXSDAAAmAAAMAACyAAH6CX9jCXYBAADkCXuhCXjZCXcbAABwCXeDAAE4CXiFCXhTAAAkAADeAADWCXtFCXmDAAE4CXsbCXpdAAFUCXrTAAAkAAGeAABoAACqCX8FCX7ZCX4bCXzDAAAmCX1lAAB0CX3TAAAkAAEECX6TAAAkAADeAACyAAHyCYJTCYAFAAAkCYIDCYFZCYEbAAAmAAC2CYHBAADkAACqAAHOAAHKCYSdCYRlCYOZAACuCYQhAABYAACyAAB6AAACCbNDCaABCZDLCYsJCYZFAABeCYbTAAAaCYjjCYehAAByCYiZCYhbAABoAAFqAACyCYrbCYmZAABoCYqhCYplAABYAAFeAACyAAC2CY6jCYvhAAByCY5ZCYybAABoCY0NAAAwCY4FCY3TAABAAADeAAAGAACyCZCbCY9NAAAwCZBTCZAFAABAAAAGAAHKAAC2CZdlCZGjAAFMCZMdCZJhAABYCZLZAACuAACyCZcbCZbNCZUFCZRJAABGCZTTAABAAAHMCZaJCZXZAABoCZZhAABYAACyAAAAAAACAACWCZ_NCZsFCZhJAABGCZjTAABACZrbCZmZAABoCZqhCZpjAAByAADEAACyAAH4CZ-JCZ3jCZwhAAByCZ2ZCZzTAAAoCZ1bAABoAAFqAACyCZ9bCZ6ZAABoCZ8TAAAoAAFeAAC2AAEyAAB6CbMZCbLhCaoLCaXbCaGlAABYCaOJCaJFAAE6CaLTAAAaCaNjAABwAAFeCaQNAAAwCaSjAABwCaWTCaVFAAEmAAAGAAEICaZdAACuCanjCagJCadFAAE2CafTAAAaAAFqCaiNAAAwCamFCalTAAHsAADeAAAGAACWCaqdAACuCbKNCa9bCa0FCavjAABwCaxJAAHaCazTAAEmAAHMCa8JCa3jAABwCa5TAAAoCa7lAABYAAFeAAAACbJjCbEJCbBFAAHcCbDTAAAoAAFqCbIFCbHTAAHsAAA4AAAAAACWAAACAAHWAACICcnbCcmjCb3ZCbSlAAB0CbkLCbVhAABwCbjBCbcJCbZFAABeCbbTAAAaAAAMCbeNAAAwCbiFCbhTAABAAAAKAAAGAABuCb2NCbnhAABwCb1BCbwFCbrJAABGCbtTAABACbvdAACuAABQCb0JCbzTAAAoAAAMAAEyAABuAAB6CclBCcMLCcLhCb8lAABYCcEFCb_JAABeCcBNAAAwCcDTAABAAAAKCcGNAAAwCcKJCcJTAAAaAAAMAAAGAACyCcYdCcPlAACCCcXNCcUFCcThAAFUAACyCcWhAAFUAACyAAB6CckNCcfJCccFAABGCceTAAAoAAAMCcjFCciTAABAAABQAAAAAAACAACIAAHYAAB-CjwHCflnCeadCdpJCdCLCcvFAAAgCcxTAAAiCczBAADkCc9lCc2NAAAECc8DCc5bAABKCc7ZAAAuAAG6AAAMCdBDCdAbAABKAAE0AAAMCdcNCdFBAADkCdTDCdIjAAHYCdKbAABKCdMTAAAoCdSlCdPZAAAuCdRFAAAGAAG6AABUCdVTAAAoCdZlCdYFAAAGAAAMCdbhAABgAADaCdobCdfDAABKCdhBAADkCdnlCdkjAACCCdmhAABgAAByAAB6AADiCeRlCdsZAAAuCeAbCdvjAACCCdxhAABgCd5LCd0NAAAECd2BAADkCd4DAABKAAByCd7BAADkCd_FCd-TAAAkAAAaAAEuCeCBAADkCeMNCeFLAAAECeLFCeKDCeJTAAAkAAAaAABoAAFECeQFCePTAAAkAADeAACqCeZbCeUDAABKCeWBAADkCeYhAABgAADaAAE0CfalCe7JCeqNCefFAAAGCehhAABgCejTAAAoCelBAADkCepDCeojAAHYAAG8AAAMCe6LCetFAAEyCevhAABgCexBAADkCe3DCe0jAAHYCe2TAAFyAAG8Ce5TAAFyAAAMAAACCfNLCe-hAABgCfANAAD8CfMTCfDFAAAkCfLDCfIZCfHbAAAmAADQCfKjAAHYAAI6AADYAADOCfZTCfQFAAAkCfYDCfTBAADkCfXZCfWbAAAmAADQAACOAABsAAAaCfkbCfdBAADkCfhDCfgjAAHYAABUCfjhAABgAADaAADQChdNCgubCgFZCfqDAAAmCfwJCftFAAAGCfvTAAAoAAAMCgALCf5jCf0lAADcCf2BAADkCf4hAABwAADaCf7BAADkCf_hCf-dAACGAAIIAAByCgEFCgDTAAAkAAAaAABsCgHBAADkCgZjCgYhCgLDAAE4CgXlCgSJCgPFAAAGCgRTAAAoAAAMCgULAACECgWdAACCAABqAAEoAACyCgtDCgkFCgjdCgeJAAAGCggLAAC0CgiTAAAkAAAaAAIICgsTCgnJAAAoCgrLCgqdAAC0AAIIAAICAAIGAAEgChcjCgxBAADkChFhCg0DAAE4ChEZCg7JCg4FAAAGCg6TAAAoAAAMCg_LCg-dAACGAADQChDFChCTAAAkAAAaAABsAABoChRFChQZChJJAAAGChLTAAAkChPLChOdAACGAADQAAAaAACyChbTChaZChVJAAAoChZLChYdAACGAADQAAIAAACyAAH6AAC2CjFjCiolCiFdChibAACCChkBAADkCh2FChthChoTAAAkChsJChrLAADuAADiAADeChvTAAAkCh1JCh0DChzLAADMAADiAAIMAADeCh8hCh5ZAABSCh7DAAE4AABoCiEJCiDTCiCZCiBLAAA0AADiAACyAAH6AAHyCinLCiaJCiPhCiKFAADuCiMDAAE4CiOTAACMAAAMCiZbCiYZCiTFAADsCiVDAAAmCiXTAADqAAAMAACyAADQCimTCidFAAAkCilDCigBAADkCikZCijbAAAmAADQAACqAADYAAAUAAACCjELCi5JCisBAADkCi4bCizZCiwDAAAmCiyhAABwAADaCi3DCi2hAAE4AACyAAEoAAE0CjDTCi8FAAAkCjCDCi_hAAE4CjBBAADkAAECAADUAADSAAB6CjvlCjudCjbZCjabCjLDAAAmCjTFCjSLCjPJAADgCjRTAAAkAAHKAAIECjZJCjYTCjXLAAA0AAIEAAAMAAHOAAC2CjdBAADkCjthCjmFCjlLCjiJAADuCjkTAAAkAAHKAAIECjsJCjrTCjqLAACMAAIEAAIGAACqAACyAAIIAABUCp-DCnjdClwlCkDZCj2nAAAuCj8bCj5hAABSCj7BAABoAAHWCkCjCj_hAABSCkBBAAEsAAHWAAC2CkphCkoBCkZJCkQLCkJnAABgCkLFAACKCkNTAACMCkPbAAGUAAFqCkSbAAGUCkYNCkVFAABGCkXTAAAoAAFqAADiCkbbAAGUCkjNCkeLAACECkiFCkhTAABAAAAaAAFsCknTCkmFAABAAAAGAADeAACIClvnClMLCk7JCkuTAAAiCk2FCkxjAADMCkzNAAAECk1BAAEwAACICk6bCk5jAACCAAFwAAFqCk9NAAAEClFjClAbAACCClEFClDTAAGEAADeAAAGClLTClKBClJFAABAAAAGAACIAAF2ClgjClPbAACCClXFClWNClTJAAGGClVTAAGEAAAaAADiClfJCleBCldNClcTAAAoAAFqAADiAACIAAFsCluNClpFCloBCllJAABGClnTAABAAAAaAACICltJClsTAAAoAAFwAAIyAAFuAACyCmenCmLJCl-NCl1TAAAoCl5FCl4bAAEcAAE0Cl9jCl8bAACWAAE0AABUCmKLCmBTAAAiCmFFCmEbAAC4AAE0CmJjCmIbAACWAAE0AABUAAB6CmTNCmOZAAAuCmSbCmRjAACWAABUAAE0CmdTCmaBCmZbCmYjAACWAABUAAE0CmchAABgAABuAADSCnKBCmzTCmybCmjFAABACmtLCmmZAABoCmoJAAGsCmshCmrjAAByAABUAACyCmxNCmwJAAAoAAEyAAB6AAE0CnBNCnAFCm_bCm4JAABGCm6ZAABoCm-jCm9hAAByAACyAABUAAE0AAI-CnJJCnILCnHbCnGFAAC4AAI-AAE0AAB6AADSCnihCnhbCnSNCnRZCnQjAABwAABUAACICngLCnbTCnaZCnXFAAEmCnZJAAA0AAAGAACICnfJCneFAAC4AAI-AADSAAB6AAE0AABuCp9bCoqZCoRFCn8NCnpJAAHaCnrTAAEmCn1jCnuhAABwCnwBAABoCn0LCnzlAADcAABuAAAaCn7LCn6lCn5nAAD8AAIIAABUAAAaCn-TAAEmCoQJCoPLCoIlCoDBAABoCoFhAAGCCoHnAAIWAAHWCoOjCoLhAABwCoNBAABoAABuAABUAAACAADOCopTCokLCoZhCoWjAABwCoYnAABgAAIICobBAABoCojlCoinCofJAAFyCohNAAD8AAAGAAHWAABuCooNConJAAAoAAAAAAACAAF0Cp8BCpTTCpAhCovFAABACo7LCo2JCozlAACMCo1jAAByAABUCo4jAAByCo6nAABgAAIICo_NCo-JAAAoAAAAAAACCpSjCpDFAABACpNLCpMlCpHJAAGuCpLNCpKnAAD8AACyAAAGAABSCpRNCpQJAAAoAAAAAAACAAI6CppnCpWhAABgCpojCphJCpgFCpbNAABGCpfLCpelAADMAABSAAACAAF0CpnNCpmLCpllAAD8AABSAAAaAADOAAI6CpxNCpwFCpvjCpuhAAByAACyAAIIAAAcCp7JCp6LCp5FCp4hCp3jAAByAAIIAACyAAAcAAACAAAUAAA8AADQCqmdCqllCqgnCqXLCqENAAAECqOJCqHTAAAiCqNFCqKBAAEwCqMZAAAuAACIAAAMCqWbCqRjAACCCqThAABgCqVZAAAuAACAAAB-CqfbCqajAACCCqchAABgCqeZAAAuAACAAAB-CqkjCqjbAACCAAB-AAHYAAB8AAAOCzDVCwIHCsHnCqsdAAAeCqulAAEOCrEJCq1FCqyNAAAGCq0LAADwAAACCq7TCq4LAAAaCq6NAAAoAAACCrDBCq-hAAHWCrCjCrBDAAHYAAAMAABaAABACrkLCrHNAAAwCrTFCrKTAAAkCrShCrRjCrOBAAHWCrQDAAHYAAAIAAEIAAGqCrdDCraBCrXhAAHWCrZjAAHYAABaCrcjAAHYAAG2CrjBCriZCrhhAAHWAAG0AAEUAAAICr-TCrnFAAAkCr1DCruBCrrhAAHWCrtjAAHYAABaCr0bCrzZCryjAAHYAAG4AACOAAHwCr9ZCr8bCr7hCr6jAABwAADMAAGyAAC4AAEYCsGbCsFZCsEhCsDjAABwAADEAACMAAA0AAA4CtfJCsgFCsLLAADwCsNNAAAGCsfdCselCsZZCsShAABSCsUBAADmCsYbCsXjAACCAABaAAGkCsdbCscjAACCAAEMAAAqAAB6AAACCs6TCsjLAAAaCslNAAAoCs5dCsyZCsxlCsqhAABSCssBAADmCswbCsvjAACCAABaAAGkAAB6Cs4bCs3lCs2jAACCAAEMAAB6AAAqAAACCtMbCtFjCtEBCtDDCtAZAABoCtChAAByAACyAAAMAABACtLZCtKBCtJDAABoAAAMAABAAAEMCtehCtdZCtcBCtRdAADmCtbjCtWLCtVDAAByAAAMCtaNCtZDAAByAAAMAAACAACWAABAAAAqAAGkCvXNCtiLAAAwCuqTCtlFAAAkCuVZCuEbCtxBCtqDAABoCtsdAADmCtwhCtvjAABwAAGaAAHqCt7hCt0jAABwCt6DCt5dCt4lAABSAAG4AAHSAAAICuDjCuCDCuBdCuAlAACCAACKAAGYAAAIAABaCuMdCuHBAADmCuLhCuKlAABSAAH2AAGkCuUjCuThCuSBCuRDAAByAAC4AAHwAAGkAACWCupjCuobCunhCugBCubDAAByCufdCuelAACCAAEaAAEYCumDCuldCuklAACCAAESAACOAAAIAACyAAAqAAEMCvObCvHZCu6hCuvjAABwCuzBCuydAADmAAHMCu5FCu4lCu3dAABSAAHMAADEAABACu-BCu9dAADmAAHmCvGFCvFjCvElCvDdAACCAAHmAACMAABaAABACvNjCvMdCvLlAACCAAEQAAA0AAEMCvWZCvVdCvUlCvThAABSAAGkAAH4AAA4AAAqCv_TCvaFAAAkCv2DCvtBCvoZCvfdAADmCvhbAABoCvnjCvmLCvlhAAByAAGkAAACAACWCvsjCvrhAAByAACyAAEMCv1bCv0jCvzZCvyhAABwAAHyAACqAAHUAAH0Cv-ZCv9jCv8bCv7hAABwAAHoAADWAAHOAAEWCwHZCwGhCwFjCwEbAABwAADeAAHKAAHkAADACyQDCxVBCxInCwNlAAEOCwPdAAAeCwvTCwgNCwbhCwUJAAAoCwWjAAByCwaZCwZbAABoAACCAAEKCwfZCwebAABoAAFCAABSCwuLCwpZCwkbAABoCwohCwnjAAByAACCAAFCCwthCwsjAAByAAEKAABSAAACCw9ZCwybAABoCw4JCw3hCw2jAAByAACCAAFCCw8LCw7NAAAwAADeAAA4CxDJCxChCxBjAAByAAEKAABSCxHLCxGNAAAwAADAAAA0CxQjCxLhAAByCxPZCxObAABoAAGkAACyCxUbCxTZAABoAAEMAAC2CyHnCxYlAAEOCxwTCxbdAAAeCxvZCxmNCxljCxgJAAAoCxkbCxjhAABwAABuAAE-AAFACxuLCxtbCxshCxrjAABwAAFAAABuAAE-AAACAAA8CyGFCyBJCx0dAAAeCyAZCx_jCx4NAAHOCx-LCx9bCx8hAABwAABuAAE-AAACAAFAAAA8CyFLCyENAAAwAAASAAHEAABACyPZCyOhCyNjCyMbAABwAAE-AAHQAAHWAACICzCZCzBbCy8lCyVnAAEOCy7jCy6BCypFCygJCybLAACgCydNAACkCyfdAACCAAACCyiTAACiCykdAACCCyoLCynNAAAwAAAKAABQCyrdAACCCyzLCyuNAAAwCyyJCyxTAAAaAAAMAAAGCy5JCy4NCy3TAAAoAAAMAAACAAAAAAAIAAHYCzAjCy_hAABwAACeAABWAAB-AACwC3jlC1QdCz7bCzIjAACCCz6hCzLZAABSCz5nCzsLCzdHCzQNAAAECzYJCzTFAAAgCzVTAAAiCzXBAAHWAABACzaBAAHWCzcDAABKAAAICzfNAAAECznJCzmBCzjFAACKCzlTAAAiAAC8AACICzrBCzqDAAGUAACwAACICzyHCzvBAAHWCzxDAABKAAAICz4NCz3BCz2DAAGUAACwAACIAAD6AAEMAABaC1PZC1MnC0jLC0MJC0FFC0CHAAAgC0EBAACOAAE-C0HTAAAiC0LBC0KHAABEAAFqAABAC0ONAAAEC0YHC0RBAABEC0XDC0WFC0VTAAAkAADeAAH0AAAIC0iTC0hDC0gBC0djAAEsC0fhAABSAABaAAE-AAB-AADeC05HC0mBAABEC0wFC0vDC0uNC0rJAAAGC0tTAAAkAAAaAADiAAAIC04JC03DC02TC01NAAAoAADiAABAAAAIAABeC1LNC1GFC1FBC0-JAAGcC1EDC1BjAAEsC1DhAABSAABaAAB-AAE-C1KJC1JTAAAoAAFqAAFsAADiC1OhAABSAAGkAAAqC2sHC2NnC1qJC1ZFC1WNAAAGC1YLAAEyAAACC1pZC1gTC1dLAAFyC1fNAAAoAAACC1oBC1jhAAHWC1nDC1mbAABoAADQAAAMAABAAACuC2MZC2LbC18DC1vBAABoC13FC1yTAAAkC12LC11NAAD8AADOAAAaC17LC16NAAD8AAF4AABeC2EFC1_TAAAkC2DLC2CNAAD8AADOAAAaC2KBC2JLC2INAAD8AADYAABsAAAIAADQAACuC2rjC2WNC2VhC2UZC2TbAABwAADQAACuAAFQC2gJC2fLC2ehC2dZC2cbAABwAADQAACuAAFQAAACC2qTC2jFAAAkC2pDC2oBC2nhAAByAAFQAAF4AADYAAAUAAIIC3iDC3bnC3aZC3ZbC3KFC2_JC24NC21jAAGGC23hAAISAABaC2-LC27hAAGCC29jAADMAABaAAACC3FTC3ChAAGQC3EjAAGEAABaC3JNC3ILAAD8AAAaAADOC3MBAABoC3YTC3TLC3QJAAFyC3SNAAD8AAAGC3XJC3WNAAAoAAACAAAAAABAAADQAACuC3hBC3gjC3fhAAByAAFQAAIIAAAYAAAOC3tHC3sZC3rbC3qjC3phAABwAABYAABUAAE0AAEeC31DC30BC3zZC3ybAABoAAE0AAEeAAE8AAB8C-KlC5PdC5ObC37jAACCC4_hC4-nC4bHC4ABAAHWC4YPC4DVAABYC4TLC4MJC4HFAAAgC4JTAACMC4LDAABKAAAMC4ONAAAEC4QDAABKC4SZAABSAAEqC4VDAABKC4XZAABSAAEqC4aDAABKAAAIC47PC4eVAABYC46DC4tJC4mLC4jTAACMC4lFAAC4AAAkC4sNC4pFAAEcC4rTAAHkAAAkAAAwC41FC4wTAAGmC40LC4zNAAAEAAAoAAAaC45NC44LAAAEAADwAAAGAAA-C49ZAABSAABkAAFWC5NZC5MnC5HHC5EDAABKC5GBAABEAAByC5LDC5KBAABoAAFGAAA-AAFWAAFgAABOC87ZC86bC85VC6mPC5zLC5WjAAB0C5gDC5ZhAABYC5bBAABoC5fHC5enAAJAAAFWAAFGC5yHC5jhAABYC5xBC5mNAAEAC5sFC5pJAABeC5rTAABAAAAoC5wJC5vTAAAaAAAMAAD4AAByAAA-C6RTC6CDC53jAAB0C6BnC56FAAEmC58HAAJAC6AJC5_NAAD0AAACAAAAAAFWC6EjAAB0C6QnC6HhAABYC6PHC6KFAAI-C6OJC6NNAAD0AAACAADIAAA-AAFWC6lJC6UjAAB0C6eDC6dnC6YHAAJAC6ahAABYC6cBAABoAAFGAAFWC6kHC6jNC6iFAAAGAAAMAAACAAA-AACSC7uBC6pDAABoC7RJC6-hC6zFC6uLAACKC6yNC6xHAAAGAAA-AAACC69HC64NC63TAAD2AAAMC68LC67TAAAaAAAMAAACAAA-C7QjC7HFC7CLAACgC7GNC7FHAAAGAAA-AAACC7PTC7KLAAAaC7ONC7NnAAD0AABgAAACAAAMAABaC7jFC7YTC7VhAACoC7XjAACiAABaC7iLC7hNC7ehC7dHAAD-AAA-C7gnAAD8AABgAAAoAACSC7tLC7sNC7rHC7ohAAD-C7qnAAD8AABgAAA-AAD4AADIC84HC8RnC7-FC73JC70NAAAGC72LAAEyAAACC75TAAI-C79LC78NAAD8AAAoAACSC8QDC8HNC8CLAAD8C8GTC8FJAAD0AACQAABAC8PJC8KjAAHYC8OTC8NLAAAaAAACAABAAABGAAAIC8hJC8ghC8bLC8aDC8XFAAGCC8ZTAAAaAABAAAAIC8fNC8ejAABwAAFWAAACAABgC8vFC8uhC8nLC8mjAABwAAFWC8tTC8sNC8rjAABwAAFWAAACAAAiAABgC83LC82NC81hC80DAAF6AAAIAABgAABGAACQAADkAACYAABOC-JPC-IVC9pBC9AhAABYC9ojC9DDAAFMC9nbC9YLC9PTC9IJAAAaC9KFAABAC9ONC9NHAAEAAAA-AAD4C9XFC9WHC9TJAABeC9VNAAEAAAAoAAA-AAAMC9iJC9hNC9gHC9dTAAASC9fFAAAGAAAMAAA-AAACC9mFC9lTAABAAACSAADIAABOAAFcC-HHC-CnC9zFC9uhAABYC9yjC9xDAAHYAAEqAAFcC-BTC98JC93hAABYC97jC96DAAHYAAEqAAFcC-ANC9_LAAD8AACOAACqAACsC-GbC-FhAABYAACyAABOAAA8AACYAAAsDA-VDA1PDA0jDAzbC-idC-RnAACWC-ThAAFUC-dBC-YLC-XZAACuAACyC-cNC-bZAACuAACyAAB6C-hHC-gZAACuAACyAABuC_iLC-5BC-qDC-nhAAByC-pZAABoAABSC-4HC-tNAAEAC-zFC-wJAABeC-yTAABAAAAoC-3JC-2TAAAaAAAMAAD4AAA-C_PZC-8hAABwC_ODC_NHC_GFC_BJAAE6C_DNAAIwC_FTAAEmAAAoC_INAAIwC_MJC_LTAAAaAAIeAAECAABuAADGC_hHC_gDC_fhC_UNAAIsC_aFC_XJAAE2C_ZTAAHsAAAoC_eJC_dTAAAaAACsAACqAABSAAEqAAA8DAMJDALNC_yBC_rDC_ohAAByC_qZAABoAABSC_xHC_uFAAAGC_wTAAASAAAMAAA-DAGHDABDC_2FAAAGC_8hC_5TAAHIC_7ZAABwAACsDAAZC__TAAIuAAIeAABSDAFZDAEhAABwAADGAAEqDAKZDAJhAABwAABuAAA8AAACDAyTDAhFDAQBAABADAYZDAXNDAUDAAEmDAWhAABwAADGAAACDAgHDAfDDAeNDAdhAAHsAABSAAACAAEqAAA8DAxNDAsBDArDDAqHDAnhAAByDApZAABoAABSAAAAAADIDAwZDAvhAABwAACKAACOAAACAAB4AABOAADKDA9ZDA8hDA7jDA6bAABwAABOAADKAACaAABkAABi"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1108
