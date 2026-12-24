module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3891

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1856, 1984, 448, 1952, 1952, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [65], [130], [132], [257], [513], [258], [136], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨30, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨387, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨792, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨645, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨50504, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296264, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787784, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2376, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14536, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨1320, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨13480, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨12291, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41032, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2390, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨12952, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨37584, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨774, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨50389, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1205, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨296149, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36949, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨12672, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨38112, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨208896, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨393256, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨300160, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨327723, ⟨[(0,6), (1,6), (1,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨41046, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328963, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨196992, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨352259, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394496, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨249928, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21168, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨217128, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨348160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨303144, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨800936, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673024, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨789040, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12317, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨801325, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (2,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50518, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789038, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12934, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨360533, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329221, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨328832, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨394371, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨25731, ⟨[(0,6), (1,6), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨788776, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨672899, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (3,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426056, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨428288, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59928, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨256128, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362624, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨417792, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨21763, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨299432, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [130]⟩⟩,
  .edge ⟨197381, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨197941, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨59910, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589909, ⟨[(0,6), (2,6), (2,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590544, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨667733, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨668368, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (1,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2261, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨51496, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296528, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541909, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542288, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22021, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨679936, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨23637, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨330837, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨235776, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24616, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨38501, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696320, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨546944, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591461, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨551168, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692227, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨630787, ⟨[(0,6), (1,6), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨655446, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656998, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42598, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨218630, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨673286, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨340022, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨393270, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨341510, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨394758, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨304646, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨53704, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43526, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396374, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨20904, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨343126, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨37320, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24630, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27734, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨395878, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨26118, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨27238, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨426070, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413699, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨13061, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨50379, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655432, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2251, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨304384, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨26851, ⟨[(0,6), (1,6), (3,7), (4,7), (0,8), (4,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨25757, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨27720, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨303920, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨198856, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1334, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨297270, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26136, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨300317, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨22752, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨299061, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨39197, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨303541, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (1,8), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨303158, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨23627, ⟨[(0,6), (1,6), (1,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨39429, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20523, ⟨[(0,6), (1,6), (1,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1195, ⟨[(0,6), (1,6), (1,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨37709, ⟨[(0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299821, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (1,8), (2,8), (0,9), (4,9)], [65]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196637, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨396360, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨197800, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨197272, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨414080, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨20918, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨53718, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658472, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352640, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨360918, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58192, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426832, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20533, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨353029, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨363013, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414469, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394032, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨55555, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39171, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362755, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327733, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨2638, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨197254, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨1582, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543016, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428550, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42336, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨631168, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨44086, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592000, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨547101, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591072, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42211, ⟨[(0,6), (1,6), (3,7), (4,7), (0,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39989, ⟨[(0,6), (2,6), (2,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨240693, ⟨[(0,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨240133, ⟨[(0,6), (2,6), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44072, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13869, ⟨[(0,6), (2,6), (1,7), (3,7), (2,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨626688, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨614429, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,9), (3,9), (0,10), (4,10)], [65]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨607749, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨352285, ⟨[(0,6), (2,6), (1,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨43139, ⟨[(0,6), (1,6), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43544, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨239744, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨238816, ⟨[(3,7), (4,7), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57813, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198189, ⟨[(0,6), (2,6), (1,7), (3,7), (2,8), (3,8), (0,10), (1,10)], [65]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199245, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨236038, ⟨[(1,6), (2,6), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330341, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨328104, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨360904, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨236598, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨408661, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨407045, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨405557, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨408165, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨14925, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨354893, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨352902, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340008, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨343112, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328368, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨426453, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393653, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨51381, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51510, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341528, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨328118, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨330827, ⟨[(0,6), (1,6), (1,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21166, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨53966, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592131, ⟨[(0,6), (1,6), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨607491, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨589899, ⟨[(0,6), (1,6), (1,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657664, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592157, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592389, ⟨[(0,6), (2,6), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590669, ⟨[(0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13494, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨360523, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36939, ⟨[(0,6), (1,6), (1,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197814, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨361293, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13621, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨354504, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨361166, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352920, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨671784, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨247976, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14677, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨328366, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨607360, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨246984, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨233544, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨607517, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨542024, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨218368, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨14550, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨328989, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨362781, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198870, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨299051, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨198997, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨606251, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨549712, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨354645, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨428568, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413725, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨416085, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨548950, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549333, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328493, ⟨[(0,6), (2,6), (1,7), (3,7), (1,8), (2,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨406656, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨657539, ⟨[(0,6), (1,6), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657926, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671798, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨428163, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329952, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨223456, ⟨[(3,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨394776, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨26976, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨394397, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨866560, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨342368, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨341248, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨428189, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨632117, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨631557, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨234848, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59549, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (0,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨631448, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨631430, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨630813, ⟨[(0,6), (2,6), (1,7), (2,7), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨304259, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (3,8), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨304664, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨799944, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨304285, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (0,8), (3,8), (1,9), (4,9)], [65]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BLqVAV1lAJ8fAAFXAADgAE5NAAeHAAJRAAAUAALLAAAGAANjAACEAAVPAAQbAAAoAAShAAB4AAUZAABEAABAAAdhAAYbAAAoAAcnAAbZAAF8AAA8AAHKAABMAAgLAAAGAEMdABtRAAkbAABSAAmjAABQABMhAApPAAB4AA7BAAsDAABKAA0FAAvJAAB0AAxTAAB2AAzZAABaAAAsAA6JAA3TAABsAA5ZAABaAAByAAAAAA9ZAABaABFTABAJAABsABEDABDFAAAwAABoAAAkABLDABKFABJJAABuAAAsAAAQAAAkABsZABPPAAA6ABdTABSJAABsABYBABVDAACSABXFAACwAAAAABcDABbFAAAwAAEwAACGABlBABgDAACSABkFABjJAAA4AAE2AAFcABrFABqDABpJAABuAAE2AACGAAAQAABAAC5PABwZAAA6ACQJABzTAABsAB_BAB2FAAAyAB-DAB5bAAB8AB7jAAB6AB9hAAB4AABAAAAwACBhAAB4ACJjACEbAACQACIDACHFAAD4AAD8AAAkACPDACOFACNbAABIAABAAACWAACGACoDACdbACUBAAB8ACWjAACQACYhAAB4ACcFACbTAADcAAAOAAEwACfhAAB4ACnjACiBAAB6ACmFAClTAADaAAAOAABoAABAAC4FACrhAAB4ACzjACubAACQACyBACxTAAAQAAAOAAAkAC3BAC2TAAAQAAAOAACGAAAAADhTAC8JAABsADMjAC_bAACQADHBADGZADDDAAD6ADFFAACwAAAAAAA8ADLDADKFAADaAAAKAAAMADghADXBADQFAAB2ADSZAABaADWDADVbAABOAAA8AAAAADfDADeFADbbAADcADdZAABaAAA8AAAKAAAMAABMAD3jADkbAACQAD2ZADtBADoDAAD6ADsFADrJAAA4AAAOAAAwAD1FADwhAABaAD0DADzJAAD4AAAOAAAMAAAQAAA8AELhAD6ZAABaAEEFAEDJAD-BAAB0AECDAEBbAABIAAA8AAAMAAAOAEKDAEJBAEIbAABOAAA8AAAQAAAwAABMAE4bAEPRAAEEAE3nAEYZAETPAABEAEVjAAC-AEXhAAF8AABMAE2PAEpDAEcBAAJAAEiFAEfTAADcAEhJAABIAAAOAEoJAElhAAB4AEnjAAC-AABYAAFIAEvJAEshAAB4AEujAAC-AABYAE1FAE0BAEzTAAAQAAAOAAEoAAAAAADoAAFgAAC6AGtRAE8bAAEEAFEPAE_jAABQAFBhAAB4AFDZAABEAABAAFGjAABQAGmHAF5hAFgBAFLLAAAeAFbdAFODAABKAFUFAFRJAAH6AFTTAAB2AACmAFWZAABaAFaJAFZTAAAOAAByAAH4AFfnAFeZAAF8AAEYAAAEAFsJAFnDAFkFAAAAAFmTAAAOAAAQAFrZAFqnAAF8AAIYAAAkAF4FAFzZAFwnAAF8AFydAABaAACyAF3DAF2TAAAwAACmAAAkAACkAGRDAF8LAAAeAGQdAGHJAGAFAAAAAGCTAAAOAGGBAGFZAACSAABAAAAQAGPTAGKFAAAwAGOBAGNZAACSAABAAACkAACmAAIiAGlnAGULAAAeAGkZAGjBAGeFAGZJAAEWAGdTAGcdAACwAAIiAACmAGiJAGhTAAAOAAFcAAH-AACGAABAAAFqAGshAGrZAGqnAAF8AAEAAAAcAAEOAIfPAIeHAHzbAGyLAABeAHWjAG1ZAABEAHJTAG4JAAIkAHADAG7BAAB6AG9FAADaAG_dAACQAAFIAHCnAAC-AHIFAHFBAAAQAHHdAACQAAAEAAAqAHRBAHMDAAB6AHQFAHPJAAIoAACmAAAwAHTnAAC-AHVdAACQAAAEAHYhAAB4AHmBAHbDAAJAAHhJAHeFAAJGAHgTAAJCAAAwAHlFAHkTAAAQAACmAAAqAHuFAHtDAHqTAADcAHsJAAAAAACmAACGAHyJAHxTAAJCAACWAAICAIXjAH2LAABCAIWdAH5ZAAA6AIHBAH8DAAB6AICFAH_TAAAQAIBJAAIoAACmAIGJAIFTAAIkAAAwAAAqAIPTAIODAILFAADaAINJAAIkAAHoAAAkAIVFAIUDAITJAAAAAACmAAAkAAD8AAImAIdnAIahAAB4AIcZAABEAABAAAHKAAAYAJ7HAJObAIpjAIkLAABCAImdAACQAIonAAC-AAAEAJNhAIsLAABeAJMnAI7BAI0FAIxJAAI-AIzTAAB2AACmAI2DAADIAI6JAI5TAAJCAAAwAAAqAJDTAI-JAAJCAJCFAJBDAADcAAAMAACkAJLFAJGZAAF8AJKJAJJDAAAAAAAMAACmAAAQAAHKAABMAJ0jAJRLAABCAJzdAJyZAJjBAJWhAABaAJYDAAD6AJeJAJbFAAIMAJdTAAIkAAAwAJiTAJhFAACwAAAqAACmAJlhAABaAJxDAJsFAJpTAADaAJrJAAAAAACmAJwJAJvTAAIkAAAQAACkAAAMAAA8AAImAJ6nAJ5ZAJ4hAAF8AABMAAA8AAHKAAAYAM0dALrbAKIZAKBPAAA6AKDjAACQAKFhAABaAKHRAABSAABMAKUnAKLXAAAaAKNjAACQAKRhAKQPAAB4AAAmAKTRAABSAAC4ALqhAKXPAAB4AKZRAABSALDHAKwDAKlFAKeTAAD0AKgJAAAAAKkXAKjNAAEKAAAuAAAmAKnBAABOAKvXAKqNAAEKAKuJAKtTAAEUAAAQAAA4AAAmALCXAKzNAAEKALBBAK6JAK3FAAGCAK5TAAEUAAAwALATAK9jAACQAK_FAAB2AADKAAAuAAAMAAAmALVBALUNALTXALIDAABOALOFALLJAAC2ALNTAAB2AAAOALSJALRTAACmAAAwAAAAAAAmAADsALpDALgFALfNALeXALbJAADwALdTAAD0AAAOAAAmAADsALoNALnXALmJALlTAACmAAAQAAAKAAAmAADsAAAMAAF8AMfnALuXAAAaAMeRALxjAABQAMRhAL0PAAB4AMIBAMFHAL4DAABKAMAFAL7TAAB2AL9NAAAWAL_JAAHyAACmAMCNAAAWAMEZAABaAAAmAMHZAABaAAAmAMONAMLHAAAWAMNZAABaAAAmAMQZAABaAAAmAMZNAMUHAAAWAMYPAMXZAAA6AABAAAGIAMdPAMcZAAA6AABAAAGIAACCAMzjAMohAMjPAAB4AMlZAABaAMnRAABQAAA8AMqRAABQAMyPAMvBAMuZAAA6AAF8AMxZAAA6AAF8AAFmAAC-AQoLAN5HAM4jAABCAM6RAAAeANsXAM9nAAAaANrbANmhANBZAAGsANTBANENAABcANGDAABGANOFANJJAAFYANLPAAB4ANNTAAB2AAAuANSJANRTAAAgAAAwAADKANVPAAB4ANlDANeTANZFAAFeANbJAAAgANdNAABcAAA4ANkFANhJAAAAANjNAABcAAAuAAAQAAAMANqPANpZAAAiAAF8AABMAACyAN4bANzZANwhAAGsANyPAAAiAABMAN3hAN2PAAB4AAAmAAC4AACCAO3XAN8NAABcAN-nAAAaAO2jAOBRAABQAOXPAOEhAAB4AOSBAONJAOIFAAA0AOKDAAB6AOMTAAAgAAAwAORbAOQZAAIWAAF8AAAoAOWbAOVZAAIWAAF8AAAoAO1ZAO0bAOnBAOcDAAAkAOiFAOfJAAGgAOhTAAGeAAAOAOmJAOlTAAAgAAAwAAAAAOzDAOuFAOrJAADWAOtTAADaAAAOAOyJAOxTAAAgAAAQAAAKAAAMAAAoAADeAAEAAPdRAPKPAO7jAABQAO9hAAB4APFbAPAZAAA8APENAPDnAAAIAAF8AABUAPJnAPINAAAIAAAoAACyAPMjAABQAPWbAPVZAPQhAAIuAPUNAPTnAAAIAAFqAAEOAAAmAPchAPbnAPaNAAAIAAAoAACyAACMAQnbAQKZAP_jAPwDAPnFAPkJAADWAPmTAADaAAAOAPpPAAIWAPrBAAAkAPvJAPuTAAAgAAAQAAAKAPyPAAIWAP-BAP5FAP2JAAGgAP4TAAGeAAAOAP9JAP8TAAAgAAAwAAAAAAAMAQFhAQENAQDnAAAIAAHKAAAYAQJNAQInAAAIAAHKAAAYAQmPAQNhAAB4AQfBAQejAQXJAQSFAAA0AQUDAAB6AQWTAAAgAAAwAQdTAQaDAAB6AQcFAAAQAAAAAAAOAAC4AQlDAQkNAQjnAAAIAAF8AAAYAAFSAAAmAACCASWXASVNAReHAQtjAAEyAQvnAAAaARdbAQ4ZAQzhAAGuAQ1PAAAcAQ3RAAAYAABMARchARLBAQ8DAAG-AREFAQ_JAAC2ARBPAAB4ARDTAAB2AABWARKJARHRAAAYARJTAACmAAAwAAIcARbDARUFARPJAAAAARRTAAFaARTPAAB4AABWARaJARXTAACmARZPAAB4AAAQAAFIAADGAAF8AACyARgnAAAaASUjARrhARkPAAB4ARmRAABQARqZARpbAABAAAC6AADoASTbASSZASDDAR4FARxBAAAkARzJAADmAR1RAABQAR3TAADaAAAOAR6PAAIWAR8BAAAkAR-RAABQASCJASBTAACmAAAQAAAKASFRAABQASRBASMFASJJAAGcASLTAAGeAAAOASQJASPTAACmAAAwAAAAAAIEAAF8AAC6AAHkAAACATeRATFPASajAABQASmbASdZAAA8ASfhAAB4ASlHASknASjNAAAWAAACAAF8AABYATEnATDHAS4TASrhAAB4ASxDASuFAAAwASwNAAAWAAACAS3BAS0FAAAQAS2JAAAOAADuAACGAS-DAS7BAAAMAS9NAAAWAAACATCFATBNAAAWAAACAACaAAC6AACyATdZATSbATJhAAIuATLjAABQATRHATQnATPNAAAWAAACAAFqAAHmATUjAABQATchATbnATaHATZNAAAWAAACAAC6AACyAACMAAAmAV0bAVDZAVCHAUHjATkPAAIWAT2JATvBAToFAABoATqhAABAATuNATtnAAEAAAFqAAACATxTAAIkAT1DAT0FAAAAAAAQAAAMAUGNAT_BAT6DAAAkAT-FAT9TAAGeAAGqAAG4AUFFAUEDAUDTAADaAAGqAAAMAAG2AAACAUlDAUWPAURTAUMFAAByAUQNAUPnAAJEAAHKAAACAUVNAUUnAAJEAAHKAAACAUkhAUZBAAAkAUfJAUcFAAAAAUeTAAG6AAAQAUjFAUiTAADYAAGqAAG2AABMAVBnAUwPAUtJAUqTAAAsAUsNAAJEAAACAUvNAAJEAAACAU6FAU5BAU0JAABoAU4TAU3hAAB2AABMAAGqAAAMAVAJAU_TAU-hAAG6AABMAAAwAAG4AAHKAACoAVzPAVyHAVdBAVajAVJhAAB4AVRJAVMFAAIoAVQNAVPnAAEAAAF8AAACAVZNAVUDAAB6AVYFAVXTAAAQAAGqAAG4AAACAVchAAB4AAC4AVxDAVghAAB4AVqFAVpjAVkJAAAAAVoNAVnTAADaAAGqAAACAAC4AVwJAVvjAVuTAAIkAAEmAAC4AAFIAAFSAACoAAAmAACCAzXLAc6dAXxXAV6NAABcAWYHAV9RAAAeAWLPAWAbAAC6AWCnAAEeAWEZAAA6AWGfAABiAWKjAWJhAAE0AAF8AAC-AWNbAAC6AWPnAAEeAWRfAABiAWXhAWWZAWVjAABYAAC-AAA8AAFmAWafAABiAWcnAAEeAXwjAXRhAWiZAWhbAABAAAAoAW0RAWxDAWsFAWnJAAEQAWpTAAAwAWrPAABMAAAuAWuBAACGAWwbAABSAAAoAWzbAABSAAAoAXQPAXDDAW4BAACGAW-FAW7JAAHYAW9TAAFcAAAOAXCJAXBTAAAgAAEsAAA4AXPBAXKFAXHJAAA0AXJTAAAQAAAOAXOJAXNTAAAgAAAwAAAAAAHWAADsAXbBAXWPAXVZAAA6AAF8AXaRAXZbAABSAAAoAAGYAXvDAXmFAXlbAXgRAABSAXkPAXjZAAA6AAF8AAGYAAAoAXuJAXpTAAAgAXtRAXsbAABSAAAoAAHQAAB0AAHIAACEAarRAX0HAAAeAYeNAX3fAAACAX5nAAAEAYDPAX8ZAAA6AX-bAABSAYCjAYBhAABMAAF8AAC-AYdhAYGbAABSAYMDAYLZAYKjAAH2AAC-AAAmAYcBAYVTAYUZAYRFAACwAYTJAAAgAAAAAAAmAYbFAYaJAYZZAAFIAAAmAAGGAADiAAGEAACOAZ0PAZHDAYiBAAAMAYyFAYlbAABSAYrjAYoJAAEQAYqTAAAwAACmAYxfAYuJAAEQAYwTAAAwAACmAAAoAY8jAY1bAABSAY3ZAAA6AY7JAY6TAAAgAAGkAABoAZGfAY_ZAAA6AZBbAABSAZFJAZETAAAgAAGkAABoAACEAZdjAZKbAABSAZMhAABMAZYBAZTFAZQJAAA0AZSTAAAQAACmAZXJAZWTAAAgAAFaAAAAAZcfAZbZAAA6AAAkAAAoAZzfAZqFAZhZAAA6AZnBAZkTAAAQAZmJAAA0AACmAZpbAABSAAAkAZynAZthAAHsAZxJAZwTAAAgAAFaAAAAAAEAAACEAaAjAZ3bAABSAZ_ZAZ6hAAH2AZ-fAZ9nAABkAAFqAAAoAAAcAaqfAaphAaUDAaFbAABSAaTZAaIBAACSAaOFAaLJAAEQAaNTAAAwAACmAaSJAaRTAAAgAAAQAACkAAAcAaoBAajFAacTAaZZAACwAabbAABSAAAcAaiJAafZAAFIAahbAABSAAAcAACmAanJAamTAAAgAAFaAAAAAAECAAEOAACEAb7PAbSHAavbAAC6Aa3jAayhAAE0Aa0nAAHkAa2ZAAA6AAIqAbRfAa6NAAACAa8ZAAA6AbCBAbBnAbAhAAHsAABAAAHKAbQhAbLFAbKDAbHJAAAAAbJTAAFeAACmAAAkAbPJAbOTAAAgAAD8AAHoAABAAACCAb6NAbVfAAACAbXnAAAEAb5jAbaZAAA6AbqBAbpbAbeDAAB8AbkFAbhJAAA0AbjTAAAQAAAOAboJAbnTAAAgAAAwAAAAAACCAb4hAb3DAbyFAbvJAAHYAbxTAAFcAAAOAb2JAb1TAAAgAAEmAAEcAAFUAAF8AACIAAAYAcrfAb-NAAACAcqHAcZnAcCbAAC6AcYZAcTDAcGBAAEoAcOFAcJjAAHkAcLJAAAAAcNTAAFeAACmAcQhAAF8AcSjAAHkAABMAcVhAAF8AcXjAAHkAABMAAA8AcphAciDAcdbAAC6AchZAcgjAABYAAHKAAA8AcojAclZAABYAcnbAAC6AAA8AAHKAAFqAAAYAc5jAc4bAcvHAAC6Ac3NAcynAAAEAc2hAc1ZAABAAAAmAACOAAAYAACCAACIAqcbAjHfAfwZAdHPAdANAAA-AdCXAAAmAdEHAAAiAdGRAAA8AAAYAdnXAdKRAACCAdMHAAF4AdaFAdTTAdQBAAEmAdSDAADiAAAMAdZJAdWBAAFyAdYDAAFoAAAMAAAOAdiBAddDAAAkAdhTAdgJAAAgAAAAAAAwAdmTAdlJAAAgAAAKAAAQAejNAeMBAd5FAdsHAAAoAduJAAA4AdwTAAC8Ad2hAdzjAABAAd1RAAFkAAAOAd4RAAFkAAAOAd7DAAAkAd9RAAFkAeFjAeAHAAAoAeEJAeDTAAAgAAAwAAAAAeLTAeKhAeJnAAF8AAHKAABMAAAwAeORAAFkAeUjAeRnAAC-AeThAABAAAFqAeihAehDAeeFAeZHAAAoAebJAABIAedTAADOAAAOAegnAAF8AAHKAAAMAABMAfHBAeuhAenjAABAAepnAAF8AetHAesRAAAeAAHKAAEAAfCHAe5JAeyFAABoAe0RAAAeAe4jAe3nAAC-AAFqAABMAfBTAe8FAAF6Ae-DAAAkAfARAAAeAAAqAACmAfGjAfFnAAC-AAFqAAEOAfnhAfYHAfLRAAAeAfXDAfSFAfPJAAAAAfRTAAFeAACmAfWJAfVTAAAgAAAQAACkAAAMAfmDAffJAfcjAABAAfenAAF8AAEAAflRAfkFAfjTAAAwAACmAACkAAAYAAECAfrjAfqnAAC-AAFqAfvHAfuRAAAeAABMAAEOAg6XAfzHAAF4Af1RAACCAgXjAgWhAf5PAAGIAgHDAgAFAf9TAADiAf_JAAFoAAAOAgCBAACGAgGJAgFTAAAgAAAQAAAKAgPTAgKJAAAgAgOBAgNFAAF2AAAAAAAMAgVFAgUBAgTJAAF0AAAOAAAMAAAwAABaAg5PAgoBAgbNAABcAgdDAAGEAgjFAggTAAAQAgiJAAA0AAAOAgnJAgmTAAAgAAAwAAAAAg4hAgrNAABcAg3DAgyFAgvTAADiAgxJAAFoAAAOAg2JAg1TAAAgAAFOAAIMAAD6AABaAAE4AhqRAhphAhGPAg_jAABMAhBNAAFkAhDHAAAeAhFnAAFmAAEAAhINAAFkAhonAhZBAhQFAhNJAAIyAhPTAAI0AACmAhSDAADIAhUHAAAeAhYJAhXTAAAgAAFaAAAAAhbHAAAeAhnDAhiFAhfJAAEQAhhTAAAwAACmAhmJAhlTAAAgAAAQAACkAAECAADAAABaAiIjAiHhAhyNAhvPAAGKAhxnAAC-AADAAiGHAh1PAAE0Ah5BAh4nAAC-AADAAiFDAiAFAh9JAAAAAh_TAAFeAACmAiEJAiDTAAAgAAAQAACkAAAMAAAYAABaAjGPAirBAicNAiNDAAFwAiVFAiQJAAA0AiSTAAAQAiUHAAAoAAAOAibTAiYJAAAgAiaHAAAoAAAAAAAwAiqHAifDAAEqAilFAiiJAAA0AikTAAAQAACmAipJAioTAAAgAAAwAAAqAAAYAi9FAi8DAi1NAiwTAADOAiyHAAAoAi0JAABIAAAOAi7HAi4TAAFeAi6JAAAAAACmAAAYAAD6AjFTAjAJAAAgAjEHAjDNAAAoAAIOAAIMAAFOAAE4Am_ZAkoHAjLPAAAiAjNRAAAeAj_jAjmBAjRhAABAAjlXAjcFAjVTAAF6AjXJAABoAjZNAABcAjbnAAE-AACeAjeNAABcAjgDAAAkAjkJAjjTAAAgAAAwAAFCAACOAj8XAjpNAABcAj7DAj0FAjtTAAFeAjvJAAAAAjxhAABAAjznAAE-AACeAj2hAABAAj6JAj5TAAAgAAAQAAB0AAAMAj-hAABAAACOAknXAkUTAkLBAkEFAAF6AkGNAABcAkIDAAAkAkKJAAAgAAD4AkTDAkOFAAFeAkQJAAAgAkSNAABcAAGyAAAMAkeDAkXBAAAkAkdFAkaJAAAAAkcNAABcAAFGAAAQAkmFAklBAkiJAABoAkkNAABcAAFGAAAMAAAwAACIAlyNAkrXAABcAlPPAkuRAAA8AlOjAkxhAABAAlBBAk6JAk1FAAA0Ak3TAAAgAk5DAAAkAAAwAk8DAAAkAlAFAk_TAAAQAAAOAAAAAlNDAlIFAlFJAAHSAlHTAAByAAAOAlMJAlLTAAAgAAFMAAH8AAFWAACIAlxhAlSjAABAAliBAlhRAlaFAlXJAAHcAlZTAAD8AAIKAlcDAAAkAlgTAlfJAAAgAAAAAAFiAACIAlwDAlvRAlqFAlnJAAEQAlpTAAAwAAIKAluJAltTAAAgAAAQAAIwAACIAAIeAACOAm-jAl1hAABAAmfRAmKBAl5PAAA8AmJXAl8DAAAkAmEFAl_JAAHcAmBTAAD8AmDnAAHKAACeAmIJAmHTAAAgAAHgAAAAAACOAmeDAmXFAmOPAAA8AmWXAmRTAAAwAmTJAAEQAmVnAAHKAACeAACOAmdJAmaPAAA8AmcTAAAgAAAQAAB0AAHUAmvBAmuPAmjDAAAkAmpFAmmJAAA0AmoTAAAQAAAOAmtJAmsTAAAgAAAwAAAAAAGYAm9DAm4FAm3PAm0TAAByAm2JAAHSAAAOAAGYAm8JAm7TAAAgAAHaAAB0AAHUAACEAqbhApYPAoDjAnEHAAE0AnGRAABMAnkXAnJNAABcAnXBAnMDAACGAnSFAnPTAAAQAnRJAAA0AAAOAnWJAnVTAAAgAAAwAAAAAnjDAneFAnbTAAFcAndJAAHYAAAOAniJAnhTAAAgAAEsAAA4AAHWAn2BAnvJAnoFAAA0AnuNAnrTAAAgAntDAACGAAAwAAAYAn1TAnyFAAAQAn0DAACGAAAAAAAOAoCDAn9FAn6JAAHYAn8TAAFcAAAOAoBJAoATAAAgAAEmAAEcAAFSAotBAoaNAoHXAABcAoZRAoQFAoLJAAA0AoNTAAAQAoPHAAAeAAIKAoSDAAAMAoYTAoVJAAAgAoXHAAAeAAAAAAFiAACIAosHAodRAAAeAorXAokFAohTAAAQAojJAAA0AAFGAomDAAEqAoqJAopTAAAgAAAwAAD4AACIAACEApDXAowNAABcApCHApBDAo6FAo1JAAAAAo3RAAAeAo5TAAFeAAFGApAJAo9RAAAeAo_TAAAgAAFOAAA4AAD6AACEApXRApWDApHHAAAeApPJApONApLTAAAgApNFAAEQAAEmAACEApVNApUFApTTAAAwAAIKAAIMAACEAAD6AACIAqaXApbNAABcAp7RApeHAAAeAp6jAptBApiDAACGApoFAplTAACWApnJAACYAAAuApsJAprTAAAgAAHCAAAAAp5DAp0FApxTAAAwApzJAAEQAAAuAp4JAp3TAAAgAAAQAAA4AAHWAACEAqZHAqYjAqLFAqETAqBBAAGOAqDDAAFeAAAMAqKJAqHBAAEwAqJDAAAAAAAMAAAuAqTBAqODAACGAqSJAqRTAAAgAAAwAAE8AqXJAqWTAAAgAAAQAAA4AAE4AADeAAAmAABaAzWjAu1hArePAqhHAAE0ArRXAqkNAABcAqmRAABMAq8JAqxFAqqBAAA0AqsDAAHYAqwZAqvfAAAmAAAoAAAkAq7fAq0ZAAAmAq2TAAAgAq6BAq5DAACGAAAwAAD8AAAoArQTArHFArABAAAQArCDAAFcArGZArFfAAAmAAAoAAAkArPDArKBAACGArOZArNfAAAmAAAoAABoAAAAAAAOArTRAABMArdNArYTArXnAAFuAADEArcfArbnAAFuAADEAACCAAAYAtwRAsTXAriHAAAeAr8FArvBArmJAACYAroTAACWAruZArrfAAC4ArtNAABcAAAoAAAsArxNAABcAr7fAr0ZAAC4Ar6DAr3TAAAwAr5JAAEQAAAsAAAkAAAoAr-NAABcAsKDAsBBAACGAsJfAsEZAAC4AsIJAsHTAAAgAAAQAABoAAAoAsSJAsNTAAAgAsRZAsQfAAC4AAAoAAByAAAAAsVHAAAeAtTZAs4fAspFAsgBAsbJAACYAsdTAACWAsfNAAI2AACmAsiNAAI2AsoDAslJAAEQAsnTAAAwAACmAAECAsrNAAI2AszDAsuBAACGAsyJAsxTAAAgAAAQAACkAs3JAs2TAAAgAAFaAAAAAtGTAs_FAs8BAACWAs-DAAAwAAGEAtBJAAAgAtFDAtEBAACGAAI4AAAAAtSJAtNDAtKFAAEQAtMBAACGAAAQAtRFAtQBAACYAAGEAACaAACKAtjTAtcBAtXFAACWAtZDAACGAtbJAAAgAAAAAtiDAtfFAAAwAthJAAAgAABoAAAkAtvJAtqDAtnFAAEQAtpBAACGAAAQAtuFAttBAACYAAAkAAByAAAsAuuXAtzNAABcAutZAuUTAuDFAt8BAt5fAAEmAt7HAAGOAAAoAuCDAt_HAAFeAuBfAAGSAAAoAAAMAuFJAAAgAuNBAuIDAACGAuMHAuLnAAE-AAIQAAAAAuTDAuSHAuRnAAE-AAISAAAKAAAMAuoJAufBAuYDAACGAueFAubHAAEwAudfAAFyAAAoAAAwAunDAumFAujHAAAAAulfAAGaAAAoAAAQAAAMAusfAurnAAF8AAIGAAFEAAA8Au0ZAuzfAuynAAF8AADEAACCAAA8Aw_XAu4NAABcAv4RAu7HAAAeAvfDAvKJAu_FAAEQAvJZAvIfAvDBAAFUAvFPAAAmAvHTAAAgAAAQAAAoAABaAvUBAvNPAAAMAvTTAvSZAvRfAAFUAAAoAABaAAHiAveFAvXTAAAwAvdPAvcZAvbfAAAmAAAoAABaAAHiAAGCAv3BAvsJAvrfAvqZAvlFAAFyAvnPAAAmAvpTAAAgAAGoAABaAAAoAv2FAv1ZAv0fAvxPAAAmAvzTAAEmAAHiAAAoAABaAAAAAABOAw-PAwdBAwMTAv9FAAAQAwFDAwAHAAEqAwEZAwDfAAAmAAAoAABaAwHJAAAgAwLfAwKZAAAmAABaAABIAwYJAwXZAwQFAAA0AwWDAwTHAAEqAwVfAAAmAAAoAAAwAABaAwcHAwbnAAE-AAIGAAAOAw9DAwyFAwnHAwiTAAFeAwkJAAAAAwmnAAE-AAIGAwtTAwsZAwrfAAAmAAAoAABaAwxfAwwZAAAmAABaAAAoAw2JAw1TAAAgAAFKAw8HAw7fAw6ZAAAmAABaAAB0AAGCAABOAAFAAydRAxCHAAAeAx6PAxhBAxSJAxHFAAA0AxJDAAAMAxLTAAAgAxRfAxQNAxPZAAA-AABaAAFaAACaAxYTAxVDAAAMAxXFAAAQAAAAAxgfAxbDAAAMAxfNAxeZAAA-AABaAACmAACKAxvFAxuDAxlJAAEQAxnTAAAwAxtfAxsNAxrZAAA-AABaAACmAACKAABOAx5JAxyTAAAgAx4fAx3NAx2ZAAA-AABaAAGmAAFMAAGCAycfAybNAyaZAyLFAyEDAyBJAAEQAyDTAAAwAAHiAyKBAyHJAAA4AyJTAAC8AAHiAABOAyVBAyQDAyPnAADGAAFqAyUJAyTTAAAgAAGoAAAAAyZJAyYTAAAgAAAQAAGCAABaAAHeAACOAzVPAy-BAyvTAyiFAAAQAyuZAytfAymNAAA-AyqDAypHAAEqAAAYAysJAAAgAAAqAACCAABaAy9fAy0NAyzZAAA-AABaAy8JAy3FAAA0Ay7DAy6HAAEqAAAYAAAwAACmAACCAzUfAzTnAzENAzDZAAA-AABaAzOFAzNDAzMHAzJJAAAAAzLTAAFeAACmAAAYAABOAzSJAzRTAAAgAAFKAAIIAADEAACCAAFAAACQA97dA5WfAzbXAABiA31nA1gNA0nHAzgRAAASAzijAAEAA0EJAzlTAABsAz1FAzuBAzpbAAAoAzrPAAAyAztZAAA4AAA8AzwDAAAAAz0PAzzhAAHsAACGAAAMAz9PAz4hAAHsAz8BAz7DAAD-AAAwAACWA0DhA0CBA0BDAAHIAAAwAAAQAABMA0WhA0HPAAHsA0PBA0KDAAHIA0OFA0NTAAGAAAFQAADWA0VFA0SbAAAoA0UZAAF8AAA8AAG0A0mPA0fBA0aDAAD-A0eFA0dTAAAQAAFQAADWA0lFA0iZAAA6A0kbAAAoAABAAAFYAABMA1LJA0qTAABsA1KjA0tbAACyA01hA0wPAAHsA0yRAABkA00ZAAF8AAA8A0_DA04RAABkA0-PA07BAACAA09FAADKAAIUAAGWA1JBA1GPA1DFAAAyA1FRAABkAAAwA1IRAABkAAGWAABGAABCA1fjA1WhA1PbAACyA1RZAAF8A1TPAAHsA1VRAABkAAA8A1YbAACyA1eZA1bPAAA6A1dRAABkAAGWAAGsAABCA26hA1rjA1kbAACyA1mRAABkA1oPAAHsA1qZAAF8AAA8A1tPAAHsA25HA2YFA17BA1yTAAGAA16JA11bAAF-A13RAAHyA15ZAAF8AAA8AACmA2NRA2ETA1_DAAAwA2BbAABSA2DZAAF8AAAkA2MJA2HDAAAAA2JZAAF8A2LbAABSAAAkAACmA2XDA2QJAAAAA2WTA2TZAAF8A2VbAAD0AAA8AACmAAAMA2sJA2hTA2cRAAAOA2ebAAEUA2gZAAF8AAA8A2rDA2qBA2lRAAHGA2nZAAF8A2pbAADIAAA8AAAQAADyA24DA23BA2wRAAHGA22TA2zZAAF8A21bAADIAAA8AACmAACkAADWAABCA3EjA29bAACyA3DPA3AZAAA6A3CRAABkAAIsAAIgA30PA3bBA3IZAAA6A3abA3LDAAB8A3TFA3SHA3PJAAEIA3RTAAAQAACmAABCA3ZJA3YHA3XTAAEUAADyAABCAADWAABAA3pFA3oHA3fZAAA6A3nbA3mDA3jTAAD0A3lJAAAAAACmAACGAABAAABCA3zTA3yJA3xHA3ubAAEUA3wZAAA6AABAAABCAAFYAAGUAAIgA5VNA4gHA35RAAASA4XPA4ETA39ZAAA6A3_bAAAoA4DhA4CjAAHuAAHKAAIqA4WjA4HhAAHuA4PBA4KDAAD-A4OFA4NJAAAyAABmAAAwA4VFA4UDA4TJAAAAAABmAAHEAAHOAAHKA4fhA4ejA4bZAABUA4dbAAAoAAA8AAHKAAFqA5URA45PA4kZAAA6A4mbAABSA4sFA4rhA4qjAABMAABCAAGsA40BA4vDAAAMA4zJA4yTAABsAABwAAAAA44JA43TAABsAABqAABoA5LTA48bAABSA5KZA5FDA5AFAAAwA5EhA5DjAAH2AABCAAFqA5JjA5IhAAH2AAFqAABCAABgA5ThA5SjA5PZAAH2A5RbAABSAABgAABCAAFqAAB-AAAIA66XA5ZnAAEeA65NA6GbA5dHAAEKA5nZA5gRAABSA5iPAAA6A5mhA5ljAABAAABCAAGWA5pRAABSA6FPA54BA5tDAAB8A5zJA5wFAACkA5yTAACmAAAwA53FA52TAAAQAAAOAAAAA6EDA5_FA58JAADwA5-TAAD0AAAOA6DJA6CTAACmAAEuAAEaAAIAAACUA64HA6JRAAAYA6RPA6MZAAA6A6QjA6PhAAEOAAF8AAC-A63hA6qBA6fTA6YFA6XZAACwAAA8A6cDA6bZAAEkAAA8A6eJAACmAAEiA6pJA6kDA6jZAAEkAAA8A6oFA6nZAAC0AAA8AAAwAAEMA6yFA6xDA6uTAAFaA6wJAAAAAAEMAAAMA62JA61TAACmAAAQAAEgAAFmAABeAAAGA8iRA7pPA6-bAABSA7oHA7DnA7CNAAH0AAAGA7VTA7MFA7HBAAAQA7JDAAAwA7LZAAA6AAAkA7OJAAAOA7UDA7RBAAAMA7TZAAA6AAEaAAEiA7nJA7eFA7ZBAAAKA7bZAAA6A7dDAAAAAAAkA7mjA7hhAABMA7lBA7kDAAAMAADiAAFMAAC-AABmAABeA8hhA7wjA7tbAABSA7vZAAH2AAAmA8gHA8HTA78DA71FAAAwA77NA74nAAH0A76bAABSAAC-AAAGA8GBA7_JAAAOA8FFA8CnAAGAA8EZAACwAAAmAADWAAIeA8TDA8SJA8PBA8MnAAHGA8OZAACSAAAmA8RFAAAAAAAQAADkA8fFA8YnA8XNAAH0AAAGA8eBA8dJA8cbAABSAAC-AABmAAIYAAFiAABCAACOA9oHA9njA9mbA8nnAACyA9NhA86JA8rZAABAA8zBA8uFAAEwA8wDAACGA8yTAAEUAAAwA81TAAEUA85DA84FAAAAAAEmAAFUA9MTA89ZAABAA9DDA9ABAACGA9CFAAD0AAEaA9LNA9KBA9JFA9IPAAAQAAAmAAESAAFUAAAGAABmA9lPA9YBA9TJA9SZAAA6AAF8A9XTA9WZAAA6AAF8AABmA9gFA9fDA9cTAAD0A9eJAAAAAABmAAFWA9kJA9jTAAEUAAFMAAFYAACOAACCAACIA96NA9xPA9wjA9vbA9unAACyAAB-AABeAABCA95hA94bA93jA92ZAABAAAAmAABCAABeAACOAAAGBIVHBFoNBBXXBAMjA_BhA-CPAAEOA-ERAAAYA-gBA-HDAACGA-TFA-KJAAEwA-MTAAGQA-SZA-PfAAHwA-RbAABAAAEMAABWA-bbA-WZAABAA-aJA-ZTAACmAAAwAAE6A-fJA-eTAACmAAAwAADuA-0ZA-jfAAHwA-zDA-sFA-nJAAAAA-pTAAFaA-rbAABAAAEMA-yTA-vJAACmA-xbAABAAAEgAAAQAAAMA-8FA-7DA-4JAAAAA-6TAAFaAABWAAAMA_AJA-_TAACmAAAQAAFIA_DRAAAYA_lbA_kZA_HPAAAcA_VDA_OFA_LJAAAAA_NTAAFaAAGwA_QBAAAkA_UJA_TTAACmAAAQAAFYA_dJA_cBA_ZFAABoA_bTAACmAAAwAAAMA_jFA_iBA_hTAAGkAAGwAAAMAAG8AABaBALPA_4BA_pDAAECA_zFA_yZA_tJAACkA_vTAAAQA_xfAAAmAAEMAABaA_3JA_2TAACmAAAwAADuBAKDBADFA_8JAAAAA_-TAAFaBACZBABfAAAmAAEMAABaBAJZBAITBAHJAACmAAFYAAFKAABaAABOAAFABBWbBAtZBAQPAAAcBASRAAAYBAgBBAVDAAAkBAbFBAYJAABoBAaTAAGkAAFQBAfJBAeTAACmAAAwAADWBAsDBAnFBAkJAAAABAmTAAFaAAFQBArJBAqTAACmAAAQAAG0AAAMBAvRAAAYBBFJBA8DBAzFAAAABA7PBA6hBA3BAAECBA5TAACmAAFOAABaAAE4BBEBBBDPBBATAACmBBCFAACkAAAwAAE4AAD6BBVPBBOBBBJDAAECBBNFBBMTAAAQAAFQAADWBBUFBBTDBBSTAAFaAAFQAAD6AAFIAAE4AACQBBvfBBabAAAoBBujBBlhBBeZAAHwBBgnAAEABBkPBBjRAABMAADEAADABBtZBBonAAEABBsRBBrPAADsAAFqAADEAABaAACQBEjjBDUhBClJBCKPBB1TAAE2BB3RAABMBCBDBB6BAACGBB8FAAAABCAbBB_ZAABAAAEmAACCBCJbBCEZAABABCIBBCHFAAEwAAAwAAFSAACCBCYBBCNFAAEwBCPDAACGBCTbBCSZAABAAAAmBCXTBCWRAAAOAACCAACaBCkZBCbbAABABCjDBCeFAAAABCiRBChTAAAOAAAQAACCAAGEAAAmBDTTBC-FBCzRBCqBAACWBCsPAABMBCyZBCvDAAAwBCxbAABAAAGEAAAmBC9bBC2ZAABABC8PBC5BAAAQBC7DAAFcAAFSAAAmAACCBDKDBDBBAACGBDJZBDEbAABABDIRBDHPAABMAAG2AACCAAEaBDSRBDRbBDOZAABABDQPAABMAAAmAADuAAESAADkBEiPBD7JBD6ZBDpbBDaTAAAsBDiBBDdFAABoBDfDAAAkBDhRAAA8AAAwBDoFBDlDAAAABDnRAAA8AAFWAAFMBD5RBDyDBDtFAAAABDvBAAAMBDxTAAAOAAFMBD4BBD1FAAAKBD3TAAAOAACaAABOAACCAABaBEhTBEQFBEHRBEGZBEBBAAAQBEDDAAAwBEFbAAA8AABOAABaBEJBAAAQBEPDBEOZBENbAAByAACCAABaAAFWBEaDBEZZBEYBBEVRAAAMBEXbAAAkAACCAAFYAABaBEgbBEfRBEeZAAA8AABaAAESAADuAADkAACOBFnbBFmRBFJJBE4PBEpZAAA8BExBBEsFAAAKBEuDAAAMBEwTAAAOAAFiBE3DBE0TAAAOBE2FAAAAAAEmAAD6BFIZBFBBBE8FAABoBE-DAAAkBFATAAAOAAFiBFHDBFEFAAAABFGTAAAOAAAQAAIeAAAmBFlTBFYZBFNPAAA8BFTBBFQDAAAkBFSFAAD8AADWBFXDBFWFAAAwAAG2AAIeBFgBBFfPBFcDAAAMBFeFAAAQAADWAAAmBFkFBFjDAAAwAAD6AAEaAADkAACIAACQBIUfBITnBGmhBGTbBFujAAC-BFwZAAF8BGOPBFzRAAFmBGBTBF6FBF3BAAAQBF5DAAI8AAD6BF8JAAI6BGABBF_DAADIAADWAAFIBGNJBGIDBGFBAADIBGHFAAAAAAFOBGMFBGLBAAI-AAD6AAAwAAFQBGSRBGRXAACCAAEYAAE4BGdXBGcjBGXRAAHKBGZPAAFqBGbZAAF8AAA8AACQBGfZAAF8BGlPBGkjBGjRAABMAAImAACQAAEYBHYbBHXZBGwXBGrRAACCBGtPAAAmBGvjAAC-AABMBHWPBHDBBG0DAAAkBG8JBG3FAABoBG5TAAAsBG7RAAA8AAAwBHCTBG_FAAAQBHBRAAA8AAAqAACmBHNJBHGTAAAsBHMFBHJDAAAABHLjAAC-AACGAAGUBHVFBHUTBHRDAAByBHTjAAC-AACGAACmAAFYAAIgAABaBISZBHvXBHujBHpDBHeBAADGBHkFBHhRAAHKBHjPAAAmAAFABHmPAAAmBHoRAAHKAAFABHrRAAHKBHtPAAAmAAFAAACQBIRPBIABBH_RBH0DAAAMBH6FBH3JAAAKBH5TAAAQAACmBH-JBH9TAAAOAAD2AADuAAImBIKFBIJDBIEJAAAABIIRBIHTAAAwAACmAAImAABOBIQJBIPTBIORAAAOAAImAAGUAAFYAAIgAABaAAAEAAACBLpbBLojBJPfBIanAAC-BJAXBIjhBIeZAABABIgPAAGIBIiRAACCAADoBIrBBIqZBInPAAAmBIpRAACCAAGWAABaBI_DBI-NBI1FBIwRAACCBI0PBIzZAAAmAABaAAGWBI9JBI4RAACCBI8PBI7TAACmAAIUAAGWAAFYAAAEAABGBJORBJHhBJEZAABABJGPAABMAADABJNNBJMZBJLPAAA8AAFqAABaAAAEAAB-BLnNBKcZBJzRBJUhAABABJWPAAA8BJyXBJlDBJeFBJbJAAAqBJdTAAAwAAGwBJgBAAAkBJkJBJjTAACmAAAQAAFYBJxBBJsFBJpJAAHoBJrTAAD8AAGwBJwJBJvTAACmAAHqAAAAAABGAACOBKbXBJ2hAABABKKDBKBJBKAPBJ7FAAH4BJ9BAAAkBJ_TAACmAAIUAAGWBKDBAAAkBKJFBKITBKHPAAByAAGWAAAOAAFYBKaBBKTJBKSPBKPFAACkBKRTAACmAAAwAAGWBKZFBKYPBKXTAAAQAAAOAAGWAAAAAABGAACoBLgXBLfhBLCPBKxBBKiDAACGBKqFBKlJAACkBKnRAABMBKpTAAAQAAAOBKsRAABMBKwJBKvTAACmAAAwAAAABLBDBK6FBK1JAAH-BK3RAABMBK5TAAFcAAAOBLAJBK9RAABMBK_TAACmAAEuAAEaAAEoBLeRBLRBBLGDAACGBLMFBLJJAAICBLLTAACWAABWBLQJBLPTAACmAAHAAAAABLdDBLYFBLVJAAAqBLXTAAAwAABWBLcJBLbTAACmAAAQAAEaAAEoAACUAABaBLmRBLlhBLkPAABMAAAmAABaAACoAAACAABCAAC6CBglBj_LBZcdBPDHBLwbAAC6BLyjAABCBOMfBL1NAAACBNBZBL-XBL5RAACoBL7hAABaBL9PAAAmAABMBMAhAABaBMePBMDRAACUBMRBBMGDAAEoBMMFBMJJAAEaBMLTAAAQAACmBMQJBMPTAABWAAAwAAAqBMdDBMYFBMVJAAAABMXTAAHAAACmBMcJBMbTAABWAACWAAICAACGBMwBBMhDAAEoBMpFBMkJAAEaBMoRBMnTAAEuAACmAABMBMvJBMuRBMtTAAAOAAFcAABMAAH-BNADBM5FBM4RBM1JAAAABM3TAAAwAACmAABMBM_JBM-RBM9TAAAOAAAQAABMAACkAACGBNrRBNEXAACoBNqhBNXDBNIBAABGBNQJBNLFAAAABNNPAAGWBNPTAAAOAAAQBNSPAAGWBNWFBNVTAAAwAACmAACkBNhJBNgBBNbFAAFYBNdTAAAOBNfPAAGWAAByAAAkBNjPAAGWBNpFBNoBBNnTAAIUAACmAAAkAAH4AABABOLhBOKPBNvXAACOBN9DBNyBAABGBN4FBN1JAAAABN3TAAHqAACmBN8JBN7TAAGwAAD8AAHoBOFFBOEBBOBJAAFYBODTAAAQAACmAAAkBOJJBOITAAGwAAAwAAAqAAA8AABABPCnBOdXBOQRAAB-BOYhBOTNAAAEBOVZAABaBOXPAAFqAAA8BOcZBObPAADAAABMAABABO7hBO0BBOhDAABGBOjNAAAEBOtFBOmJAAFYBOsRBOpPAAGWBOrTAAIUAACmAACCBOzRBOwPAAGWBOyZAABaAAAmAACCBO2ZAABaBO6PBO5RAAGWAACCAAAmBPBZBPAPBO_RAADoAACCAAGIAABAAAC-BRxNBPGfAAACBPInAAAEBQ2hBQFbBPMZAABaBPwXBPPPAAIgBPhBBPYFBPTJAAFYBPVTAAGUBPXRAAImAAAOBPaDAABOBPgJBPdRAAImBPfTAACmAAAwAAAABPjRAAImBPvDBPqFBPnJAADuBPpTAAD2AAAOBPuJBPtTAACmAAAQAAAKAAAMBPyjAACQBP4DBP3RBP2PAAFAAAAmAAHKBQEBBP_FBP-PBP9RAAFAAAHKAAAmBQDRBQCPAAFAAAAmAAHKAADGBQHZAABaBQvXBQKPAAIgBQeBBQVJBQOFAAFYBQQTAACmBQUDBQTjAACGAAC-AAByBQdTBQYFAAGUBQcDBQbjAACGAAC-AAAAAAAsBQuDBQnJBQiTAACmBQmFBQlRAAAqAAA8AAAQBQtFBQsTBQrRAAAwAAA8AAAsAABoAAAkBQ1RBQ0PBQzjAABMAAC-AAAmAACCBRKbBRBXBRAZBQ7PAAEYBQ9jAACQBQ_RAAImAABMAAF8BRDjAACQBRJRBRIPBRHZAAA8AAF8AAFqAAHKBRwjBRvZBRSPBRPRAAE4BRRXAAEYAACCBRuRBRhTBRWJAAFQBRcDBRZFAAAwBRbBAAD6AAI-BRgBBRfFAAFOAAAAAADIBRpFBRoJBRlBAAFIBRnDAADWAADIAAI6BRtBBRsDAAD6AAI8AAAQAAFmAAF8AAC-BWDXBVsfBS5jBR2bAACQBR4RAACIBSWJBR7TAADkBSJZBSCBBR_FAAEaBSBDAAD6AAAwBSEPAAAmBSIDBSHFAADWAAAQAAAMBSVPBSQBBSNDAAIeBSPFAAG2AAAwBSUDBSTFAADWAAD8AAAkAAA8BSoPBSZZAAAmBShBBScDAAIeBSgFBSfTAAAQAAAOAAAABSnFBSmDBSlTAAFiAAAOAAAkAABoBS4ZBSxBBSsDAAD6BSwTBSvFAAEmAAAAAAAOBS3FBS2DBS1TAAFiAAAOAAAMAAAKAAA8BUJhBS8PAACOBTkJBS_TAADkBTRFBTIDBTDbAADuBTFRAAESBTHZAABaAAA8BTKZAABaBTMBAAFYBTQRBTPbAACCAAAkAAAMBTbRBTaBBTVDAAFWBTXZAABaBTZbAACCAAByAAAQBTdZAABaBTjBBTiDBThbAABOAAA8AAAwAAAQBTmZAABaBT4bBTpRAACCBTxDBTsBAABOBTwFBTvTAACaAAAOAAAKBT3FBT2BBT1TAAFMAAAOAAAMAAAABUITBUBBBT8FAAFMBUADBT_RAAFWAAA8AAAABUHFBUGDBUFRAAAwAAA8AAAkAABoAAAsBU5JBUMTAADkBUiFBUXDBUQRAAESBUSbAADuBUWZBUVPAAAmAABMAABABUhBBUaZAAEaBUgbBUdRAACCBUfPAAG2AABMAABAAACGBUuRBUlbAACCBUtZBUoPAAAmBUsBBUrDAAFSAAFcAAAQAABABU4BBU3PBUyZAAAmBU2DBU1bAAGEAABAAAAwAABMAACWBVVPBVIBBU9ZAAAmBVHbBVADAAGEBVGFBVDRAACCBVFTAAAQAAAOAAAAAABABVUFBVTDBVQbBVNTAACaBVPRAACCAAAOBVSZAAAmAABAAACGAAEwBVrTBVqRBVhDBVabAACCBVgZBVdBAAFSBVfFAAAwAAEwAABABVpBBVoFBVlbAACCBVnZAAEmAABAAAAAAACGAABMAAE2BWCbBVvjAACQBV5hBVyZAABaBV4nBV1RAADEBV3PAAFqAADsAAEABWBZBWAnBV9PAADABV_RAADEAABMAAEAAAHwAAAoBXPjBWGbAACQBWwZBWvRBWaJBWLPAAE4BWTBBWOFAAFIBWQDAAD6BWSTAAFQAAFaBWZDBWWFAADWBWYTAAFQAAAQAAECBWkDBWdBAAD6BWfPAAE4BWjTBWiFAAAwAACkAACmBWuFBWnPAAE4BWphAABaBWtBBWsTAAFOAACmAAECAAAAAAAYBXOPBXNRBXABBW1DAAAMBW7FBW4JAAG0BW6TAAAQAACmBW_JBW-TAAFQAAFaAAAABXMDBXHFBXEJAADWBXGTAAAwAACmBXLJBXKTAAFQAAGkAABoAAAkAAAYAAAcBYbhBYaRBX5bBXUPAAFABXoBBXXDAABOBXfFBXaZAABaBXcTAAFKBXeJAAFYAACmBXnJBXmTBXjZAABaBXlfAAEMAAAmAAFaAAAABX4DBXvFBXsJAADuBXuTAAAwAACmBXxZAABaBX3JBX2TBX1fAAEMAAAmAAAQAACkAAECBX7ZAABaBYZPBYMDBYFJBYAFAAG8BYCBAAAMBYETAAGwAAGkBYHBAAAMBYLFBYKTAAAwAACmAABoBYUFBYTBBYQJAAFYBYSTAAAQAACmAAAkBYYJBYXTAAGwAAFaAAAAAAAcAAAYBZbPBZaRBY_BBYsZBYlFBYiJAAFIBYkTAAAQAACmBYnDAAAMBYrJBYqTAABWAAFaAAAABY-fBYvDAAAMBY3FBYyTAAAQBY2JBY1bAAEgAABAAACmBY9JBY8TBY7bAAEMAABAAAFaAAAAAAHwBZZDBZOFBZHbBZEJAADuBZGTAAAwAACmBZNZBZKJAAE6BZMTAAAwAACmAABABZYJBZXTBZSZAABWBZWfBZVbAAEMAABAAAHwAAGQAAEwAACGAAAYAAEOBeCfBcfXBa4RBZzHBZiNAAAGBZsPBZlhAACOBZnbAABeBZpjAABCBZrZAAAmAABABZujAABCBZwbAABeBZynAAB-AACyBZ1jAACIBZ3bAACCBa3nBaShBZ7PAACOBaJBBaCFBZ_JAAFYBaBTAAFMAAEUBaEDAAFWBaITBaHJAABmAAAAAAD0BaPJBaMTAABmBaOZAAF8AAA6BaRZAAF8AAA6BamJBaVTAABmBalZBagDBaZNAAAGBabBAAFUBadFAAESBafPAAAmAAAQBakBBajFAAEaAAD0AACGAABABa2ZBavBBauTBarDAAFUBatFAAEmAAAAAAEUBa1FBa0DBazTAAAwAAEUAACGAAEwAABAAACyBbyPBa7hAACOBbtjBa-HAABCBbYTBbNDBbCFAAFiBbKnBbFBAAIYBbHJAABmBbJbAAC-AABSBbMNAAAGAAH0BbPJAADkBbTBBbSFAAAQAAAABbXnBbWZAAAmAACSAAHGBbkDBbbBAAIeBbjJBbeFAADWBbinBbhZAAAmAACwAAGAAAAOBbsFBbnNAAAGBbrnBbqbAAC-AABSAAH0AAAwBbxbBbwZAAAmAAH2AABSBcebBb1HAABeBcbnBcKTBb5JAABmBcDFBb8jAAC-BcChBb_BAAFMBcBDAADiAAAMAABMBcJBBcIZBcHDAAAkAAAAAAA6AAAKBcUFBcTJBcODAAEiBcSBBcRZAAEaAAA6AAAMAAAOBcaBBcZDBcYZAAAkAAA6AAAwAAAQBcdNAAAGAAH0AABSBeBnBciNAAAGBdWbBclHAABeBdVRBdOPBcphAAFmBc3BBcwFBctJAAEgBcvTAAAQAACmBcyDAAAMBc2TBc1JAAEMAAAAAAFaBdDTBc6JAAEMBdADBc9FAAAwBc_ZAAA8AAC0BdCZAAA8AAEkBdLFBdIDBdHJAAEiAACmBdKZAAA8AAEkBdNZAAA8AACwBdUZBdRjAAC-BdThAAF8AAEOAAA6AAAYBeAHBd3ZBd2RBdbPAACUBdpBBdeDAAIABdkFBdhJAAEaBdjTAAEuAACmBdoJBdnTAAAOAAD0AADwBd1DBdwJBdtFAAAABdvTAAAOAAAQBd0FBdzTAAAwAACmAACkAAB8AABSBd_RBd-PBd7hAAGWBd9jAABCAABAAAA6AABSAAEKAAEeBj-XBflnBeGNAAAIBe8HBeJRAAB-BelPBeUTBeNhAAFqBePjAABCBeTZBeSbAABgAABSAAH2BekbBeXZAABgBedDBeajAABCBechAAFqAAH2BejFBeghAAFqBeijAABCAAH2AAAwAABSBe7ZBe6bBe1FBeuBBerJAABoBetTAABqAABsBe0DBexJAAAABezTAABwAABsAAAMBe3hAAGsBe5jAABCAABMAABSAAA6BfkRBfHPBfAhAAFqBfCjAAHKBfGZBfFbAAA8AAAoAABUBfbTBfKjAAHKBfahBfTBBfOFAAHOBfQDAAHEBfSJAABmAAAABfZDBfWFAAAwBfYJAABmAAAyAAD-AAHuBfjZBfibBffhAAIqBfhjAAHKAAHuAAAoAAA6AAASBh7NBgihBgZjBfqPAAIgBgEBBf3FBfuTAAGUBfwJAAFYBfyHAABCBf2bBf1ZAABAAAA6AAEUBf5HAABCBgDZBf8bAABABf-DAACGBgCTBgBJAACmAAAAAAD0AAA6BgYZBgHbAABABgXDBgQFBgLJAADWBgNHAABCBgPTAADyAAEUBgSHAABCBgWJBgVTAACmAAAQAAEIAAB8AAA6BghbBgcPAAIgBggZBgfRAAIsAABkAAA6AACyBhyjBhxPBgmHAABCBhIFBg1JBgqDAADWBgsBAACkBg0RBgvTAACmBgzZBgybAAA8AADIAAF8AAHGBhBTBg4DAADyBg6BAAAQBhARBg_ZBg-bAAA8AADIAAF8AAHGBhHRBhGbBhFZAAA8AAF8AAEUAAAOBhmBBhVRBhMDAAAMBhUJBhPTAACmBhTZBhSbAAA8AAD0AAF8AAAABhfTBhYJAACmBheDBhdZBhcbAAAkAABSAAF8AAAABhlDBhkbBhjZAAAkAAF8AABSAAAwBhwTBhpJAACmBhvbBhuRBhtZAAA8AAF8AAHyAAF-AAGAAAHsBh6bBh5RBh4PBh3ZAAA8AAF8AAHsAABkAACyBi1HBiSJBh_jAABCBiJhBiIbBiDZAAGsBiHPBiGRAAGWAABkAAA6AACyBiRbBiQZBiPPBiORAAA8AABkAAHsAAF8AACyBi0TBiVjAABCBizbBishBijDBiaBAABGBiePBidRAAGWAABkBiiFBihRAAAwAABkAAAyBirRBimPAAGWBiqBBipFAAIUAADKAACAAABkBiyPBixRBiwZAAA8AAF8AABkAAHsAACyAABsBj9RBj8jBjbJBjKhBi7PAABMBjDBBi-FAAFYBjCZBjBbAABAAAAoAAA6BjJDBjGFAADWBjITAAFQAAAQAAD-BjaPBjTBBjOFAAG0BjSbBjRZAAA8AAF8AAAoBjZDBjWFAADWBjYTAAFQAAGAAAHIAAHsBj7TBjsFBjlPBjghAABMBjiBAAAQBjkDAAAwAAHIBjrhBjoBAACWBjqDAAAwAAD-AAHsBj0BBjzDBjwPAAAMBjyhAACGAAHsAAAABj6bBj5PBj4ZAAA8AAA4AAAyAAAoAABsAAEAAAASAABiB6ddBs8bBkDjAACQBolhBmcXBk_RBkIPAAFABkgBBkLfAACCBkNnAADEBkdNBkUFBkRJAAIIBkTTAAFKAAAgBkWDAABOBkYHAAAYBkcJBkbTAACmAAFeAAAABkfZAABaAAA-BkwTBkjfAACCBktNBkmJAACmBksFBkpDAAAwBkrHAAAYAAEqAAA0BkvZAABaAAA-Bk-FBkzZAABaBk1fAACCBk9NBk6DBk5JAAAqAAAgBk8HAAAYAAEqAAA-AAAQBmbHBlkPBlDfAACOBlFNAAHeBlHZAABaBlXFBlOBBlLJAAGCBlNTAAAQAAAgBlUDBlRJAAAABlTTAAGoAAAgBlWnAAFqAADGBlfDBlaBAABOBleJBldTAAHiAAC8AAA4BljJBliTAAHiAAAwAAEQBl-BBlxFBloJAAGCBlwTBlrfAAFMBltNAAGmBlvZAABaAAA-AAAgBlzDAABOBl9JBl8TBl3fAACKBl5NAACmBl7ZAABaAAA-AAAwAAEQBmOJBmJTBmCfAACKBmIDBmFNAACmBmHZAABaAAA-AAAMBmNDBmMFAAAAAAAQAAAMBmaFBmZDBmYTBmTfAACaBmVNAAFaBmXZAABaAAA-AAAgAAAMAAA0AAAeBokNBnlRBmgPAAFABnCBBmjDAABOBmvFBmsJBmnHAAGCBmpfAAB0BmrZAABaAAAmBmuTAAFKAAAgBm7HBm2TBmzfAAAoBm1ZAABaAAAmBm4ZAABaBm6fAAAoAAAmBnBTBnAJBm_nAAIGAAE-AAAAAAFeBnUTBnJJBnGHAAAOBnInAAIGAAE-BnLZAABaBnTFBnODAAAwBnSHBnRfAAAoAAAmAAEqAAA0BnkFBndDBncJBnZfAABIBnbZAABaAAAmAAAgBnjHBngZAABaBnifAAAoAAAmAAEqAAAQBojHBoADBnpBAABOBn1JBnsFAAAABnuZAABaBnwfAAAoBn0PBnzTAAHiAAEmAAAmBn3fAAAoBn5ZAABaBn_FBn-PBn9TAAGoAAAgAAAmAAFyBoWJBoNBBoEFAAGCBoMTBoHPAAHiBoJZAABaBoLfAAAoAAAmAAAwBoVPBoQTAAHiBoSZAABaBoUfAAAoAAFUAAAMBoiFBoZZAABaBobfAAAoBohBBogPBofTAAAQAAAgAAAmAAFUAAEQAAAeAABcBr9PBpsRBovXBoqZAAA8BosfAACCBounAADEAAF8BprNBoyZAAA8BpMTBo5JBo2fAAFEBo4nAAIGAAF8BpDBBo8DAAAMBo-FAAAQBpCHBpBfAAAoAAGaAAAABpLDBpGFAAAwBpKHBpJfAAAoAAFyAAEwAACGBpeFBpdJBpWBBpRDAAAMBpTHAAAKBpVnAAISAAE-BpcDBpZHAAAABpbnAAIQAAE-AACGAAAgBpmBBphDAAAMBplHBpkfAAAoAAGSAAFeBpqfBppHAAAoAAGOAAEmAABcBrKXBrJHBqMZBp9TBpyJAAAsBp4DBp1FAAByBp3BAAAkAACYBp8FBp7BAAAQAACGAAEQBqFBBqADAAAkBqEFBqDJAABoAAAgAAAwBqLFBqKDBqJJAAAAAAAgAACGAACWBqofBqbTBqQJAACKBqWDBqTFAACaBqVBAAGEAACYBqaFBqZBAAAQAACGAAEQBqjFBqiJBqfDAAAABqhBAAI4AACGAAAgBqnBBqmDAAGEAAAwAACWBq4FBq3NBqwDBqtJAAAABqvTAAFaAAAgBq2BBqzJAACkBq1TAAAQAAAgAACGAAI2BrCBBrBNBq8DAAECBrAJBq_TAACmAAAwAAEQAAI2BrIJBrHTBrGNAACmAAI2AACWAACYAAAeBr8HBrjFBriNBrXDBrQJAAAABrWTBrTZAAByBrVfAAAoAAC4AAAgBrhBBrafAAAoBrgZBrdJAABoBrfTAAAQAAAgAAC4AACGAABcBrxBBrwNBrnfAAAoBrvZBrqDAAAkBruTBrtJAAAsAAEQAAAwAAC4AABcBr7JBr6TBr1ZAAAsBr5fBr4NAAAoAABcAAC4AACWAACYAAAeBs7HBsMXBsLRBsCNAAAYBsITBsFfAACCBsHnAADEAAFuBsKnAADEAAFuAABMBs6NBs5RBskJBsRTAAAOBsbFBsUDAAAABsaBBsXZAABoBsZfAAAoAAAmAACGBsjBBsiDBsfZAAAkBshfAAAoAAAmAAFcAAAQBswFBsnfAAAoBsvZBsuTBsrBAAD8BstDAAAwAACGAAAgAAAmBs4BBs3DBs0ZAAAkBs2fAAAoAAAmAAHYAAA0AABMAABcAAE0B0SfBwbZBtAhAABaBuEPBtDXAAAmBuDNBtkRBtHHAADeBtJjAAE4BtXFBtQBBtNJAAA4BtPTAAAQAAAgBtWDBtTJAAE8BtVTAAAwAAAgAACGBtfTBtaJAAAuBteBBtdDAAAMAAAAAAEwBtjBBtiDAAAMAAFeAAGOBuCHBtnjAACEBt1BBtqDAAHWBtwFBttJAAA4BtvTAAAQAAAgBt0TBtzJAAAuAAEQAAAwBuBDBt8FBt5JAAAABt7TAAHCAAAgBuATBt_JAAAuAACYAACWAACGAAAeAABcBvajBuxBBucXBuJRAACIBuLDAAD6BubHBuUJBuPNAACEBuRFAAIMBuTTAAIKAAAwBuWNAACEBuaTBuZFAAEmAAEQAAAgAAAeBuwNBufHAACEBuhDAAD6BupFBukJAAA4BuoRBunTAAFOAAAgAAAeBuvJBuuRButTAAFGAAFeAAAeAAAAAABcBvFNBu0HAACEBvERBu3XAACIBu_FBu-DBu7JAAD4Bu9TAAAwAAAgAAEqBvDTBvCJAAFGAAA0AAAQAAAeBvZXBvIRAACIBvSFBvRDBvMTAAFiBvQJBvPHAAAAAAAeAAAgAAAMBvYJBvXTBvWHAAIKAAAeAAAQAAA0AABcBwaHBwZRBv8XBvrBBvgDAAFSBvmFBvjJAAEcBvlTAAEmAAAgBvqJBvpTAAAOAAFcAAHYBvzJBvuTAAAOBvyFBvxDAAAAAACGAAAQBv7FBv2NAAAYBv6TBv5DAAAwAACGAAAgAAA0BwYNBwLBBwADAAHWBwGFBwDJAAA4BwFTAAEsAAAgBwKTBwJJAAAOAAHYAAFcBwXDBwSFBwPJAAAABwRTAAAwAAAgBwWTBwVJAAAOAAA0AAAQAACGAABcAABMAAE0ByzHBxqNBwfjAACEBxphBxARBwxBBwkDAAHUBwqFBwnJAAB0BwpTAAHaAAAgBwsPAAGYBwwTBwvJAAAOAAHSAAByBwzPAAGYBw_DBw6FBw3JAAAABw5TAAAwAAAgBw-JBw9TAAAOAAAQAAA0AAAkBxWBBxDDAAHUBxLFBxGJAAB0BxKPBxJTAAAQAAAgAAA8BxVPBxOXAACOBxUTBxTJBxSnAACeAAHKAAEQAAAwAAA8BxoPBxZXAACOBxnDBxgFBxdJAAAABxfTAAHgAAAgBxmJBxlTBxknAACeAAHKAAD8AAHcAAAkAAA8AABAByyXByPPBxuhAACOByOjBx_BBxyDAAIeBx0RAACIBx6FBx3JAAIwBx5TAAAQAAAgBx-JBx9TAAIKAAAwAAEQByBRAACIByJFByIDByFTAAFiByHJAAAAAAAgAAAkByNJByMTAAIKAAD8AAHcAABAByxRBySjAACIBywhByhBByWDAAFWBycFByZJAAH8BybTAAFMAAAgBygJByfTAAAOAAByAAHSBypJByoDBylFAAAABynTAAAOAAAQAAAkByvFByuTBytDAAAwAAAkAAAgAAA0AABAAAA8AABcB0RPB0QRBzfjBy4XAACIBzMTBzDDBy8FAAAwBy-BAAAMBzCJBzBNAAFGAABcAABoBzLBBzGFAAAQBzKJBzJNAAFGAABcAAAAAAAkBzWBBzPDAAAMBzVFBzUJBzTNAAGyAABcAAAgAAFeBzeFBzdNBzcDBzbJAAD4AAAgAAAkAABcAAF6Bz5BBzkXBzjhAACOAABABz4NBznDAAAMBzvFBzuhBzrJAAB0BztTAAAQAAAgAABABz3TBz2JBz1hBz0nAACeAAE-AABAAAAAAAFeAABcB0PhBz8XAACOB0GFB0FNB0EDB0BJAAFCB0DTAAAwAAAgAAAkAABcB0OTB0NJB0MNB0LnAACeAAE-AABcAABoAAF6AABAAAAeAAAiB3qZB2hXB1yRB1VjB0YPAAE4B00BB0jFB0cTAAFOB0iJB0fHAAIMB0hNAAIOAAAoAAAgB0lDAAD6B0tNB0oHAAAYB0sTB0rJAACmAAAAAAFeB0zTB0yHB0xJAAAOAABIAAAoAADOB1ENB03HAAAYB1DDB0-FB07JAAAqB09TAAAwAAAgB1CJB1BTAACmAAAQAAA0AAEqB1UDB1NFB1ITAAAwB1MJB1LHAAAAAAAoAAAgB1TJB1STB1RHAAAOAAAoAAAQAAA0AAFwB1XhAABaB1tNB1aHAAAYB1sPB1pBB1eDAAAMB1kFB1hJAACkB1jTAAAQAAAgB1oJB1nTAACmAAFeAAAAB1rnAADAAAC-AAE0B1xPB1wnAADAAAC-AAGKB10hAABaB2YPB2XNB14nAADAB2IBB2HHB18DAAECB2CFB1_JAACkB2BTAAAQAAAgB2GJB2FTAACmAAAwAAEQAAAeB2SFB2RDB2QHB2NJAAAAB2PTAAFaAAAgAAAeAADIB2WJB2VTAACmAAI0AAIyAAFkB2gjB2fNB2eHB2dnAAEAAAFmAAAeAAFkAABMB3pHB3oRB3HjB2mPAAE4B24BB2phAABaB23NB2sDAAD6B2yFB2vJAAIMB2xTAAFOAAAgB22TB21JAAAOAAFoAADiAABcB3GNB3FDB3AFB29JAAAAB2_TAAAwAAAgB3ETB3DJAAAOAAA0AAAQAAGEAABcB3JhAABaB3nPB3aDB3TTB3OFAAAwB3QBAAAMB3SJAAAOAAF0B3ZJB3WBAAAMB3YFAAAAAAF2AAAgB3iFB3hBB3eJAAAKB3gTAAAQAAAgAACGB3mTB3lJAAAOAAFoAADiAAGIAACCAAF4B6UPB51XB46NB4XBB34hB31jB3yHAAEOB30RAABMAAAeB33nAAFqAAC-B4IHB37DAAECB4DJB3-RAAAYB4AFAACkB4CTAACmAAAwB4HjB4GnAAEAAAF8AABAB4WRB4LDAAAMB4RFB4OJAACkB4QTAAAQAAAgB4VJB4UTAACmAAFeAAAAAAAeB4xhB4eHB4bjAAEOB4dnAAFqAAC-B4oJB4hTAACmB4nFB4mDB4lRAAAqAAAeAAAkAAF6B4wFB4vRB4sjAABMB4unAAFqAAC-AAAeAABoB45jB44nB41HAAEAB43RAAHKAAAeAAF8AABAB5SBB5RRB5MjB4_hAABMB5BDAAAMB5FFB5EnAAHKAAF8B5LHB5KJB5JTAAAOAADOAABIAAAoB5QnB5PhAAFqAABAAAC-AAFkB5mFB5lDB5kRB5djB5YTAAAwB5ahAABMB5cnAAHKAAF8B5jHB5gJAAAAB5iTAAAwAAAgAAAoAAFkAAAkB50HB5zJB5yTB5thB5sRAAAOAAFkB5xjB5wRAAAOAAFkAABAAAC8AAA4AAAoB6TRB6SHB6FFB5-BB57TAAAQB59JAAAKAAAgB6EDB6BTAAAwB6DJAAAAAAAgAAAkB6NTB6IJAAAOB6MBB6LDAAAMAAFoAAFyB6RBB6QDAAAMAADiAAEmAAF4AACCB6cNB6bXB6aHB6ZRAAAYAAA8AAAiAAAmAAA-B_nXB8uRB7fPB6wfB6jjAACIB6lbAACCB6vHB6oNAAAYB6unB6rhAACOB6tZAAAmAABAAAAEAAC6B7eNB6zHAAAYB7FnB62hAAFqB6-DB65jAAHKB69ZB68bAAA8AAC6AABYB7EbB7BZAAA8B7DjAAHKAABYAAC6B7dbB7IZAAA8B7ODB7NhB7MjAABMAAHkAAF8B7cBB7VFB7UhB7TjAABMAAHkAAF8B7bjB7aJB7ZTAACmAAFeAAAAAAHkAAEoAAC6AAACB8JHB7iNAAAYB8IfB8HnB7mjAACIB8GZB73BB7qhAAF8B7sDAAFUB7yFB7vJAAEcB7xTAAEmAAAgB72JB71TAAAOAAFcAAHYB75bAACCB8FDB8AFB79JAAAAB7_TAAAwAAAgB8EJB8DTAAAOAAAQAAA0AAB8AAA6AAAEAAACB8tbB8mjB8NfAACCB8lNB8kZB8fBB8ShAABAB8YFB8VJAAHoB8XTAAD8AAAgB8aDAAAkB8eJB8dTAACmAAFeAAAAB8hnAAHKB8jhAABAAAHsAAA6AAACB8shB8rnB8qZAAIqAAA6AAHkAAE0AAC6B_mHB-9NB9oPB9djB80fAACEB82hAAEOB9MDB85BAAECB8_FB88JAAAAB8-TAAFaAAAgB9HTB9CJAACmB9GZB9FbAAAcAABSAAFIB9LZB9KbAAAcAABSAACwB9cbB9PZAAAcB9bBB9WFB9TJAACkB9VTAAAQAAAgB9aJB9ZTAACmAAAwAAEQAACSAABSB9nbB9gZAAAcB9mhB9jfAAAoB9lnAAFqAABkAAH2AABSB-WDB-BjB9sfAACEB92FB9vnAAEAB91hB9yJAAAAB90TAAFaAAAgAAHsB-AZB97BB96bAAAkAABSB9_TB9-JAACmAAA0AAAQAAA6B-VbB-UhB-JBB-GfAAAoB-IZAAAkAAA6B-PFB-MJAAAAB-OTAAFaAAAgB-TJB-STAACmAAAQAAA0AABMAABSB-8BB-tFB-kjB-bfAACEB-jZB-ibB-fJAABoB-hTAAGkAAAgAABSAAA6B-sbB-rZB-oJAABoB-qTAAGkAAAgAAA6AABSB-7bB-2jB-xfAAAoB-1JB-0TAACmAAAwAAEQB-6JB-5TAACmAAAwAAEQAABSAAAMB_lfB_knB_bPB_ChAACOB_abB_VDB_GBAAGEB_OTB_JFAADiB_LJAAGGB_NZAAAmAAFIB_QZAAAmB_UFB_TJAAAAAAAgAACwB_XZAAAmB_ZjAAC-AAH2AABSB_jZB_ibB_fjAAC-B_hhAAF8AABMAABSAAA6AAAEAAACAAAeCBfNCBCHCBBfCBAnB_tjAACECANhCAEBB_xDAAHIB_7FB_0JAAB0B_6TB_3RAAHQB_5bAAAoAABSAAAgB_9bAAAoCADRCAAPAAGYCACZAAF8AAA6AABSCAKPCAHRAAGYCAJbAAAoAABSCAMZAAF8AAA6CA9ZCAsRCARPAADsCAfDCAUBAAHWCAaFCAXJAAAACAZTAAAwAAAgCAeJCAdTAAAOAAAQAAA0CArBCAmFCAjJAAA4CAlTAAEsAAAgCAqJCApTAAAOAAFcAAHYAACGCAwDCAvbAAAoAABSCA2FCA1BCA0bAAAoAABSAACGCA8JCA7TCA6PAAAuAABMAAAwAAEQCA_bAAAoAABAAAEeAABiCBeRCBRPCBQbCBPnCBOfCBJhAAFmCBLZAAA8CBNjAAC-AABYAABiAAEeAAC6CBdbCBcnCBbZCBafCBXjAAC-CBZhAAF8AAE0AABiAAA6AAEeAAC6AAAeAABcCNafCKjdCGwLCFDXCD8RCBnbAACCCCZZCBqPAAAmCBsHAACoCCCBCBvDAAFSCCBhCB4FCBzJAAFICB1jAAC4CB3TAAEmAAIkCB6jAAC4CCAJCB9NAAACCB_TAAGqAADaAAAAAAB4CCGjCCFhAAC4AAB4CCYhCCRJCCKNAAACCCQDCCNFAAG4CCPTAAGqAAAQAAB6CCXFCCUNAAACCCWnAAF8AAEAAAIoAAB4CCbHAACoCDXjCC6DCCfnAAHKCCxPCCoFCCjJAAG4CClTAAAwCCnhAABMAAG6CCqBAAAMCCwJCCtTAAGqCCvhAABMAAB2AABoCC1JCC0NAAACAAJECC5TCC4NAAACAAJEAAAsCDKPCC9hAABMCDJBCDEJCDBFAAG2CDDTAAGqAADYCDIFCDHTAAAQAAG6AAAAAAAkCDQTCDNNAAACCDPnAAHKAAJECDWFCDTNAAACCDVnAAHKAAJEAAByCD7PCDqJCDbNAAACCDjBCDeFAAG2CDgDAAAMCDiTAAGqAADaCDpDCDmFAAG4CDoTAAGqAAGeAAAkCDyBCDxTCDuDAAAMCDwFAAAQAAAAAAIkCD6FCD5hCD2NAAACCD4nAAFqAAEAAABAAABoAAIWCEWPCD_ZAAAmCELbCEKjCEDhAACMCEFnAACyCEHHAAC6CEJNAAACAAAWAABQCEVhCEUjCEPHAAHmCERnAAFqCETNAAACAAAWAABQAAIuCFCjCE3bCEanAACyCEcHAAC6CEoTCEjDCEgFAACaCEiNAAACAAAWCEnBCEmNAAACAAAWAAAMCE2hCExDCEsBAACGCEwFCEvJAADuAAAOAAAQCE1FCE0NAAACAAAWAAAwAAB4CFBZCFAhCE7HAABYCE9nAAF8CE_NAAACAAAWAAB4AAA8AABQCFFNAAACCF9HCF8nCFJjAAHkCFzhCFMbAAC6CFOZAAF8CFeDCFdRCFSBAAIECFYFCFVJAAAACFXTAAAwAACmCFcJCFbTAAAOAAGeAAGcAABQCFqFCFpPCFoBCFnRCFkJAAAKCFmTAAAQAACmAABQAAAkAAIWCFyBCFxJCFwRCFvTAAAOAADaAABQAADmAAAkCF7PCF6RCF3ZAADoCF5bAAC6AABAAABQAAB4AAAaCGvjCGunCGBbAACyCGnZCGEhAAF8CGWBCGHDAADGCGPFCGKJAAFICGOTCGNPAAAQAAB4AACmCGVJCGUTCGTPAABWAAB4AAFaAAAACGmDCGfFCGaJAAIcCGeRCGdTAAAwAACmAAAYCGlJCGkPCGjTAABWAAB2AAB4AAC2AAG-CGthCGsPCGrRAABMAAAYAAAcAAGuAAAaAAEyCJgHCIjXCH-RCG1bAACCCHTZCG4PAAAmCHShCHBBCG8DAAFSCG-NAAAYCHAnAAF8AAAICHDjAAC4CHLJCHGTAAAOCHKDCHJFAAAAAAAQAAB6CHRFCHQDCHPTAAAwAAAgAAB6AAA0AAB4CHfjCHahCHXNAAAYCHZnAAHKAAAICHcNAAAYCHenAAHKAAAICHvDCHuPCHjBAAAMCHpFCHmJAAAACHoTAAAwAAAgCHtJCHsTAAAOAAGeAAGgAAIWCH5FCH4PCH3BCH0JAAAKCH2TAAAQAAAgAAAkAAIWCH9JCH8TAAAOAADaAADWCISPCIRjCIIbCIDhAACMCIFnAACyCIHNAAAoAAAICIKZAAAmCIQhCINNAAEOCIPnAAFqAAAIAAIuAABQCIijCIhhCIabCIXnAACyCIZNAAAoAAAICIgZCIdNAABUCIfnAAF8AAAIAAA8AAB4AABQCJfNCJenCInjAAEACJdRCJIPCIrZAADeCItbAAAoCI7BCIwDAAAMCI2FCIzJAAAKCI1TAAAQAAAgCI6JCI5TAAAOAADaAADWCJHDCJCFCI_JAAAACJBTAAAwAAAgCJGJCJFTAAAOAAGeAAGgAAAkCJchCJPBCJMbAAAoCJOZAAF8AAIWCJVJCJSbAAAoCJUZAAF8AAIWCJbFCJaDCJZTAAAwAAAgAAB6AAA0AAB4AABQAAAaAABcCKijCKhRCJwXCJlbAACCCJrZCJohAAC4CJqPAAAmAAB4CJvhCJuPAABMAAAiAAGsCKgnCJzbAACyCJ5hCJ2PAABMCJ4ZAAF8AAAiCKfZCKOBCKNPCJ-DAAAMCKGTCKBFAAAQCKFJCKENAAAuAABcAAAACKMFCKLJCKKNAAA4AABcAAAgAAFeAAB4CKeNCKdDCKWFCKTJAADKCKVTAAAwAAAgCKcJCKbPCKaTAAAuAAB2AAB4AAFYAABGAABcAAGsAAAaAAAeAABCCLtbCK6nCKnjAAC-CKzhCKyRCKrPAAFmCKvBCKuZAAF8AAA6CKxZAAF8AAA6AABQCK5PCK4ZCK3RAAA8AABQAABaAAB4CLsXCK9RAACCCLrjCLMhCLFNCLCPAAGICLEZAABAAAA6CLLHCLIPAAGICLKZAABAAAA6AAAWCLqPCLXBCLSNCLRZAAAmAABaCLWHCLVZAAAmAABaAAAWCLbHCLaZAAAmAABaCLpDCLiFCLhNCLgZAAAmAABaAAAWCLoTCLnNCLmJAACmAAHyAAAWAAB2AABKAAB4AABQAAAaCNRZCNGnCLxhAAF8CNFPCNERCMbHCMKBCL3DAAAMCMBFCL6NAADsCL8XAAAmCL-JAAAKCMATAAAQAACmCMDNAADsCMFXAAAmCMJJCMITAAAOAAD0AADwCMMNAADsCMOXAAAmCMaDCMVFCMSJAAAACMUTAAAwAACmCMZJCMYTAAAOAAB2AAC2AABOCMvDCMeXAAAmCMuNCMhBAAAMCMpJCMkTAAAuCMojCMnFAADKAAB2AACQCMtFCMsTAAAwAAEUAAGCAAEKCM7FCM6BCMzXAAAmCM5NCM2JAAA4CM4TAAAQAAEUAAEKAABOCNDTCNCJCM_XAAAmCNBNAAAuAAEKAAAAAAD0AABSAAB4CNQXCNPjCNMhCNLRAAC4AABSCNOPAAAmAAB4AACQAAAaCNZPCNYjCNXhCNWRAABMAABSAABaAACQAAA6CXSXCSfNCQsRCO7PCNgHAAAYCOObCNpjCNknAAHKCNmZAAA8CNohAABMAAF8CONLCNsdAAImCNuZAAA8CN-BCN9hCNyDAAAMCN4FCN1JAACkCN3TAAAQAAIkCN8TCN7JAACmAAAAAADaAABaCOMhCOLDCOGJCODTAACmCOFFAAAqAACwCOKFCOJTAAAwAAIkAAIMAAD6AABaAABCCO0jCORhAABMCOzLCOUnAAHKCOmBCOfTCOYFAAAQCOeZCObJAACmCOdDAAAMAAAAAAF8COlJCOiFAACkCOkDAAAMAADcAAJCCOuFCOtDCOqJAAAqCOsTAAAwAAJCAADICOyJCOxTAACmAAB2AAI-AABeCO6LCO5dCO4nAAAEAAC-AACQAABCCO9HAAAYCPpbCPGjCPBnAAHKCPFhCPEZAABAAABEAAB4CPoLCPJdAAImCPnZCPaBCPTTCPOFAAD8CPQDAAAkCPSJAACmAAAACPVDAAAkCPZFCPYJAAHoAAIkAADaCPmDCPhFCPeJAAAqCPgTAAAwAAIkCPlTCPkJAACmAAIoAAAQAAB6AAA6AABCCQrLCQIjCQHhCP6BCPzFCPwJAAICCPyTAACWAAJCCP1DAACGCP5TCP4JAACmAAAAAADcCQGDCQBJCP-FAAAqCQATAACmAAAQCQFFCQETAAAwAAJCAAJGAAJAAAB4CQqZCQXTCQQBCQPnCQOdAAAEAACQAAC-CQWDCQTFAAAwCQVJAACmAAIoAAB6CQpJCQiDCQhnCQcFAAAqCQgBCQfdAAAEAACQAAAQAAC-CQoBCQnFCQmdAAFIAACQAADaAAB6AAIkAABEAABeCSebCSXPCSWjCQ3HCQyhAAEOCQ0ZAAAcCQ2nAAEAAAF8CRlhCRODCQ7nAAFqCRNLCQ-ZAABACRABAACGCRGFCRDJAAH-CRFTAAFcAAAOCRMJCRJTAACmCRLdAAIiAACwAAEWAAAeCRkLCRRdAAIiCRbJCRUTAACmCRaFCRXBAACkCRZZAABAAACSAAAwCRjFCRiTCRfBAAAQCRhZAABAAACSAAAOAAAAAAAeCR_BCR0JCRpFAACkCRvZCRsDAAAkCRuTAACmAAAwCRznCRydAACyAABaAAF8CR6DCR3ZAAAkCR5nAAIYAAF8CR-FCR9TAAAQAAAOAAAACSVLCSGdCSDnAAAECSFZAAEYAAF8CSUDCSPFCSOZCSLJAAH4CSNTAAByAAAOAABaCSTJCSSTAACmAAB2AAH6AABKAAAeAABQCSdjCSchCSbZAABAAABEAAB4AABQAAEECW7HCW6LCTPdCSkbAAC6CTORCSnnAAFgCTHZCSqPAADoCS4DCSzJCSuFAAAACSwBAAEoCSyTAAAOAAAQCS3hCS2jAABYAAC-AAB4CTGBCTBFCS8JAAFICTAhCS_jAABYAAC-AAB4CTFTCTEJAAAOAABIAADcAAJACTNPCTMjCTLhAABMAAF8AAC-AABEAAEECVvRCUkPCT9TCTojCTVhAABMCTnZCTeFCTZDAAAwCTbBAAAQCTdbAAA8AABOCTgJAAAOCTmBCTjDAAAMCTlbAAA8AABIAAB0AABaCT8bCTrZAAA8CT1BCTuFAAAQCT0hCTxDAAAMCTzJAAAOAAD4AABaCT7DCT4FAAAwCT6JAAAOAAA4AAD6AACQCUjJCUUjCUBhAABMCULBCUEDAAAMCUGFAAAKCUKbCUJZAAA8AABaAADcCUTFCUSZCUPDAAAACURbAAA8AABOAABaAAB2CUibCUbBCUYDAAAMCUaFAAAKAADaCUdZAAA8CUhDCUgFAAAAAACwAAD6AACQAABsCVuZCVPJCU4DCUpFAAAACU3hCUwjCUtBAACGCUvTAAAOAAAQCU2bCUzBAAAkCU1TAAAOAAAQAACQAAB4CVEbCVDhCU8jAABACVCBCU_FAABoCVBTAAAOAADaAAB6AAB4CVOBCVNjCVMhCVJFAAEwCVLTAAAOAADcAAB4AACQAAB8CVtTCViBCVhhCVajCVVDAACGCVXFAACWCVZbAABAAABICVgbCVdDAAAkCVfFAAD8AAD4AACQAAB4CVsFCVlDAAAwCVrbCVqjCVphAABAAAB4AAB6AAB8AAAyAABsAAA6CW5bCW4jCWThCV0ZAABACWSPCWFTCV-BCV5FAAAQCV7DAACGCV9JAAE2AABuCWEDCWBFAAFcCWDJAAE2AAA4AACSCWRJCWMBCWJDAACGCWLFAAEwAAAwCWQDCWPFAAAAAACwAACSAABsAAA6CW3PCWmBCWlZCWeTCWZDAAAkCWbFAAAQCWdJAAAsAABuCWkJCWhDAAAkCWjFAABoAAAwAABsAABaCW2DCWvFCWqJAAAACWuTCWtZAAByAABaAABsCW1JCW0TCWzZAAAsAABaAAB2AAB0AABKAAB4AABQAABSAAAGCXRRCXQLCXPjCXIPCXBhAABMCXHbCXEnAAHKCXGZAAA8AAF8AAAoCXObCXNhCXMZAABAAABEAAB4AAAoAACEAAAGAAAUAADg"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3891
