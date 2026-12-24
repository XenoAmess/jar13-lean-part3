module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2868

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1856, 1984, 448, 1888, 1952, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 72, 130, 132, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [65], [130], [68], [257], [258], [513], [132], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨49260, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49625, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨387, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨49897, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295657, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786540, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541417, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787177, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787306, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨816, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨788064, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1548, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1161, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12672, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨304384, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨55859, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59952, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300160, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨12291, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1290, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨196992, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨50512, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨774, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨394496, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨328832, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨208896, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨405513, ⟨[(0,6), (3,6), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20489, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨327689, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨393226, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨339978, ⟨[(1,6), (3,6), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨341552, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨341510, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨51337, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨343120, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨348160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨364544, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨645, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨2656, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨343142, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨341248, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨437, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨329221, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51466, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50026, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49242, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330853, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨12341, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨24586, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨2646, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨14544, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41040, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12934, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨50784, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360549, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329013, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨328963, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨50534, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2406, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨2384, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨13061, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426086, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396390, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨2277, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨394371, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50405, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394800, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨394421, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨43526, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197254, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨256128, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296544, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨239744, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198864, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨59523, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430083, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (4,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨25356, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨413699, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨221836, ⟨[(2,6), (3,6), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨21763, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨295020, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53349, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3180, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨23653, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨13450, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨395628, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨428288, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨362755, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43139, ⟨[(0,6), (1,6), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2259, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨44042, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3162, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨299017, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨25731, ⟨[(0,6), (1,6), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨197770, ⟨[(1,6), (3,6), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨416101, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨222336, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨414080, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨22764, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨393276, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨328124, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨329964, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨430464, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨413749, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨426848, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨918368, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26118, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨21813, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1340, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨304688, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨20874, ⟨[(1,6), (3,6), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26160, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨21132, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨417792, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨217098, ⟨[(1,6), (3,6), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨352309, ⟨[(0,6), (2,6), (1,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨24636, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨340028, ⟨[(2,6), (3,6), (1,7), (2,7), (0,9), (1,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨51516, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨606217, ⟨[(3,5), (4,5), (0,6), (3,6), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨217148, ⟨[(2,6), (3,6), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨196661, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨788746, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675893, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨303114, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨679936, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨551168, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692277, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨352640, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨218368, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨626688, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨24969, ⟨[(0,6), (3,6), (0,8), (1,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨233552, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303497, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (1,8), (1,9), (4,9)], [65]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788617, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542032, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610304, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨303801, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (2,7), (0,8), (2,8), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨27728, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨295385, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27750, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨57446, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨673024, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨691, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨41699, ⟨[(0,6), (1,6), (2,7), (4,7), (0,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37600, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36965, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237669, ⟨[(0,6), (2,6), (2,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨238304, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12976, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197296, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨235776, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393913, ⟨[(0,6), (3,6), (1,7), (2,7), (0,8), (2,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨25781, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨393996, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨340748, ⟨[(2,6), (3,6), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨217868, ⟨[(2,6), (3,6), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨394758, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41824, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396368, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨426064, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41445, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22021, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨14693, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨41062, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14566, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296272, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787792, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51724, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787814, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197381, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨197897, ⟨[(0,6), (3,6), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨240649, ⟨[(0,6), (3,6), (3,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299402, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (1,8), (0,9), (4,9)], [66]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199769, ⟨[(0,6), (3,6), (1,7), (4,7), (3,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨37328, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198201, ⟨[(0,6), (3,6), (1,7), (2,7), (2,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨53734, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37350, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨239209, ⟨[(0,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789004, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38505, ⟨[(0,6), (3,6), (2,7), (4,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13881, ⟨[(0,6), (3,6), (1,7), (2,7), (2,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨38124, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13500, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨39945, ⟨[(0,6), (3,6), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362624, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360912, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1594, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨42602, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589907, ⟨[(0,6), (1,6), (1,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592131, ⟨[(0,6), (1,6), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360531, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨607491, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨361184, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352259, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨328074, ⟨[(1,6), (3,6), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨328332, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [68]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨300549, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨407045, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨223468, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨408677, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨414384, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨246992, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296165, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨415952, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨39171, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨354512, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨37731, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299660, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (2,8), (0,9), (4,9)], [68]⟩⟩,
  .edge ⟨799952, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨406656, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨53331, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197820, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [68]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨361315, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36947, ⟨[(0,6), (1,6), (1,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352944, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨917584, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13577, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨352902, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨38233, ⟨[(0,6), (3,6), (1,7), (4,7), (1,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨919683, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨551043, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42348, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨354534, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨414342, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨415974, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨428163, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199013, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨38106, ⟨[(1,6), (3,6), (1,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨693386, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨21178, ⟨[(1,6), (3,6), (1,7), (2,7), (0,8), (2,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨246506, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨547333, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨631946, ⟨[(1,6), (3,6), (0,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨198886, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨789050, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328378, ⟨[(1,6), (3,6), (1,7), (2,7), (0,8), (2,8), (0,10), (3,10)], [66]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329946, ⟨[(1,6), (3,6), (1,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨426723, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22746, ⟨[(1,6), (3,6), (1,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨800906, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨247946, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨248073, ⟨[(3,5), (4,5), (0,6), (3,6), (1,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨219500, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨360934, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨238828, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23635, ⟨[(0,6), (1,6), (1,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨22067, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨672899, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (3,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨50387, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692227, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨434176, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨247014, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨353029, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨368643, ⟨[(3,5), (4,5), (0,6), (1,6), (1,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨20924, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨330835, ⟨[(0,6), (1,6), (1,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨15449, ⟨[(0,6), (3,6), (1,7), (4,7), (3,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨414469, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨676224, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨393609, ⟨[(0,6), (3,6), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426469, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549349, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549728, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548944, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BVUlAiRfAJoVADvRAAGbAAAmAAIjAAA4ACOZAALPAAAsABhBAA8dAAPXAAAeAARhAABQAAlNAAUJAAA0AAcLAAXFAACwAAZTAAB2AAbDAACsAACYAAeHAABAAAkTAAhFAAFYAAjDAACsAAAAAAFAAAxTAAoFAAFYAAqDAACsAAsHAABAAAwJAAvLAAAUAAHqAACgAAzDAACsAA7FAA2HAABAAA6JAA5LAADoAABWAACgAACYAA-HAADKABAhAABSABONABDJAAFgABJLABGTAACcABIFAAE4AACqABNFABMTAAGgAAFAAAD6ABQXAAAeABaFABTTAAGgABZJABYDABXLAAAAAABWAABqAACgABgLABfJABeTAAAUAACqAACgAAGkABjXAAAeABlhAABSAB9NABoJAAFgAB2LABrTAACcAB1FAB0DABvHAAAwABxdAAB-ABznAAFmAAEAAAC2AABUAB8DAB7FAB6TAAA2AAFAAAEEAAC2ACNDACGFACBTAAA2ACFJACELAAAAAABWAACgACMLACLJACKTAAAUAABUAACgAACMAAC2ADuhACRXAAAeAC_BACqNACVJAAFgACfLACYTAACcACaFAAB4ACcDAAB8ACePAAA6AAB0AChDAAB8ACjHAABCACpFACmPAAA6ACoTAABeAAE-AAAAACsPAAA6ACuDAAB8AC-JAC3FACyHAABCAC0LAAB6AC2TAABeAABWAC5HAABCAC9LAC8TAAAUAAB0AAFeAABuADbNADCJAAFgADQLADFTAACcADPDADMFADJHAAAwADLdAAB-AABAADOPAAA6AABUAAAuADaDADZFADUHAAAwADWPAAA6ADYTAAA2AAE-AABoAAAuADdPAAA6ADtDADmFADhTAAA2ADlJADkLAAAAAABWAABuADsLADrTADqJAAAUAABuAABUAACMAAAuAAA8AG1PADyZAAAsAD0XAAAeAFmBAD3hAAA6AEpNAEKLAD7TAACcAD9FAAGsAEBjAEADAACOAAA2AEJbAEIDAEFdAADMAEHHAAAcAAFMAAA2AAA8AEUjAENDAACOAEPJAAFUAETFAESTAABUAAAUAAAAAEobAEXHAAAcAEhdAEaJAABwAEcDAADMAEgFAEfTAABUAAAUAAAAAEjJAABwAEnFAEmTAABUAAAUAAECAAA8AE9jAEsDAACOAE0TAEzJAEwLAACSAEyFAABUAACAAACCAE8FAE3bAAIMAE7JAE6LAACUAABWAACCAAA2AFlbAFAHAAAcAFSTAFLdAFKJAFFLAADsAFHDAADMAFJFAABUAACAAACCAFNFAABUAFRLAFQJAADsAACCAAH8AFcdAFVDAADMAFbFAFaJAFZLAAFGAABWAACCAAA2AFkFAFjJAFiDAFhLAAAAAABWAAD2AACCAAFMAAA8AGMbAFpjAAIMAFrhAAA6AGLDAFuHAAEKAGKdAF9LAF2NAFzTAAB2AF1FAAEuAAFoAF8JAF5TAADsAF7FAAAAAAFoAACCAGFJAGANAABwAGEFAGDTAADmAABWAAHcAGJFAGITAADmAAAUAAEEAABAAAC2AGOhAAA6AG0DAGzjAGeNAGXLAGUFAACIAGWTAACcAACEAGZJAAFUAGdFAGcTAAFOAAAUAABoAGmTAGhFAAFOAGlJAGkLAACSAAFaAACCAGyLAGtdAGsFAGrJAAAAAACCAACEAGxnAGwHAABEAABAAAEQAABWAAA8AAAuAG3XAAAeAINZAHkBAG7hAABSAHjjAG-DAACkAHAbAAIMAHSFAHLLAHENAAE4AHKJAHHHAADKAHJdAADgAABqAACCAHNTAAGgAHRNAHQJAAFUAAAUAABWAHaNAHZTAHWLAACcAHYJAAFUAAAAAAA2AHiJAHhTAHeHAADKAHgLAACSAACAAAA2AACCAAAyAHmhAABSAIMDAILjAHqbAAIMAH4NAHxLAHuFAACIAHwTAACcAABUAHzJAAFUAH3FAH2TAAFOAAAUAABcAIAFAH7TAAFOAH_LAH-JAAAAAACCAABWAIKLAIDHAABEAIJdAIIJAIHTAACSAABUAACCAAEaAACMAAAyAAAGAJnbAIQjAAIMAJADAIrNAIcLAIVTAACcAIXFAAFcAIbBAIahAAISAAAyAABUAIqhAIfBAAISAIhHAAEKAIpdAIkJAABwAIoFAInTAADmAAAUAABcAABAAAAyAI_hAIuBAAISAIwHAAEKAI-dAI9JAI4LAI1TAADsAI3FAAAAAABUAI8FAI7TAADmAABWAACMAACCAABAAAAyAJmhAJlBAJQNAJJLAJGTAACcAJIFAAB4AAA2AJLJAABwAJPFAJOTAABeAAAUAAAAAJaTAJTHAABCAJZJAJWLAADsAJYFAABeAACAAACCAJkFAJdHAABCAJjJAJidAJhLAAD4AABWAADuAACCAAA2AAAGAAAyAAAiAT8HAM7ZAJsBAADKAJuhAABSALUDAKVRAJyPAAFuAJ0bAAEKAJ2jAABEAKUdAJ5XAABgAKHLAKANAJ9FAAACAJ_TAABiAABUAKGJAKDFAAAAAKFTAAAUAABUAACgAKPFAKKTAAA2AKOJAKNNAABkAABWAAFAAKTJAKSNAABkAACMAAEEAADSAKXbAAEKALTdAK8FAKlNAKcLAAACAKeJAABkAKkTAKhPAADyAKjjAABEAAAyAAAUAKrTAKoPAADyAKqjAABEAAAyAK1JAKuLAAAAAK0XAKxPAAByAKzjAABEAAAyAABWAK7XAK4PAAByAK6jAABEAAAyAACCAK-jAABEALSPALJJALCNAABkALITALFLAAHiALHXAAByAAHcAAFoALRLALQTALNNAAE2ALPXAAByAACCAAFoAAEEAAAyAAAkAM6jAMDRALYPAADeALabAAIMALuJALdNAAFUALlFALgXAAC-ALiLAADYALkTAAFIAABWALnXAAC-ALtdALsLALrTAAAUAABUAACMAADMAL4FAL1NALyLAACuAL0TAAFIAAEyAL3XAAC-AADEAMCdAMBLAL-NAL9TAADiAABUAMAXAAC-AADEAAAAAADMAM3dAMeJAMHbAAD0AMTFAMKNAAFUAMSPAMNTAADyAMPXAAByAMRLAADYAABWAAAGAMdPAMWNAAFUAMYXAAByAMcLAMbTAAGoAAA2AACAAAAGAMqFAMpPAMiTAADyAMoLAMlNAAACAMnXAAByAACCAAAUAAAGAM2PAMtXAAByAM1NAMwbAAD0AM0LAMzTAAE2AAA2AAAAAACCAAAGAM5bAAIMAAAkAAC2AQdbAPqdAM_DAABqANBjAAD0AONBANkPANFRAAEaANVLANMNANJTAAAIANLFAAACAAA2ANOXAABMANUJANRFAAD6ANTTAAEmAAA2AACCANXXAABMANfFANaTAABUANeJANdNAABwAABWAAAUANjJANiNAABwAACAAAAAANmhAABCAN6FAN5RANqXAACGANyNANtLAAACANvJAABwANxTAACmAAFAAN4JAN1LAAD6AN3TAACmAABWAACgAAAyAOMRAN9XAACGAOFNAOAJAABwAOELAODTAAFQAACYAAAAAOLJAOKLAOJTAAAUAACYAAHqAACgAAAyAO5RAOQXAACGAOmNAObLAOUFAAACAOWTAAFQAOaPAOZhAAEUAAC2AABUAOdJAABwAOlFAOgTAACmAOkPAOjhAAEUAAC2AAEyAAAAAO4hAOpPAAEUAOxFAOwJAOtLAAD6AOvTAACmAABWAADEAO3JAO2LAO1TAAAUAABUAACMAADEAAC2APTFAPGNAO9LAAACAO_JAABwAPFPAPETAPDhAAGeAAC2AAAUAAAGAPShAPRPAPKTAAGeAPMXAAGIAPQJAPPLAAD6AABWAACCAAAGAAC2APphAPoPAPfJAPYNAABwAPeTAPbLAAHEAPdXAAGIAACAAAA2APnLAPmTAPjNAAGYAPlXAAGIAACCAAA2AAAAAAAGAAC2APsjAAIMAQWRAPvDAAEKAQVPAPyBAAEeAP0XAACGAQENAQDhAP4JAABwAP-LAP7TAAFQAP9FAACuAAFYAQCFAQBTAAGeAAIEAAAAAAC2AQUJAQNTAQMhAQJFAAGeAQLLAAAUAAC0AAC2AQTFAQShAQRLAADaAABWAAC2AAFYAAICAAC4AQchAQZBAABCAQbDAAEKAACsAAEWATrdAR-BARRPAQihAABCARQjAQlXAABMAQ9NAQyLAQpTAAAIAQrFAAACAQtJAAFUAQvDAABEAQxRAAIeAAA2AQ0JAAFUAQ2RAAIeAQ4DAABEAQ8FAQ7TAABUAAAUAAAAAQ_RAAIeARPJARILARDDAABEARFFAADYARHTAAFEAAA2ARKDAABEAROFARNTAABUAABWAACAAACCAAA8ARThAABCAR9jAR8RARnNAReLARZFAAACARbTAADiARdDAABEAAB0ARgJAAFUARiDAABEARmFARlTAAFIAAE-AAAAARpXAAC-ARzTARsFAAFIARuDAABEARyJARxLAAAUAAFeAABuAR1DAABEAR7FAR6JAR5LAADYAABWAABuAAB0AAAiAAA8ATqDASvRASCXAABgAScNASPLASGFAAACASITAABiASKjAABEASOPASNhAAGcAAA8AABUASRjAABEASTJAABkASbFASWTAAA2ASaPASZhAAGcAAA8AAE-AABoASejAABEASiPAShhAAGcAAA8ASuJASpFASmLAAAAASoTAAA2AABWAStLASsTAAAUAABUAACMAABuATRFAS-NASzLAAACAS1JAABkAS9TAS8PAS5hAAGeAS7jAABEAAA8AAAiAAAUATQPATFXATChAAGIATEjAABEAAA8ATPJATILAAAAATOTATLhAAGeATNjAABEAAA8AABWAACCAAAiATpPATUjAABEATohATfJATYNAABkATeTATbLAAHuATdXAAGIAAFaAACEATnLATmTATjNAAGYATlXAAGIAACCAACEAABoAAA8AAAiAAAuAT7RAT6PATzjATwBAAIeATyDAABEAAAuAT5hAT2BAABCAT4DAAGcAAAuAAA8AAC4AAAkAYSZAT_hAABSAVfjAUCbAAIMAUyRAUFPAADeAUxBAUIDAACkAUcJAULNAAFUAUbdAUUFAUPLAADgAURTAAIaAUTXAAC-AABWAUaTAUXLAAAUAUZXAAC-AACyAAAYAABqAUwdAUnFAUkLAUhNAACwAUjXAAC-AADIAUmTAAIaAAGMAUvLAUuTAUrNAADiAUtXAAC-AADIAAAYAAAAAABqAAAcAVeDAU1BAACkAVddAVcPAVJJAU6NAAFUAVCFAU9LAAAAAU_TAAHWAVBXAAByAABWAVITAVFLAAGoAVHXAAByAACyAAAYAVTFAVMTAAHWAVSLAVPNAACIAVRXAAByAACCAAAUAVbLAVaTAVXNAAE2AVZXAAByAACCAAAYAADqAAAcAAAkAAAwAXhPAW0RAVjbAAAiAWHDAVmBAAAGAV4JAVpNAAFyAVxFAVsLAAAAAVuXAAByAVwTAAA2AABWAVzXAAByAV3LAV2TAAAUAAAYAACyAWCLAV_NAV8FAAF4AV-TAAE2AAAYAWBXAAByAAFwAWGFAWFTAAA2AAF0AAEEAWdJAWcdAWLNAAFyAWbBAWUFAWPTAABUAWRLAABcAWTXAAByAABWAWaTAWXLAAAUAWZXAAByAACyAAAYAAC2AABqAWzdAWyBAWpFAWmLAWjNAACwAWlXAAByAADIAWoTAABUAAGMAWxLAWwTAWtNAAE2AWvXAAByAADIAAAYAAAAAAC2AABqAXgBAXfDAW4bAAAuAXedAXLJAW8NAAG8AXETAW_LAAEyAXBFAABUAXDXAAByAACyAXKFAXHLAAAAAXJXAAByAABWAAAYAXVFAXSLAXPNAACwAXRXAAByAACCAXUTAABUAAAUAXdLAXcTAXZNAAE2AXbXAAByAACCAAAYAADqAAAkAAAwAAFqAYRBAYQDAXlbAAAuAYPdAX6JAXpNAAG8AX5RAXyTAXtLAAAUAXvFAAA2AXxXAAGwAACyAX4FAX1LAAAAAX3XAAGwAABWAAAYAAAyAYORAYFFAYCLAX_NAACwAYBXAAGwAACgAYETAAA2AAFAAYNLAYMTAYJNAAG0AYLXAAGwAACgAAAYAAG-AAAyAADSAADOAAAcAdGbAcTdAYWjAAD0AbADAZjBAYahAAGaAZCPAYdXAACiAYvFAYmLAYhNAAEuAYjJAAAAAYlRAAAGAACCAYoTAABUAYuNAYrJAABwAYtRAAAGAAAUAABWAY5NAY4TAYzLAAE0AY1JAABwAY3RAAAGAADqAAAYAZBLAY8RAAAGAZAJAY_TAAEyAAAYAACCAACyAZiRAZFXAACGAZTNAZMLAZJFAAEuAZLTAAFQAAAYAZOJAABwAZSFAZRTAAA2AAFAAAG-AZbFAZaJAZXLAAAAAZZTAAA2AABWAACgAZhLAZgJAZfTAAAUAAAYAACgAACyAAAyAaTFAZ4NAZnLAAEuAZpJAABwAZxRAZsTAAA2AZwPAZvhAAEUAAF0AAAcAZ3hAZ2PAZ1TAAHKAAAUAAAcAAFqAaGRAZ7XAACGAZ9TAAA2AaFLAaAJAAAAAaEPAaDhAAEUAAFwAAAcAABWAaShAaRPAaKTAAHKAaMXAAGIAaQJAaPLAAAAAABWAACCAAAcAAFqAa_PAaqRAaXXAACGAahNAaaJAABwAagTAadLAAFQAafhAAEUAAEEAAAYAapLAaoTAalJAAAUAanhAAEUAAFwAAAYAACyAa-hAa1JAauNAABwAa0TAaxLAAHEAazXAAGIAACyAAAYAa9LAa8TAa5NAAGYAa7XAAGIAACCAAAYAADqAAFqAAAcAcSRAbpJAbENAABwAbGXAACGAbaPAbRLAbKTAAAUAbQFAbNBAABcAbPhAAEUAAC2AAAYAbZFAbYTAbVBAABUAbXhAAEUAAC2AABWAACyAboBAbjFAbihAbfLAAD4AbhTAAIQAABWAADOAbnLAbmTAAAUAAAYAACyAAAcAbrXAACGAcRNAb-LAbvTAAFQAb3PAb2FAbzBAAFWAb1hAAEUAAC2AAAYAb9BAb8FAb7hAAB4AADOAAAYAAAcAcIhAcHTAcGFAcDBAAIQAcFPAAEUAAAcAAAAAAGMAcQPAcPBAcOFAcNTAABUAAGMAAAAAAC2AADOAADIAAAwAdFBAcgDAcfPAcYXAADCAcahAAISAccRAAAGAcejAAIMAAEWAAC4AdERAcjjAAIMAdDPAcmXAACGAc0NAcpJAABwAcvLAcsFAAFWAcuTAAFQAAAYAczFAcyTAABUAAGMAAAAAc8FAc7JAc4LAABcAc6TAABUAABWAADIAdCJAdBLAdATAAAUAAAYAACyAADIAAC4AAAwAABAAiIdAg7PAfmBAedDAd0jAdNhAAC2AdPXAAHaAdhFAdYLAdTNAACIAdVJAAAAAdXRAAAGAACCAdaTAABUAdgNAddJAAFUAdfRAAAGAAAUAABWAdrNAdqTAdlLAAHyAdnJAAFUAdpRAAAGAADqAAAYAdzLAduRAAAGAdyJAdxTAAEyAAAYAACCAACyAechAd3RAAAGAeJJAd6NAAGUAeCFAd9LAAAAAd_TAABUAeBXAAGIAABWAeITAeFLAAEyAeHXAAGIAACyAAAYAeTFAeMTAABUAeSLAePNAAB4AeRXAAGIAACCAAAUAebLAeaTAeXNAAGYAeZXAAGIAACCAAAYAADqAAA8AflRAe-jAetNAeiJAAFUAeoLAelTAADiAenFAAIgAAAYAesFAerTAABUAAGMAAAAAevXAAC-Ae3FAeyTAABUAe2JAe1LAABcAABWAADIAe9JAe8LAe7TAAAUAAAYAACyAADIAfkhAfRFAfILAfDNAAB4AfFJAABcAfHXAAGIAADIAfKTAABUAfQJAfNNAAGKAfPXAAGIAABWAAGMAfbJAfUNAAGKAfaTAfXLAAAUAfZXAAGIAACyAAAYAfjLAfiTAffNAAGYAfhXAAGIAADIAAAYAAAAAAA8AAAwAg6RAgPjAf8JAfrNAAFUAftXAAC-Af1TAfwLAAAUAf0DAfzFAAA2AACyAAAuAf7FAf6DAf5LAAAAAABWAAAuAAAYAf-XAAC-AgONAgHLAgCTAADiAgGDAgFFAACIAAAYAAAuAgNDAgMFAgLTAAA2AAGAAABoAAAuAAIYAg5hAgkJAgTNAAGKAgjDAgcFAgXLAAAAAgZTAAA2AgbXAAGIAABWAgiTAgfLAAAUAghXAAGIAACyAAAYAAAuAg4DAgvFAgoTAAA2AguLAgrNAAH-AgtXAAGIAAIYAAGAAg3LAg2TAgzNAAGYAg1XAAGIAAIYAAAYAABoAAAuAAA8AAHIAiHDAiGBAiFRAhehAhBXAADAAhPNAhEJAAGUAhKLAhHTAAHAAhJFAAB4AAAYAhOFAhNTAAA2AAE-AAGEAhXFAhSTAAA2AhWJAhVLAAAAAABWAABuAhdLAhcJAhbTAAAUAAAYAABuAACyAiEjAhxJAhiNAAFUAhqFAhlLAAAAAhnTAAA2AhpXAAC-AABWAhwTAhtLAAAUAhvXAAC-AACyAAAYAh7FAh0TAAA2Ah6LAh3NAACIAh5XAAC-AABuAAE-AiDLAiCTAh_NAADiAiBXAAC-AABuAAAYAAGEAAA8AAAiAAAcAAC6AiQRAiPPAiOBAiNDAAAGAABqAABAAAC4AAAkA6LdAogbAi_ZAiWjAAD0AiYhAABQAisPAijBAicVAAC4AieHAABAAigDAAAuAiiRAAAiAAAwAilVAAC4AinRAAAiAirHAiqDAABqAAC2AAFqAi2BAi1RAiwVAAAkAiyHAABAAi0DAAAuAADOAAAyAi-RAi5VAAAkAi9HAi8DAABqAAC2AAAcAAAyAjBjAAD0AmphAkQBAjNPAjGDAAGaAjIHAABCAjKVAAA6AjMRAAEUAAAwAjPDAAGaAjRHAABCAj5VAj4XAjVRAAAkAjnNAjYnAAAaAjgFAjbLAABmAjdJAAEoAjfTAABeAAAUAjiJAAEoAjmLAjlTAABWAAA2AAAAAjvFAjuJAjrLAAD4AjtTAABeAAE2AAFyAj3LAjynAAAaAj2JAj1TAADwAAA2AAFyAAF4AAByAkPRAkAJAj_XAj-nAAEQAAHgAAByAkONAkHTAkGXAkFnAAEQAAHgAAByAkNFAkMXAkLnAAEQAAHgAAByAAAYAAHeAAAwAloPAkTRAAEUAk9DAkWVAAA6AkYHAABqAksJAkjFAkcLAAAAAkgNAkfXAAGyAAGGAkiTAAHKAAF-AknNAkmXAAGyAAGGAkrLAkqTAAHEAAAYAAE4Ak8NAk1FAkwTAAHKAk0LAkzXAAHUAAGGAAAUAk7LAk6TAk5XAABWAAGGAAAYAADqAAHMAk_VAAA6AlnHAlUFAlLJAlELAAD6AlGTAAGeAlKNAlJXAAGyAAGwAAG0AlTNAlOTAAGeAlSLAlRXAADcAAGwAAAUAAHCAleJAlZNAlYXAAGyAAGwAldLAlcTAAHEAAA2AAE4AlmLAllNAlkTAljXAABWAAGwAAA2AAHCAAAAAAAwAmQDAmNVAmMXAltRAAAkAl7JAlwNAAEoAl2TAlzFAADmAl1LAADwAAE4Al6FAl5LAAAAAAE2AABUAmDFAl-TAADmAmCLAmBNAAEsAAFyAAAUAmLLAmGnAAAaAmKNAmJTAABWAABUAAFyAABcAAByAmPHAABqAAAcAmoRAmTVAAAkAmnHAmaJAmZXAmYnAAEQAAIKAAByAmmNAmlnAmgTAmfXAAEQAAByAmkFAmjLAAAMAAEyAABUAAIKAAHCAAAcAAAGAn3RAn2nAmtVAAAkAnPHAmwDAABqAnGNAm7LAm0TAAIkAm2FAAAMAm6PAm5BAAEaAAC2AACYAm9JAAImAnFBAnAPAAEaAnEFAnDTAACmAAFAAAAAAAC2AnOJAnJXAAEQAnNPAnMBAAEaAAC2AAByAAEcAnRXAAEQAn1PAn0BAnnNAneTAnXLAAIkAnZDAAAGAnbFAABUAndJAAImAAAAAnmFAnhJAAImAnjDAAAGAnlLAAIiAAGMAAAYAnzJAnuFAnrLAABcAntTAABUAABWAnyLAnxTAAAUAAAYAACyAAEcAAGGAAByAAEYAoTDAoSXAoHJAn-VAn9nAAAaAAEYAoAHAABqAoGBAoFPAoEnAAHQAAEYAAAyAAFqAoRPAoQnAoLVAAAaAoNBAAHQAoPHAABqAAFqAAEYAAAyAAFCAofBAoePAodXAocnAoZVAAAaAobHAAEgAAAwAAEYAAFCAAAyAAC2Ax8ZArbVAp6RAoljAAA4AonhAABQApPDAoqPAAC4ApOXAotnAAAaAo9JAowNAACCAoyBAACsAo4FAo1LAAAAAo3TAAA2AAE8Ao8LAo7TAAAUAABUAAE6Ao_BAACsApHFApCTAAA2ApGLApFNAACAAABwAAFAApNLApMNApLTAABWAABUAABwAAEEAACeApRPAAC4Ap5XApmNApVnAAAaAplBApeFApZLAAC0ApbTAAFYApdJAACCAAFAApgJAACCApkLApjTAABWAACYAAAAAAC2Ap4BApvFApqTAAFYApuJAptLAADoAAE8AABwAp3LApynAAAaAp2JAp1TAAAUAACYAABwAAFcAAC2AACeAp8PAAC4AraXAqrBAqAhAABQAqUTAqDFAAFYAqFnAAAaAqTjAqIDAACoAqOJAqLLAACSAqNNAAFSAAFcAqSLAqRNAABWAABwAAAAAAAyAqqjAqfNAqYJAAFSAqaDAACoAqeFAqdLAAC0AAAUAAA2AqhDAACoAqpLAqknAAAaAqoFAqnJAADgAABwAAA2AAFQAAAyAqtnAAAaArZDArEFArBjAqyHAABEAq6JAq1LAAAAAq3NAAFSAq5TAAFOAAFQArANAq9LAACKAq_TAAFOAAAUAABwArDhAABQAAAyArQLArPTArMJArJjAACSArLhAABQAAAyArONAABWAABwAABUArYJArXNArUjAAFSArWhAABQAAAyAAFWAABcAAAGAACGAuBHArehAABQAs0jArhDAABEAsLRArkPAADUArmBAABAAr-NArzFArsLArrXAAC8AADCAruTAAFIAryJArxXAACCAADCAAEyAr9TAr4JAr3XAACCAADCAr8LAr7XAABWAADCAAAAAABUAsKJAsFFAsCTAAFIAsELAADYAAE0AsJLAsITAAAUAABUAAFcAABwAsNBAABAAszXAsiFAsZNAsYPAsTLAADWAsVJAAGuAsXTAADyAAAUAAAGAshJAscLAADYAsgTAsfPAADyAAAGAAFQAABwAssLAsrTAsmNAABWAsqJAspPAAGoAAAGAABwAAA2AsyJAsxNAswPAAGuAAAGAAFcAAAAAACGAtePAs3BAABAAtdDAs6RAADuAtMFAs9TAADyAtFLAtAJAAAAAtENAtDXAADWAACGAABwAtLNAtKJAtJXAAH0AACGAAAUAAFQAtWLAtVTAtQJAAHiAtUNAtTXAABWAACGAABwAAFoAtcNAtbJAtaXAAH0AACGAAEEAAE6AAC2AtgBAABAAuADAt_RAt-XAtxTAtmFAAA2AtsLAtpJAAAUAtrNAABWAABwAtwJAtvNAACCAAE6AAEEAt9FAt4LAt1NAACAAt3JAAAAAABwAt8JAt7NAACCAAE8AAFAAABUAACeAAAyAAC2AwpDAuEhAABQAu6jAuLRAuIPAADUAuKBAACoAAAcAulJAuOBAACoAuaFAuZPAuSLAAAAAuWNAuVXAAGuAACGAuYTAAHWAAFQAAAcAukPAufNAueXAAGuAACGAujLAuiTAAGoAAAYAAHSAAAcAu5NAuoBAACoAuyFAuxPAusTAAHWAuwLAuvXAAHYAACGAAAUAAAcAu4LAu3TAu2XAABWAACGAAAYAADqAABwAwGBAvhPAu-RAAAGAvQFAvBTAABUAvJJAvELAAAAAvINAvHXAADEAACGAAFQAvPNAvOLAvNXAACMAACGAAAUAABwAvaLAvZTAvUJAAEyAvYNAvXXAABWAACGAABwAAAYAvgNAvfJAveXAADEAACGAADqAAHSAwFRAv0FAvlTAAA2AvtJAvoLAAAAAvsNAvrXAACCAACeAAE8AvzNAvyLAvxXAACAAACeAAFAAABwAv-LAv9TAv4JAAAUAv8NAv7XAABWAACeAABwAAAYAwENAwDJAwCXAACCAACeAAG-AAIAAAAyAwoRAwXFAwWXAwLTAAA2AwRLAwOJAAAAAwQNAACAAABwAwVJAwUNAACCAAF6AAF0AAFsAwhLAwgXAwfTAwcJAAAUAweNAABWAABwAAAYAAFsAwnNAwmJAwlXAACCAAFsAAEEAAE6AAFqAx7RAwshAABQAxQPAwvjAADUAxPXAxOBAw_FAw0TAABUAw6JAw3LAABcAw5NAACCAAGOAw-LAw9NAACMAABwAAGMAxHJAxCNAACCAxGLAxFTAAAUAAAYAAFcAxNLAxMNAxLTAABWAAAYAABwAAAAAAC2AADGAx6jAx5BAxmFAxdJAxWLAADgAxYTAAIaAxcNAxbXAACCAADGAAGOAxlNAxgTAAIaAxkLAxjXAADQAADGAAGMAABwAxyNAxxTAxsJAxrXAACCAADGAxwLAxvXAABWAADGAAAAAAAYAx4LAx3JAx2TAAAUAAAYAABwAAFcAAAcAADOAAAwA2WPA0xBAzUhAyBHAABCAyDVAAA6AytDAyGRAAAGAycJAyTFAyKjAAC2AyMLAAAAAyQNAyPXAADEAACGAySTAABUAAFQAyXNAyWXAADEAACGAybLAyaTAAEyAAAYAAHSAysNAylFAygTAABUAykXAyjLAACMAAAUAACGAyrLAyqXAypTAABWAAAYAACGAADqAABwAzTRAzCFAy5JAyyLAABcAy0TAABUAy4NAy3XAACCAADGAAGOAy7TAABUAzBNAzALAy_XAACMAADGAAGMAABwAzSTAzLJAzGLAAAUAzKNAzJXAACCAADGAAFcAzRNAzQLAzPXAABWAADGAAAAAABwAAAYAAAwA0wjAzdVAzcnAzZRAAA4AzbXAAAaAACGAAEYAzlHAzgRAAIeAzkXAzjnAAEgAAEYAACGA0FDAzoRAAAGA0EXAz3JAzsNAADEAzyFAzvLAAAAAzxTAABUAAFQAz2LAz1TAAEyAAAYAAHSAz_FAz-NAz7LAACMAz9TAABUAAAUAABwA0DLA0CnAAHOAAEYAADqAACGA0bFA0aXA0RNA0KLAACMA0OJA0NRAACCAAAwA0QTAABUAAGMA0TTAABUA0ZLA0YJA0XRAABcAAAwAABwAAGOAADGA0vRA0oNA0nTA0iJA0hXAACCAADGA0mLA0lXAABWAADGAAAAAAAYA0uLA0tJA0sTAAAUAAAYAABwAAFcAAAwAAA8A2VDA1mRA05VA02jAAA4A04hAAA6AAA8A0_HA08hAAGcA0-jAABEAAA8A1PJA1OXA1DNAACCA1JLA1GTAAAUA1IFAAAAAAAYA1NFA1MTAAA2AAF-AAE4AAGGA1lNA1eFA1TTAAA2A1ZhA1YLA1XXAACAAAGGAAGAA1dLA1cXAACAAAGGAAGAA1kLA1jTA1iXAABWAAGGAAAYAABoAABwA2UXA1tVA1qhAAA6A1snAAAaAAEYA2THA2AFA19hA1yTAAGeA14NA11LAADcA13JAAHwAAAUA18JA17LAAAAAAFQAABwA1_jAABEAAA8A2CjAABEA2ShA2LJA2KTA2HLAAHuA2JNAAHwAAE4AACEA2RLA2QNA2PTAABWAACEAABwAABoAAA8AAHIAACGAAAuA6KRA41DA3CVA2bjAAA4A3BhA3AXA2fnAAAaA2vJA2iNAACCA2kBAAB8A2qFA2nLAAAAA2pTAAA2AAE2A2uLA2tTAAAUAABUAAE4A2xBAAB8A25FA20TAAA2A24LA23NAACAAABwAAE-A2_LA2-NA29TAABWAABUAABwAABoAAByAAA8A3uHA3FjAABEA3thA3sXA3JnAAEGA3bJA3MNAACCA3ULA3PFAAAAA3RBAABCA3TTAAAUAABUA3WBAABCA3aFA3ZTAAA2AAE2AAE4A3dBAABCA3lFA3kNA3hLAACAA3jTAAA2AAE-AABwA3rLA3qNA3pTAABWAABUAABwAABoAAByAAA8A40BA4VhA4EJA37FA30LAAAAA32TAAA2A36NA35XAACCAAByAAE2A3_NA3-XAACCAAByA4DLA4CTAAAUAAAYAAGCA4UNA4NFA4MXA4JLAACAA4LTAAA2AAE-AAByA4TLA4SXA4RTAABWAAAYAAByAAGEAABwA4lJA4kXA4ZNAACCA4fLA4cFAAAAA4eTAAAUAAAYA4jFA4iTAAA2AAE2AAGCAAByA4zNA4uLA4tXA4qTAABWA4sFAACAAAAYAAByA4yFA4xTAAA2AAE-AAGEAABwAAAcA6JBA5cVA45jAAA4A5bhA5aXA49nAAAaA5LFA5ELA5BJAAB6A5DNAABmAABwA5GTAABeA5KJA5JNAACCAAE2AAE-A5TJA5ONAACCA5SLA5RTAAAUAAB0AAFcA5ZLA5YNA5XTAABWAAB0AABwAAAAAAByAAA8A6IHA5fhAABCA6HjA50FA5rJA5kLAADYA5mTAAFIA5qNA5pXAACCAAByAAE2A5zNA5uTAAFIA5yLA5xXAAC8AAByAAE-AABwA6ANA5_TA56JA55XAACCAAByA5-LA59XAABWAAByAAAAAAB0A6GLA6FJA6ETAAAUAAB0AABwAAFcAAA8AAC6AAAuAAAiBH9VA_-HA7pRA6QDAAAwA6mBA6TjAAA4A6VhAABCA6fbA6YZAAHIA6enA6bPAAAcA6dXAAAgAAByAAEYA6hPAAAcA6lXA6knAAAgAAEOAACaA6ojAAA4A7MZA6tbA6shAABaAAC2A67XA6yNA6xnAAAgAAEOA62FA61nAAAgAAEOA66LA65nAAAgAAEOAAEuA7LPA7AFA6_hAAA6AAC2A7ENA7DhAAA6AAC2A7KLA7JJA7ITAAAUAACWAABwAAEuAACiA7onA7VNA7QXAAAgA7UPA7ThAAA6AAC2AAByA7nJA7eFA7ZXAAAgA7dPA7chAAA6AAC2AAByA7mLA7jPA7ihAAA6AAC2A7lXAAAgAAByAACwAAG8AAIKA9rPA7sBAAAcA8eDA7vhAAA6A8XZA7ybAAC6A8WXA8FNA72jAABEA7-TA75LAABWA77FAAAYA79JAADIAAEEA8EFA8BLAACyA8DJAADIAAAUAAFoA8VJA8OTA8JFAAAYA8LLAAGMA8NjAABEAAE6A8ULA8RjAABEA8TFAAAAAAFoAAFQAABwAACGA8dnA8ajAABEA8cXAAAgAAFCAAEYA9UZA8lbA8ihAAA6A8kjAAG6AAC2A9TXA88FA8pTAAAYA8zNA8sLAACyA8yJA8vjAAFSA8xhAAA6AAC2AAAUA81nAAAgA87JA86LA85jAADYAAEOAAFQAABwA9INA9FjA9AJAAFSA9ELA9DTAABWAAA2AAAAA9HhAAA6AAC2A9SLA9LnAAAgA9RJA9QjA9PTAACSAAA2AAEOAABwAAEuAACGA9qXA9bNA9YnAAAgA9ahAAA6AAEYA9pJA9iFA9fhAAA6A9hnAAAgAAEYA9oLA9lhAAA6A9nnAAAgAAEYAACwAAG8AAGwA_tXA-YNA9_jA9wJAAFSA92FA9zLAACyA91TAAAYAAAUA94DAABEA9-BA99TA98LAABWAAAAAAA2AAAGA-XhA-CBAABCA-OFA-FnAAAgA-NDA-IJAADIA-MZA-LbAABGAAEOAAIcAAAGA-WDA-RJAADIA-VLA-UTAABWAABUAABcAAAGAAAyA_SZA-vbA-gBA-dhAABCA-fjAAA-AAAyA-uDA-pTA-kFAAAYA-mhAABGA-ojAABEAAAyA-rhAABGA-tjAABEAAAyAAAGA_DTA-yFAAAYA-6LA-5JA-2jAACSA-4nAAAgAAEOAABwA_CDA_BBA--jAABEA_AnAAAgAAEOAAFWAAEuA_RLA_OjA_HDAABEA_NBA_MJA_LFAADYAAA2AABwAAAGA_QnAAAgAAEOAAFQA_gLA_fJA_cjA_XDAABEA_ZFAADYA_bTAACSAAA2A_enAAAgAAIcAAFyA_kFA_jTAAAYAAE2A_sBA_rDA_ohAABCA_qjAABEAAAyAAF2AACwA_9bA_8ZA_1BA_yjAAA-A_0hAABCAAAyA_7DA_4jAABEA_6hAABGAAAyAAAGAAByAACGBCqRBBhBBAUDBADhAAB8BAFPAAAGBAHjAAA4BAPbBAKZAAAuBAOnBANXAAAgAAByAAEYBATXBASnAAAgAAEOAACaBBgbBA7ZBAYjAAA4BAaPAAAiBAchAABaBA6XBArNBAgJAACCBAmLBAjTAABWBAlFAAFaAACYBAqFBApTAACEAAFAAAAABAzFBAyJBAvLAABoBAxTAACEAAHkAABkBA5LBA4JBA3TAAAUAACYAABkAAACAAH4BBdhBA-PAAA6BBcXBBNNBBCJAACCBBILBBFTAABWBBHFAABmAADyBBMFBBLTAABeAAHiAAAABBVFBBQTAABeBBUJBBTLAAB6AAE2AABkBBbLBBaJBBZTAAAUAADyAABkAAACAAByBBfjAAA4AAD2AABqBCpZBCCbBBlPAAAiBBnhAABaBCBXBB4NBBrJAACCBBtjAAA4BBxLBBwnAAAgAAEABB3DBB2FBB1TAAA2AAFAAAEEAAC2BB8TBB7nAAAgAAEABCALBB_nAAAgAAEAAAAIAABMBCoDBCFjAAA4BCnnBCIXAAAgBCmPBCZFBCSJBCNLAAAABCPNAAFiBCRTAAA2AABWBCYNBCVLAAFmBCXTAAA2AAAqAABwBChLBCgTBCdJAAAUBCfNAAAWAABwAAFkBClJBCkNAAFiAAACAAD6AABMAAEOAABqAABABHkXBERPBDMNBCvhAAA6BCxnAAAgBDLZBDEbBDDBBC2DAAAuBC4JAABuBC-FBC7LAACMBC9TAABUAAAUBDCLBDBTAABWAAA2AAAAAAEABDKjBDJDBDIBAACOAAEAAABqAAEOAAEYBDwDBDbBBDQjAACOBDYbBDTZAAAuBDVhAAA6BDXnAAAgAAEYBDanAAAgAAEOBDvZBDibBDfhAAA6BDhnAAAgAAEABDknAAAgBDuJBDpLBDohAAA6AAEABDtTBDshAAA6AAEAAAFQAABwAABABEQbBEJZBD0hAAA6BEIJBD_TBD4LAAE-BD8BBD7FAABUAAACBD-jAAG6AAC2BEHFBEEBBEDLAABoAABiBEGjAAG6AAC2AAA2AABkBEPBBEMhAAA6BEOnAAAgAAEYAABAAABqBG_ZBGCbBFLBBEWDAAAuBE2TBEnNBEaLAABWBEgjBEdJAAFSBEfFAAGiAAAABEmhBEjFAABeBElJAABOAAAAAAAyBEtFBEqhAABeBEsjAAGiAAAyBE1JBE0LBExhAABIBEzjAACSAAAyAAACAABkBFKFBFBJBE6LAABoBFANBE9jAAFSBE_hAABOAAAyAABiBFJLBFINBFFhAABmBFHjAAGmAAAyAABkAAAUAAA2BFrTBFcNBFXhBFQJAABOBFSLAABWBFWDBFVFAABKAABcAAAGBFbjBFanAAAgAAEAAAAyBFqJBFlhBFgLAABIBFkDBFjFAABKAAACAAAGBFpjBFonAAAgAAEAAAAyAAAEBGBDBF4LBF3FBF0hBFxNAABYBFzJAAAAAAAEBF2nAAAgAAEAAABUBGANBF_JBF8hAABOBF-jAAFSAAAyAAAUAAAIAAAGBGkNBGTTBGSBBGPjBGIJAAFSBGKLAABWBGODBGNFAAFOAAD6AABqBGRnAAAgAAEOAAEaBGjFBGiBBGdjBGYJAAFSBGcDBGbLAACKAAAUAABqBGhhBGgnAAAgAAEOAAAyAAEaAACmBGyLBGxJBGwDBGpFAAAABGvTBGsjAACSBGunAAAgAAEOAACmAABqAABwBG-TBG9FBG8BBG7DBG4jAAFOBG6nAAAgAAEOAABqAAEaAAACAAFQBHjDBHiBBHfhBHQNBHFJAAIWBHLFBHILAABmBHKTAABeAAAUBHPLBHOTAABWAADyAAIUBHeJBHXFBHUjAAC2BHWnAAAgAAIcBHdTBHajAAC2BHcnAAAgAAIcAADyAAFyBHhnAAAgAAEYAABAAADuBH8bBHxZBHwDBHpBAAAuBHvPBHshAAA6BHujAAG6AAH6AABMAABgBH7PBH0hAAA6BH6BBH5jBH4DAACOAABgAAFCAABAAAByAACGBRHHBRGXBN7RBJQDBIPPBIEBAAAGBIGhAAGcBIInAAEGBIOZBILbAAAiBINjAABEAAEOAAEYBItTBISFAAA2BIUnAAEGBIsZBIpbBIYBAAAuBIahAABGBIiLBIdJAAAUBIfNAABWBIhjAABEAAGqBIoNBIlJAACCBInjAABEAAEEAACQBIrjAABEAAEOAAC4BJPZBIwjAABEBJEbBIzBAAAuBJDFBI8LBI3JAAAABI5NAACABI7hAABGAAGqBJCNBI_JAACCBJBhAABGAAFAAAB2AABUBJINBJHnAAEGAAEOBJOJBJNLBJMnAAEGAAEOAAB2AABwAAC4BLUBBKJPBJyFBJVTAABUBJjLBJYNAACMBJaJAABcBJibBJdZAAAiBJfhAABCBJhnAAEgAAEYAABwBJljAAIeBJvbBJuNBJpZAAAiBJrhAABCBJtnAAEgAAEYAAB2BJxnAAEgAAEOBJ8bBJ1jAAIeBJ3ZAAAiBJ5hAABCBJ7nAAEgAAEYBKCNBJ_jAAIeBKBnAAEgAAEOBKILBKFjAAIeBKHnAAEgAAEOAAEuBKLhAABCBLTZBKwbBKfFBKQTAACEBKYLBKTNAAFaBKVJAABoBKXjAAA-AAGqBKeNBKbJAACCBKdjAAA-AAFAAAB2BKhjAAA-BKpJBKkNAACCBKoLBKnTAAAUAACYAAIOBKvLBKuNBKtTAABWAACYAAGqAAAABLCNBLBjBK6FBK1LAAC8BK3JAACCBK5TAAFIAADwBK8JAACCBLALBK_TAABWAADmAAAAAADSBLSjBLLFBLKJBLHTAAFIBLJLAADYAAB2AABwBLRLBLQJBLPTAAAUAADmAABwAAEuAADSAAC4BMwNBLxjBLkFBLZLAAC8BLbJAACCBLdTAAFIBLjZBLiPBLhbAAAiAADwAAEyAAIEBLmJAACCBLqTBLpLAABWAAAABLwZBLvPBLubAAAiAADmAABUAAFYBMdZBMIPBL1bAAAiBMBFBL6LBL5hAADcAAC2BL8JAACCBMATBL_hAAGeAAC2AADwBMDJAACCBMHLBMGTAABWAADmAAAABMcbBMTTBMMLAABWBMQFBMPhAAFKAAC2BMSJAACCAAAABMbFBMWJAACCBMaLBMZnAAAMAAIGAAEyAABUAADMBMvnBMoTBMhLAABWBMnbBMkFAAF8BMmJAACCAAAAAAAuBMuFBMrLAAAMBMtJAACCAAIEAAFYAAIKBNiZBNJbBM0PAAAiBNIJBNDFBM8TBM5jAAFIBM7hAAFKAAC2BNCLBM_jAADYBNBhAAD8AAC2AAB2BNHLBNGTAAAUAABUAACQAAIIBNhPBNaFBNZJBNSTBNPjAAFIBNRhAAGeAAC2BNYLBNVjAADYBNXhAADaAAC2AAB2AABwBNgLBNfJBNeTAAAUAADmAABwAAEuAADMBN6JBN1FBNqjBNnTAAFIBNpLAADYAAB2BN0nBNzPBNuTAAF8BNyhBNxLAADaAAB2AAC2AAC4AAIKBN5LBN4TAAAUAAFYAACwAAG8BPpNBPWPBOVBBOAnAAEgBOChAABCBOUZBOTbBOGDAAAuBOIJAABuBOOFBOLLAACMBONTAABUAAAUBOSLBORTAABWAAA2AAAAAAAkAAEYBO9DBOYjAABEBO8bBOrZBOiFBOdLAAFeBOfTAAB0BOhJAABuAAAUBOkJAABuBOmhAABGBOqLBOpTAABWAAFoAAEEBO7hBO0FBOvLAADcBOxTAAGeBOzJAAHwAAAUBO2JAAHwBO6LBO5TAABWAAFYAADoAAEWAAAkBPVZBPUbBPBJAABuBPPFBPIhBPFLAADcBPHTAAGeAAAUBPOnBPLLAAAMBPNTAAF8AAAUAAGWBPTLBPSTAABWAAA2AAAAAAAkAACsBPoZBPfjBPaDAABEBPeBBPdbAAA-AAAkAAAGBPnbBPmhBPjDAABGBPlBAABCAAAGAAAyAAAkAAC4BRFJBQIDBPtjAABEBQHbBP2ZBPxhAABGBP1PBP0nAAH2AAEwAAAyBQGhBQFPBP6BAABCBQAFBP9TAAGeBP_LAAAAAAB2BQELBQDTAAHuAAFYAACwAAC4AAEWAAAkBQoBBQnbBQgZBQNjAAA-BQXFBQQLAABoBQWTBQTPAABUBQVhAABCAAAyAAB2BQfLBQcPBQbTAAE-AAA2BQehAABCAAAyAAB-BQmPBQjhAABCBQlnAAEgAAEYAAC4AAAkBREZBRDbBQ8FBQzhBQuLAAD8BQyTBQxPAAGeAAAGAAB2BQ7jBQ2LAADYBQ6TBQ5nAAF8AAGWAAB2AAC2BRCPBRBTBRALAAE-AAB-AAA2AAAGAAAkAACsAAA0AAEMBVTXBTuRBSrPBRsDBRNBAAAGBRrZBRQbAAAiBReNBRTJAACCBRZLBRWFAACABRYTAABWAAAYBRdFBRcTAAA2AADwAAD6BRqJBRlLBRiTAAAUBRkFAAAAAAAYBRpFBRoTAAA2AAB2AAACAABwAABABSqbBRvZAAAiBSpBBSOhBR_JBR0NAACCBR6FBR3LAABcBR5TAABUAAB2BR-LBR9TAAAUAAAYAAACBSHFBSCTAABUBSGLBSFNAACMAABkAAGMBSNLBSMNBSLTAABWAAAYAABkAAAABScJBSRNAACCBSXFBSULAABcBSWTAABUAAB2BSbLBSaTAAAUAAAYAAACBSoNBSjLBSgTAABWBSiFAACMAAAYBSnFBSmTAABUAAGMAAAAAABkAABAAABqBTtZBTsBBTPbBSwDAAAuBTAFBS5NBS0LAAFaBS2JAACCBS4TAACEAAGMBS_JBS8LAABoBS-TAACEAAB2AABkBTINBTDJAACCBTHLBTGTAABWAAAYAAAABTOLBTNJBTMTAAAUAAAYAABkAAACBTrDBTeNBTTJAACCBTZFBTWLAACABTYTAAA2AADwBTdLBTcTAABWAAAYAAD6BTqJBTlFBTiLAAAABTkTAAA2AAB2BTpLBToTAAAUAAAYAAACAABwAABqAAAcAAC4BVSDBUxBBUwbBTzZAAAuBUvPBUSJBT3NAADEBUFhBT6jAAC2BUAFBT9LAAAABT_TAABUAAB2BUELBUDTAAEyAAAYAAACBURnBUMFBUJLAAAABULTAABUAAB2BUQTBUPLAAEyAAACAAAYAAEYBUuNBUjFBUchBUXjAAC2BUZLAACMBUbTAABUAAAUBUinBUfLAACMBUhTAABUAAAUAAEYBUphBUoLBUnTAABWAAAYAADqBUtjBUsnAAHOAAEYAAEWAAA0AAC4AAAkBVRZBVQbBVPPBVCJBU3NAABuBU9TBU6FAAB0BU8LAAE-AAACBVBFBVALAAAAAAB2AAAYBVONBVJFBVGLAAFeBVITAAB0AAAUBVNLBVMTAABWAAAYAADqAAA0AAAcAAAkAABAAAAwAAEMCIYfBwfdBiuVBZlHBVaXAAEMBXARBVdDAAAwBV_BBVgZAABABVibAAAkBVkPAAAcBVyJBVnNAAA0BVtFBVqLAADqBVsTAAAYAABWBVxLBVwTAAAUAAB0AAFeBV-NBV5TBV2FAAAYBV4LAAB2AAAABV9FBV8LAAACAAE-AAB0AABuBWBbAAAkBW_ZBWEPAAC4BWiJBWHNAAA0BWTFBWOhBWLjAAEWBWNnAAEYAAHOBWQLAADqBWSTAAAYAABWBWbhBWWnAAEYBWaLBWZTAAAUAABUAACMBWhjBWgLBWfTAAAUAABUAACMAAC2BW-NBWxhBWmnAAEYBWsFBWpTAAAYBWrLAAACAAEyBWwLBWvTAAB2AABUAAAABW9jBW4FBW1LAAACBW3TAAAYAAEyBW8LBW7TAAB2AABUAAAAAAC2AADEAAAuBYEPBXDZAAC4BXFBAAAcBXjbBXIDAABqBXWNBXLJAABwBXRFBXOLAAACBXQTAAAYAAAUBXVLBXUTAAB2AAA2AAAABXiJBXdFBXaLAAD6BXcTAAAYAABWBXhLBXgTAADwAAA2AACAAACCBYDDBX0FBXtNBXoLAAACBXqJAABkBXsTAAAYAAAUBXzJBXwLAAAABXyTAAAYAABWAACCBX8NBX3JAABkBX7LBX6TAAB2AACEAABoBYCLBYBJBYATAAGMAACEAACCAAFaAAAuBZEDBYHbAABqBZDZBYKBAABABYmhBYZJBYONAABkBYULBYRFAAAABYTTAAGMAABUBYYTBYXFAAAYAACMAABWBYlNBYgFBYdLAAACBYfTAAAYAAAUBYkLBYjTAAB2AABUAABcAACCBY2JBYvFBYqLAAAABYsNAABkBYuTAAAYAABWBY1TBYyLAAGMBY0NAABkAACMAABUBZCNBY9FBY6LAAACBY8TAAAYAAAUBZBLBZATAAB2AABUAABcAACCAAAiBZkBBZHZAABABZjbBZWNBZLJAABwBZRLBZOFAAACBZQTAAB2AAA2BZVTBZUFAAAYAAAAAAAUBZiJBZdLBZaFAAD6BZcTAADwAAA2BZhFBZgTAAAYAABWAACAAACCAAAiAAAGBZnXAAEMBczRBbGNBZrJAAA0BapDBaKBBZvZAACsBZxbAAAkBZ5FBZ0PAAAGBZ2TAAA2BZ4LAAB-AAE-BaDhBZ8jAAC2BaCLBZ_TAAB2BaBnAAGWAAF8AADYBaJLBaGTAAB2BaIPAAAGAAGeAAD8BaMbAAAkBaUZBaPPAAC4BaThBaSnAAEYAAEgAABCBaojBafFBaYLAAB-BacPBabhAAAyAABCBaeTAAA2AAE-BanLBaiTAAB2BamPBalhAAAyAABCAABUAABoAAA-BbFjBasbAAAkBa-ZBavhAAEWBaxPAAC4Ba9BBa4FBa1LAACwBa3TAAFYAAHuBa8TBa7LAAB2AAAAAAGeAABCBbEhBbBPAAAyBbDnAAEwAAH2AABGAABEBbaPBbJZAAC4BbTjBbMbAAAkBbOhAAAyBbSDBbRBAAAGAABCAABGBbZDBbWBAAAGBbYbAAAkAAA-AABEBccBBb1DBbeZAACsBbgbAAAkBb0JBbnFBbkLAAAABbmTAAA2AABWBbvhBbqnAAGWBbuLBbtTAAAUAAF8AAAMBbzLBbyTAAAUAAGeAADcAABuBcbjBb4bAAAkBcKZBb7hAAEWBcDFBcCJBb_LAADoBcBTAAFYAABWAAHwBcJLBcITBcHJAAAUAAHwAAGeAADcBcUFBcTJBcShBcPLAAEEBcRTAAFoAABWAABGAABuBcaLBcZTBcYJAAAUAABuAAB0AAFeAABEBcynBcxhBcgZAAEYBcibAAAkBcwDBcvJBcqFBcnLAAAABcpTAAA2AABWBcuLBctTAAAUAABUAACMAABuAAAuAABCAAEgBhfDBfcBBeBNBdQZBc5JAAG8Bc_FBc8LAACwBc-TAAFYAAAUBdLjBdCnAAIKBdEPAAC4BdKTBdHhAAC2BdJLAAB2AADaAAF8BdPTBdOLAAB2AADYAAFIBdqbBdTPAADMBdbFBdWLAAEuBdYJAABwBdaTAADmAAAUBddJAABwBdlTBdgLAAB2BdkjBdjhAAC2AADaAADYBdpjBdohAAC2AAGeAAFIBeAPBdtJAAIIBdzFBdwLAACQBdyTAABUAAAUBd7TBd2LAAB2Bd6jBd5hAAC2AAD8AADYBd_jBd-hAAC2AAFKAAFIAAAiBfBjBeWZBeFnAAIKBeNTBeIFAAFYBeMLBeLJAAIEAACCAAAMBeVLBeQbAAAuBeUFBeTJAAAAAACCAAF8AABWBesPBeZbAADMBejTBecFAABUBeiJBefLAAEyBehnAAIGAAAMAACCBerLBeoFBenJAAAAAACCBeqhAAC2AAFKAABWBfAbBe1FBe0JBexLAAAABezTAADmAABWAACCBe9LBe8JBe5TAADwBe7hAAC2AAGeAACCBe_hAAC2AADcAAAiBfPFBfOJBfLTBfGZAAFYBfIPAABUBfKbAADmAAAiBfNLAAAAAABWAACCBfbLBfaJBfZTBfUZAAIEBfWPAAEyBfYbAADwAAAiAAFIAACCAAC8BgoPBgnhBfgZAAC4BgEbBfzNBfkjAADSBfsFBfnLAAEuBfpJAABwBfrTAADmAAAUBfuJAABwBfyTBfxLAAB2AADYAAFIBf1jAADSBf9FBf8JBf5LAAAABf7TAADmAABWAACCBgDLBgCJBgBTAADwAAFIAACCAAC8BgWFBgVjBgOJBgJLAAAABgLNAAGqBgNTAACYAABWBgUNBgRLAAIOBgTTAACYAAAUAACCAAA-BgmTBgfLBgaNAAB2BgeJBgdjAAFAAAA-AACCBglNBgkJBgjjAAGqAAA-AABoAAFaAACEAABCBhAFBg3bBgyNBgtLAAEuBgxjBgwnAAEOAAEgAAIeBg2jBg1nAAEOAAEgAAIeBg_jBg-ZBg9hBg8nAAEYAAEgAABCAAAiAAIeBheTBhRLBhQjBhHbBhGnAAEOAAEgBhJNAAB2BhPZBhOhBhNnAAEYAAEgAABCAAAiAAIeBhdNBhcJBhVbAABwBhbZBhahBhZnAAEYAAEgAABCAAAiAABcAACMAABUBihPBiETBhjZAAC4BiDjBhwbBhtNBhoJAABwBhqLAAB2BhsnAAEOAAEGBhvnAAEOAAEGBiCBBhzFAABUBh7LBh2NAAB2Bh6JBh5hAAFAAABGAACCBiBJBiANBh_hAAGqAABGAACAAAAAAAAuAABEBigFBifnBiIZAAC4BiMbBiLjAAEOAABEBieBBidhBiWLBiRNAACQBiVJBiUjAAEEAABEAACCBicJBibNBiajAAGqAABEAABWAAAUAABGAAAuAAEGAAA2BitBBishBirnBimZAAEYBiqbBipjAAEOAABEAAAiAAEGAAGcAAAGBquHBoDRBjKXBizbAACGBi_ZBi2PAAByBi-hBi5BAABABi7jAAFCBi9DAABgAACOAAA6BjBDAABgBjJBBjEPAABMBjIhBjHjAAH6AAG6AAA6AAAuBmePBjxZBjODAADuBjQBAABABjUhBjTnAAEYAAAgBjkNBjXJAAFyBjfFBjaTAADyBjejBjdnAAIcAAAgAAC2BjjjBjinAAIcAAAgAAC2BjwJBjrFBjoLAAIUBjqTAADyAABWBjvLBjuTAAAUAABeAABmAAIWBkvbBkONBkBLBj2TAAFQBj4FAAACBj6BAAEaBj8DAABqBkAjBj_nAAEOAAAgAAFOBkDJAABwBkFDAABqBkNFBkITAACmBkMjBkLnAAEOAAAgAACSAAAABkgTBkRFAACmBkTBAAEaBkZjBkWhAAAyBkYnAAEOAAAgBkfJBkcDAABqBkeLAAAUAACKAAFSBkiBAAEaBkmjBklnAAEOAAAgBkuJBktLBkqDAABqBksFAAD6AAFOAABWAAFSBlnBBlITBkzDAAAGBk9LBk2NAAAIBk4JAAAUBk8hBk7jAAAyAAFSAABOBk_FAABUBlDhBlCnAAEAAAAgBlHNBlGJAAAEAAAAAABYBlYNBlLJAAAEBlRhBlOjAAAyBlQnAAEAAAAgBlXLBlUDAAAGBlWFAAACAABKAABIBlehBlbjAAAyBldnAAEAAAAgBlmJBllLBliDAAAGBlkFAABcAABKAABWAABOBmdDBl-TBlrFAAA2Bl1JBluLAAAUBlwNAABkBl0hBlzjAAAyAAGmAABmBl9LBl4NAABiBl8jBl7hAAAyAABOAAFSAABoBmONBmJFBmCJAABkBmELAAACBmIhBmHjAAAyAACSAABIBmNhBmMjAAAyAAGiAABeBmcLBmXjBmShAAAyBmWFBmVJAAAAAABOAABeBmbJBmaFAAAAAAGiAAFSAABWAAAuBnkNBnBDBmibAABqBmqZBmlBAABABmphBmonAAEYAAAgAAA6BnAhBmtJAABkBm3TBmwFAAA2Bm0BBmzjAAC2AAG6Bm2LAABiAABoBm_LBm8BBm7jAAC2AAG6Bm-FAAACAABUAAE-AAA6BnXBBnEZAABABnSbBnRnBnIJAABwBnOLBnLTAAFQBnNhAAEAAAA6BnQhAAEAAAA6AAAgBnWhBnVnAAEAAAAgAAA6BnjjBncbBnbnAAEOAAAgBniZBnhhBngnAAEYAAAgAAA6AAAuAACOBoChBoBnBnoZAAEYBnwbBnrjAAEOBntDAABqBnvBAAEAAACOBnyBAAEABoADBn_JBn6FBn3LAAAABn5TAAA2AABWBn-LBn9TAAAUAABUAACMAABuAAAuAAAgAAA6BpNBBoGZAABABoubBoJDAABqBotjBoMnAAEOBosXBoPPAABMBodFBoWLBoTJAAD6BoVNAAACAAFiBoYTAAFkBocJBobNAABwAAAWAAAUBolJBogNAABwBokLBojTAAAqAAA2AAFmBorLBoqNBopTAABWAAA2AAFiAAAAAAAgAAA4BpMPBpLhBoyXAABMBo8NBo5TBo2LAAAIBo4nAAEAAAAgBo7nAAEAAAAgBpKJBpJjBpGLBpBDAAC2BpDFAAEEBpFTAAFAAAA2BpInAAEAAAAgAAA4AACCAABaAAAiBqbDBpQbAABqBp2ZBpVhBpUjAAD2AAA4Bp1PBpYXAAByBpoNBphFBpcLAAACBpeJAABkBpgTAADyAAAUBpnTBpkJAABkBpmLAAE2AAB6AABeBp0JBpvLBpsFAAAABpuTAAHiAABeBpzTBpyFAADyAABmAABWAACCAAA6BqajBqZPBqYhBp7XAAH4BqLNBqEFBp_LAAACBqBJAABkBqDTAACYAAAUBqGJAABkBqKLBqJTAAHkAACEAABoBqXJBqSLBqPFAAAABqRTAAFAAACEBqWTBqVFAACYAAFaAABWAACCAABaAAAiAAA4BqthBqsPBqrjBqkbBqhXAACaBqjnAAEOAAAgBqqZBqnnAAEYBqpXAAByAAAgAAAuAAA4AAAGAAB8BvERBtDPBrCXBqzbAACGBq1ZAAByBq9BBq4DAAAGBq8jBq7hAAAyAABGAABEBrBjBrAhAAAyAABCAAA-BsYNBrfZBrSLBrPFBrIBAACwBrKDAAF2BrOhBrNjAAAyAABEAABCBrRTAAE2AAAYBrUJAAFyBrYjBrXnAAIcAAAgBreDBrdFBrcTAAA2AACSAADYAABEBsDbBrwTBrjLAAFQBrnjBrmnAAEOAAAgBrvDBrqBAAAGBrsJAABwBruFAAA2AADYAABEBsCFBr7LBr0DAAEuBr2BAAFWBr6jBr5nAAEOAAAgAABEBr9JAABwBsBjBsAnAAEOAAAgAACSAAAYBsTBBsGDAAAGBsMTBsLhBsKjAAAyAABEAABGBsSFBsRhBsQjAAAyAABEAABGAAAYBsXhBsWjAAAyAAA-AABCBsyjBsbhAAAyBsxBBsmFBsfDAAAGBslJBsiLAABcBskTAABUAABWAADIBswnBspDAAAGBsvJBssZAAIcBsubAAEOAABGAADIAAAgAABCBtCJBs9FBs8DBs3BAAAGBs5TAAA2Bs7LAAAAAABWAABEBtBLBtATAAAUAAAYAACyAAFSBvDBBuSDBtdZBtIXAAGwBtYNBtLJAAG8BtTFBtOLAACwBtShBtRnAAEYAAAgAAA6BtXhBtWnAAEYAAAgAAA6BtcnBtbhAAEYAAA6AAAgBuNbBtgXAACGBt4FBttNBtkLAAEuBtsnBtnJAABwBtpjAAEOBtrTAAA2AACSAAAgBtxjBtwhAAC2AAA6Bt3JBt0LAAAABt2TAAA2AABWAAFSBuMTBuDNBuCnBt9JAABwBt_LAAFQBuBjAAEOAADYAAAgBuLLBuGJAAAUBuKjBuJhAAC2AAA6AAFSAACyAAAYBuRhBuQjAAC2AAG6AAA6BvChBubZBuWnAAEYBuajBuZXAAFCAAAgAABEBvBbBueXAACGBuwNBuhJAABwBupTBukLAAFQBuojBunFAAFoAAAAAABEBuvFBuuLButjAAE6AABEAAGMAAAYBvAjBu5TBu0FAAFoBu4LBu3JAAAUAADIAACyBu_LBu-FBu9JAAEEAADIAAAYAABWAABEAAC6AAA6AAAcBweDBwJBBwIjBvlZBvKnAAIKBveNBvNJAAG8BvXFBvQLAACwBvUPBvTXAAByAAAgBvWhAAC2AAA6BvdXBvaPAAByBvchAAC2AAA6AAAgBvkXBvhPAAByBvjhAAC2AAA6AAAgBwFbBv4XBvpPAACiBv1FBvyNBvtLAAEuBvvJAABwBvxTAACWAAAUBv0hAAC2AAA6Bv3hAAC2AAA6BwCNBv_FBv8LAAEuBv-nAAEOAAAgBwBnAAEOAAAgBwEnAAEOAAAgBwHhAAC2AABaAAA4BwdjBwchBwTbBwSPBwPXAACaBwRnAAEOAAAgAAAcBwbZBwWnAAEYBwaPBwZXAAByAAAgAAAcAAHIAABCAAA4AAAwCCLbB4wZB0XPBwkRAAAiBx6DBwnBAAAuBxVVBwqHAAC6BxUhBwtjAAA8BxBFBw2NBwxLAAFcBwzJAABwBw1TAAB0AAAUBw4TAAB0Bw-JBw7LAAAABw9XAAByAABWBxAXAAByAACCBxLJBxENAABwBxKTBxHLAAE-BxJXAAByAAC8AAFIBxTLBxSTBxPNAAE2BxRXAAByAACCAAFIAADYAABCBx5jBxYhAAA8BxaXAAByBx4nBxrFBxkJBxfLAAAABxhNAABwBxjTAAB0AABWBxqNBxnLAAFcBxpTAAB0AAAUAACCBxzLBxyTBxvJAAE-BxxNAAE2AACCAABeBx3JBx2NAABwAABmAAB6AAAaAAA4BzuVBzDHBx-BAAAcByehByPJByCNAABwByILByFFAAGEByHTAAE-AAA2ByKXAAByByOTByNFAAAYAACAAABWByRXAAByBydNByYLByVFAAGCByXTAAE2AAA2BycFBybTAAAYAAAUAAAAAACCBywJByhNAABwBypFBykLAAGEBymXAAByByoTAAAYAABWByrXAAByByvLByuTAAE-AAA2AACABy6FBy3NBy0LAAGCBy2TAAAYAAAUBy5XAAByAACCBzCLBzBTBy-NAAE2BzAXAAByAACCAAA2AAAABztjBzGhAAA8BzIXAAByBzsnBzbJBzaBBzTFBzOLAABoBzQNAABwBzSTAABUAABWBzVNAABwBzZLBzYTAAE-AAA2AACAAABCBzrNBzkLBzjBBzgFAAE4BziTAAE2AAA2AABCBzqFBzpBBzoTAABUAAAUAABCAAAAAACCAAEGAABEB0WjBzxhAAA8BzzXAAByB0VnB0GJB0FBBz-FBz5LAABoBz7NAABwBz9TAABUAABWB0ETB0BLAAE-B0DNAABwAACAAAA2AAB8B0UNB0TBB0OFB0LLAAE4B0NTAABUAAAUB0SLB0RTAAE2AAA2AAAAAAB8AACCAAAaAAA4B19BB0aDAAAuB1KRB0dXAACGB1FVB0gHAAHIB00FB0zjB0khAAA8B0sJB0nLAABoB0pNAABwB0rTAACEAABWB0uTAACEB0yLB0xNAAE4AAHwAAHuAABEB04hB03jAAA8AABEB1ETB0_NB08JAABwB0-LAAFQAAAAB1DLB1CJAAAUAAHwAADcAAGeB1JhB1InAAEYAAAaAAA6B14VB1zHB1kJB1PNAABwB1XFB1SLAABoB1UTAAAYB1WXAAGGAABWB1jTB1ehB1bLAAGAB1dXAAGGAACAB1gLAAGAB1iXAAGGAACAAAA2B1mXAAGGB1yNB1tLB1qFAAE4B1sTAAF-AAA2B1xTB1wFAAAYAAAAAAAUAACCB13hB12jAAA8AABEAAGcB18jB17hAAA8AAA6AAA4B3bhB2AjAAA8B3UVB3NHB2uDB2ZFB2GRAAAwB2ONB2JLAAFcB2LJAABwB2NTAAAYAAAUB2QTAAAYB2WJB2TLAAAAB2VXAADGAABWB2YXAADGAACCB2bXAADGB2lNB2kTB2fLAAGOB2hJAABwB2jRAAAwAABcAABUB2tLB2qJB2pTAAGMAABUB2sRAAAwAACCAACMB3MRB2xXAACGB2_JB24FB21LAADqB23nAAEYAAHOB26NAABwB2-LB29TAAAUAABUAACMB3LNB3GFB3DLAAHSB3FTAAAYAAEyB3KLB3JTAAFQAABUAAAAAADEAAAGB3TRB3QXAACGB3SnAAEYAAEgAAIeB3WnAAEYB3aRB3ZXAACGAAAaAAA4B4vHB4uVB4FDB3gRAAAwB3yFB3jTAAAYB3rJB3mNAABwB3oLAAAAB3qXAADGAABWB3xLB3uNAAFcB3wXAADGAACCAAAUB38JB37TB32NAABwB34LAAGMB36XAADGAACMAABUB4ELB4DTB4ANAAGOB4CXAADGAACCAABUAABcB4tRB4YJB4JNAABwB4RFB4MLAADqB4OXAACGB4QTAAAYAABWB4XTB4UXAACGB4WLAAAUAACMAABUB4iFB4fNB4cLAAHSB4eTAAAYAAEyB4hXAACGAADEB4sjB4rLB4oNB4nTAAFQAABUB4qXAACGAADEAAAAAAC2AAAGAAA6AABCB_SVB8tHB6GDB41RAAAwB6FhB5iPB45jAADOB47BAAAcB5PFB5ENB4_LAAFcB5BJAABwB5DTAAAYAAAUB5GTAAAYB5MJB5JLAAAAB5LXAADGAABWB5OXAADGAACCB5ZJB5SNAABwB5YTB5VLAAGMB5XXAADGAADQAAIaB5hLB5gTB5dNAAGOB5fXAADGAACCAAIaAADgB6EjB5lXAADGB5nBAAC2B53FB5wJB5rLAAAAB5tNAABwB5vTAAAYAABWB52NB5zLAAFcB51TAAAYAAAUAACCB6DTB5-JB57LAAGMB59NAABwAACMB6CLB6BNAAGOAACCAABcAABUAADUAABQB8shB73jB6sBB6LRAAFqB6dFB6ULB6PNAAE6B6RJAAEEB6TXAAFsAACCB6WXAAFsB6YTAAAYB6cJB6bNAABwAABWAAAUB6fXAAFsB6rTB6mLB6jJAAF0B6lNAAF6AACCB6qJB6pNAABwAACAAAAAAAA2B7SPB6vRAAAyB7BFB64LB6zNAAIAB61JAAG-B63XAACeAACCB66TAAAYB7AJB69NAABwB6_XAACeAABWAAAUB7RTB7KJB7FNAABwB7HLAAFAB7JXAACeAACAB7QLB7NNAAE8B7PXAACeAACCAAAAAAA2B72RB7lFB7cLB7XNAAHSB7ZJAADqB7bXAACGAADEB7eTAAAYB7kJB7hNAABwB7jXAACGAABWAAEyB71TB7uJB7pNAABwB7rLAAAUB7tXAACGAACMB70LB7xNAAFQB7zXAACGAADEAAAAAABUAAAGB8nRB8OJB77NAABwB8NBB8EFB7_LAADqB8BTAAAYB8DXAACGAABWB8GPAAAcB8MTB8JLAAAUB8LXAACGAAHYAAHWAACoB8mBB8bFB8SPAAAcB8YNB8VLAAHSB8XTAAAYAAGoB8aXAACGAAGuB8dPAAAcB8lLB8iNB8hTAAFQAAHWB8kXAACGAAGuAAAAAACoB8rPB8qBAAAcAACoAADUAABQB_RhB98jB9TPB9SBB8zDAAC2B81RAAAyB83XAACeB9FTB86FAABUB9ALB89JAAFAB8_NAAE8AACCB9ENB9DJAABwAAAAAACAB9RFB9MLB9JJAAEEB9LNAAE6AACCB9QJB9PNAABwAABWAAAUAAA2AABAB97BB9WDAAC2B96RB9pFB9gLB9bNAAE6B9dJAAEEB9fXAACGAAH0B9iTAAFoB9oJB9lNAABwB9nXAACGAABWAAHiB95TB9yLB9tNAAFQB9vJAAAUB9xXAACGAAH0B94JB91NAABwB93XAACGAADWAAAAAADyAADuAABAB_QDB-nRB-mBB-BXAACGB-TFB-KLB-FJAAAAB-HNAAFcB-JPAAAGAAGuB-MTAAA2B-SNB-PJAABwB-RPAAAGAAGoAABWB-dNB-WJAABwB-cLB-ZTAAFQB-bPAAAGAADyAADYB-fPAAAGB-lLB-kJB-jTAAAUAADyAAGuAADWAABAB_PPB_OBB-3NB-sJAABwB-yFB-vLAAFcB-xTAABUAAAUB-2TB-1LAAE0AADYAAFIB_DFB-6TAABUB_AJB-9LAAAAB-_XAADCAABWB_CXAADCAACCB_LLB_KTB_HJAAEyB_JXAADCAACCAAFIB_NXAADCAAC8AABAAADUAABEAABQCA0RCAzPB_WXAACGCAGBCAFnB_aDAAAGB_wFB_lLB_eJAABcB_gNAAFWB_kjB_jhAAAyAABQAAFSB_nTAABUB_rJB_qNAABwAABWB_vjB_uhAAAyAABQAACSB_0jB_zhAAAyAABQCAEHB_9JB_4NAABwB_8LB_7TAAAUAAFOAACKCADLCACNCABTAAFQAAFOAAFSAAAAAABEAAAaCAyhCAfTCAKjAAAyCAWNCAVDCAOLAAFQCAUnCARFAAA2CATJAABwAADgAAAaAACoCAeJCAdDCAaFAAA2CAcLAAAUAAC0AACoAAFSCAxFCAwnCAjjAAAyCAvDCAqJCAnLAAAACApNAABwAABWCAuLCAtNAAFcAAFSAACSAACoAAAaAAFYAABQAAC4CCKjCCJhCBiDCBhPCA6XAACeCBONCA9BAAC2CBHFCBALAAFcCBGnCBDJAABwCBFTAACYAAAUAAAaCBNTCBKJAABwCBMLAAE8AADoAAFYCBgnCBRBAAC2CBZFCBYJCBVLAAAACBXTAACYAABWAACCCBfLCBeTCBdJAAFAAACCAAFYAAC0AAAaAAC4CCIPCBlXAACeCCHnCB4JCB3BCBwFCBrLAAEECBtNAABwCBvTAABUAABWCB2TCBzLAAFACB1NAABwAACAAAA2AACsCCGNCCFBCCAFCB9LAAE6CB_TAABUAAAUCCELCCDTAAE8AAA2AAAAAACsAACCAAAaAAC4AABQAAA4CHtZCHsjCEFhCC4RCCdDCCSBAAC2CCUPAAAyCCWXAAFCCCYnAAEYCCcVCCbHAAAwAAEgAAAaCCfXAAFCCCrJCCiPAAAyCCknAAEYCCqVCCpBCCoHAAFqAABqAAHQAAAaCC1VCC0HCCvBAAFqCCxPAAAyCCznAAEYAAHQAABqCC3nAAEYAAAaCC6nAAEYCEEVCDjHCDiXCC_PAAByCDBBAAGGCDPNCDEJAAEcCDKFCDHLAACyCDJTAAAYAAAUCDOLCDNTAABWAABUAABcCDZTCDSFAAAYCDYJCDXDCDWLAAGMAAIiAAAGAAImCDhLCDgDCDfFCDeJAAAAAAImAABUAAAGAAIkAAEQCEDDCDuNCDnJAAEcCDtXCDqPAAByCDsBAAC2AAEaAAEQCD6LCD5JCDyBAAC2CD4PCD1FAAAACD3TAAFAAACmAAEaAAImCECTCEBFCD-PAACYCEABAAC2AAEaAAAMAAIkAABqAAAkCGfBCFIPCEhDCEKRAAAGCEgVCENHAAAcCEbJCEQNAAHCCESnAAIKCEYTCEVFAABUCEXLAAEyAAAMCEaXAAByAAEQCEdXAAByCEfnAAIKAAEQAAAkCElVCEkHAAAcAABqCEnXAAByCFHRCE6JCEzFCEsLAABcCEynCEvNAAFyCExTAABUAABWAAAaCE5TCE2LAAAUCE4NAAFyAAEsAADmCFGNCFBTCE-FAABUCFALAAE2AAAACFFFCFELAAE4AADwAADmAAEoAAAkCGeRCF1DCF0VCFNHAAAwCFhFCFYJCFRLAAAACFTNAAHCCFVTAAA2CFXXAAGwAABWCFeNCFbLAAE4CFdTAAA2AAHECFgXAAGwAAGyCFrJCFkNAAHCCFqTCFnLAAAUCFpXAAGwAADcAAGeCFzLCFyTCFvNAAG0CFxXAAGwAAGyAAGeAAD6AAA6CGdVCGcHCGJJCF6NAAHMCGCFCF9LAADqCF_TAAAYCGBXAAGGAABWCGITCGFLAAAUCGHXAAGGAAHUAAHKCGTFCGQNCGNLAAE4CGPTAAAYAAHECGSXAAGGAAGyCGbLCGYNCGXTAAF-AAHKCGaXAAGGAAGyAAAAAABqAAA6AAEUCHjPCHiDCHhHCG6VCGlRAAAwCG1JCGoNAAHeCGwTCGrFAAAYCGtXAAByCGvnAAHgAAEQCGyXAAByCG0nAAHgAAEQCG3XAAByCG5nAAHgAAEQCG8XAAByCHgRCHPNCHIFCHBLAAF4CHHnCHEJAAFyCHGTAAA2AADwAAAaCHKJAAFyCHOLCHNTAAE2AABeAAD4CHfnCHYFCHXJCHULAAAACHWTAAA2AABWAAEoCHeLCHdJCHcTAAAUAABeAAEoAABmAAAaAAAkAABCAAGaCHrDCHqHCHpVCHoRAAAwAAEUAAA6AABCAAGaAAD0CIXjCIWhCIDPCH6BCHzRAAAyCH5VCH2HAAAcCH4DAAC2AABqAAAkCH8RAAAyCICVCIBHCIADAADOAAAuAABAAAAkCINBCIMVCILRCIIHAAFqCIKDAAC2AABqAAAiAAC4CIVVCIUHCITDCISRAAAwAAAiAAAuAABAAAC4AABQAAD0ChCVCWvHCSaZCNnbCImdCIfRAAAkCIhPAAC4CIjBAABACIlDAABqAAAGCJ0PCIpDAAC6CIrBAAAcCItRAAAiCJVhCIwjAAA8CJEJCI7FCI0LAAGECI2TAAAYCI6NCI5XAABuAAC-AADiCJDTCI-LAAE-CJCNCJBXAABuAAC-AACIAAA2CJUNCJNFCJITAAAYCJMLCJLXAACyAAC-AAAUCJTLCJSTCJRXAABWAAC-AAA2AAAAAAFUCJzXCJmNCJfFCJaLAACyCJcJAABuCJeTAAAYAAAUCJlTCJiJAABuCJkLAABWAAAAAAA2CJyJCJtLCJqFAAGECJsTAAE-AAA2CJxTCJwFAAAYAAB4AAHAAAGUAADACLKBCJ3RAAHICKjjCJ6hAAA8CKQJCJ9DAAAuCKHFCKALAABoCKCTAAAYCKGNCKFXAAIYAAGIAAGYCKPTCKKLAAGACKONCKNXAAIYAAGIAAH-AAA2CKiNCKTDAAAuCKbFCKWTAAAYCKaLCKZXAACyAAGIAAAUCKhLCKgTCKfXAABWAAGIAAA2AAAAAAGKCK3JCK2XCKnNAAIYCKvLCKqDAAAuCKsFAABoCKuTAAGAAAA2CK1TCKyDAAAuCK0FAAAYAACIAADiAAC-CLJNCLIXCLBTCK8FAAAYCK-DAAAuCLALAABWAAAACLHLCLEDAAAuCLGFAACyAAA2AAAUAAC-AAFUCMUDCLNRAAAwCL1jCLQhAAA8CLkFCLbJCLULAAAACLWTAAAYCLaNCLZXAADIAAGIAAGYCLjNCLeTAAAYCLiLCLhXAACyAAGIAAAUAAGKCLuLCLtTCLoJAAGMCLsNCLrXAABWAAGIAAGKAABUCL0NCLzJCLyXAADIAAGIAABcAAB4CMHNCMGXCL_FCL6JAADICL8LAACyCL-TAAAYAAAUCMFTCMCJAADICMELAABWAABcAABUAAC-CMTJCMOLCMLFAAAACMNTAAGMAABUCMSTCMRFAAAYAAIgAADiAAFUCM-jCMXhAAA8CM9RCMsJCMjFCMcLAADqCMeTAAAYCMiNCMhXAACCAAGIAAGYCMrTCMmLAAAUCMqNCMpXAACCAAGIAAB4AABUCM8NCM1FCMwTAAAYCM0LCMzXAACyAAGIAAEyCM7LCM6TCM5XAABWAAGIAABUAAAAAAGUAAAGCNmhCNlXCNUFCNLNCNELAACyCNKRCNHJAACCCNJTAAAYAAEyAAAGCNNTAAAYCNTLCNSJCNRRAADqAAAGAAFUAAHyCNeLCNdTCNYNAABWCNcJCNbRAAAUAAAGAAFUAABUCNkNCNjJCNiRAACCAAAGAAAAAACIAAHaAAC2CObdCNqBAABACOQDCNtRAAAwCOPjCNwPAAC4COOXCOBNCN6FCN1JAADICN3LAACyCN5TAAAYAAAUCN8JAADICOALCN_TAABWAABUAABcCONJCOILCOFFAAAACOHTAAGMAABUCOMFCOLTAAAYAAFQAAFWAABwAACGAAIMCOSPAAC4COaXCOZhCOYRCOXjAAEWAAIMAAAGAAISAADCCSZjCPwDCOfRAAAwCPJJCPIXCOjNAADICO3LCOuhCOnPAADOCOpBAAC2COrFAAAACOtTAAGMAABUCOwTAAGMCOyFAAAACO2BCO1PAAAcAAEUAAIQCPHTCPAPCO7BAAAcCO9FAAAYCO_hAADOAAB4CPCFAAAYCPGBCPFhAAC2AAEUAAFWAAFQAACGCPvNCPuXCPbPCPOBAAAcCPUFCPRLAACyCPTTAAAYAAAUCPWhAADOCPaLCPZTAABWAAIQAAD4CPlLCPeFAACyCPgTAABWCPkBCPjhAAC2AAEUAABUCPtTCPoFAAAYCPsBCPrhAAC2AAEUAABcAAAUAACGAABwCROBCQfFCP0PAAAcCQKRCP3hAAFqCQBJCP6LAADqCP8TAAAYCQANCP_XAACCAAGIAAGYCQJNCQETAAAYCQILCQHXAACyAAGIAAHEAABwCQeXCQVNCQOLAACyCQQTAAAYCQUJCQThAAFwAAEUAAAUCQdJCQYTAAAYCQcLCQbhAAEEAAEUAAFQAABwAACGCQ7NCQuRCQjhAAFqCQlPAAAcCQtTCQsXCQpJAACCCQrLAABWAAAAAAGIAAHKCQ6XCQ5TCQyLAABWCQ4JCQ1PAAAcCQ3hAAFwAAEUAAAAAAA2AACGCRNLCRMJCRFRCRAhAAFqCRCPAAAcCRETAAAUAAHKCRLTCRIPAAAcCRKhAAF0AAEUAAA2AABwAAEuCSYhCRxPCRSRAAAyCRwXCRjNCRcFCRXLAACyCRZJAACgCRbTAAAYAAAUCReJAACgCRiLCRhTAABWAAA2AAAACRrLCRqJCRnFAAG-CRpTAAFAAAA2AABwCRvFCRuTAAAYAAFQAAEuAACGCSXXCSGFCR9NCR2LAACyCR8RCR5JAACCCR7TAAAYAAEyAAAGCR_TAAAYCSFLCSEJCSDRAADqAAAGAABwAAE0CSQLCSPTCSKNAABWCSOJCSNRAAAUAAAGAABwAABUCSWNCSVJCSURAACCAAAGAAAAAAEuAACiAAGaAAD0CWuhCVPjCTOPCSfBAAAcCShDAADOCTNbCSkdAADSCS6JCSnRAAAyCSxFCSqLAAG-CSsTAAAYCSwNCSvXAACgAAGwAAG0CS1LCS0TAAFAAAA2CS5NCS4XAACgAAGwAACwCTMNCS9RAAAyCTFTCTAFAAAYCTELCTDXAABWAAGwAAAACTLLCTKFCTJXAACyAAGwAAA2AAAUAAG8AAAuCT8RCTRBAAFqCTTDAAAwCT7bCTWdAAAkCTqJCThFCTaLAADqCTcTAAAYCTgNCTfXAACCAAByAAE2CTlLCTkTAAAUAABUCTpNCToXAACCAAByAACwCT6NCTzTCTuFAAAYCTyLCTxXAABWAAByAAAACT5LCT4FCT3XAACyAAByAABUAAEyAAG8AAAuCVObCUrDCUWJCUBdAABqCUDBAAC2CUNFCUGLAAAACUITAAAYCUMNCULXAADIAAByAAE2CURLCUQTAAGMAABUCUVNCUUXAADIAAByAACwCUYdAABqCUqNCUbBAAC2CUjFCUeTAAAYCUiLCUhXAACyAAByAAAUCUpTCUoLCUnXAABWAAByAABcAABUAAFyCVNBCU8JCUzLCUwFAAEECUyTAAF0AAA2CU3NCU2XAAFwAAByCU7FCU6TAAAYAAE2AAF4CVMNCVFFCVEXCVBLAACyCVDTAAAYAAAUAAByCVLLCVKXCVJTAABWAAA2AAByAAAAAAFyAAAGAAAiCWtbCV-RCVTDAAAwCV9BCVWdAAAkCVYPAAAcCVsJCVjFCVcLAADqCVeTAAAYCViNCVhXAACCAAByAAE2CVrTCVmLAAAUCVqNCVpXAACCAAByAACIAAHWCV8NCV1FCVwTAAAYCV0LCVzXAACyAAByAAGoCV7LCV6TCV5XAABWAAByAAHWAAAAAAFUAACkCWsPCWBBAAAcCWrDCWYJCWFdAABqCWPFCWILAAAACWKTAAAYCWONCWNXAADIAAC-AADiCWTLCWSTAAGMAAIaCWXNCWWXAADIAAC-AACwCWqNCWbdAABqCWjFCWeTAAAYCWiLCWhXAACyAAC-AAAUCWpLCWoTCWnXAABWAAC-AAIaAADgAAFUAACkAADeAAIMAABSCdxZCaQbCXDdCW0RAAAkCW2PAAC4CW-jCW5hAAA8CW9BCW8DAAAuAAGcAABCCXCBCXBDAAAuAABEAAIeCYxBCXGDAAAuCYCRCXhFCXKPAAAiCXgjCXNhAAA8CXXJCXQLAABoCXSTAACECXWNCXVXAACCAAGIAAGYCXfNCXaTAACECXeLCXdXAAFaAAGIAAHuAABkAABECX1NCXkPAAAiCXwXCXnJAACCCXvLCXqTAABWCXuhCXtjAAA8AABEAAGeAAAACX0hCXzjAAA8AABEAAGICYBLCYAJCX5TAAAUCX7PAAAiCX_hCX-jAAA8AABEAAGeAABkAAACCYwXCYXNCYWjCYTPCYIJAABuCYOFCYLLAACMCYNTAABUAAAUCYSLCYRTAABWAAA2AAAACYVhAAA8AAGcAABECYlLCYkjCYjJCYcFAABoCYiTCYfPAAE-CYhhAAA8AAGcAAA2AABkAABECYvFCYuTCYtjCYqPAABUCYshAAA8AAGcAABEAABiAAACAABgCZfPCZehCY1jAAA8CY3RAAAiCZNNCZMXCZDTCZCDCY9FAAB0CY_JAABuCZBLAABWAADYAABECZLFCZKDCZHJAABuCZJLAAFeAAAUAABEAAFIAAC-CZXLCZWJCZVDCZSFAAAACZUTAAE-AAFIAABEAAFUCZdFCZcTCZbDAAB0AABEAADiAAACAABCCaPhCZijAAA8CaOXCZ3NCZ2RCZnJAACCCZvLCZuDCZrFAACACZtTAABWAABUAABECZ1DCZ0FCZzTAAA2AAFEAADYAABEAAIeCaDLCaCJCaBRCaADCZ9FAAAACZ_TAAAUAABUAABEAAIeAAFUCaNTCaMFCaLJCaKDCaJRAAA2AAIeAABEAAFUAAACAAAIAABMAABCCbEdCbDjCaaRCaVhAAEWCaZBCaYDAACsAAEKAABCCbCDCadPAAC4CbBBCbAXCaxNCaiJAAICCaqTCalFAAFYCanhAAC2CapLAABWAADaCashAAC2CawFCavLAAC0AAAUAAGeCazhAAC2Ca_JCa6LCa3FAAAACa5TAAIEAAGeCa-TCa9FAAFYAACuAAFQAABwAACGAAEeAAEKAAIMCdwDCdvjCckBCb5RCbgFCbLhAAC2CbNPAAAGCbXJCbQLAAAACbSTAAA2CbWNCbVXAACCAAGIAAGYCbfNCbaTAAA2CbeLCbdXAACAAAGIAAHEAABwCbuNCbjhAAC2CblPAAAGCbtTCbsXCbpJAACCCbrLAABWAAD6AAGIAAGeCb4LCb3JCbyPAAAGCb0TAAAUCb2hAAC2AAGeAABwAAACCcjXCcONCb9hAAC2CcNPCcGFCcBJAADECcDLAACMCcFTAABUAAAUCcIJAADECcMLCcLTAABWAACmAAD6AAEUCcaLCcZJCcSFAAAACcYTCcVPAAEyCcXhAAC2AAEUAACmAABwCciFCchTCcePAABUCcghAAC2AAEUAAFQAAACAACGCdOPCdNhCc6FCcpRAAAyCc5XCcyNCctJAACgCcvLAAHqCcxTAACYAAAUCc4JCc1LAAAACc3TAACYAAFQAABwAACGCc8RAAAyCdMXCdFNCdAJAACgCdELCdDTAABWAACmAAD6CdLLCdKJCdJTAAFAAACmAABwAAACAACGAABCCduRCdfLCdeXCdXFCdUJAAAACdWNAACAAABwCddTCdaJAAAUCdcNAABWAABwAABUAABMCdpNCdoXCdjJAACCCdnFCdmTAAA2AAEmAAD6AABMCdtTCdsFAAA2AAACAAAIAAEaAAD0AABqChBBChAhCfbDCd2jAAC2CeuRCd7dCd6bAAAkAAIMCeVJCeKFCd_PAAAGCeJXCeCNAACCCeIbCeFLAAAACeHTAAA2AAE2AAD0AAByCeMPAAAGCeUTCePLAAAUCeTNCeSXAACCAAByAAACAADyCetbCeiFCeZPAAAGCehNCegXCedLAACACefTAAA2AAGoAAByAAFUCesNCelPAAAGCerTCeqXCepLAABWAADYAAByAADyAAFUAAD0CfaPCfZbCfGJCe9FCe0dAADMCe2LAAAACe6NCe5XAADEAAC-Ce8TAABUAADiCfBNCfAXAADEAAC-CfFLCfETAAEyAAFIAACuCfYNCfRFCfQXCfLdAADMCfNLAACMCfPTAABUAAAUAAC-CfXXCfWLCfVTAABWAAFIAADYAAC-AAFUAAIMAADeCgbRCgabCffdAAAkCf3FCf2jCfjPAAAyCftJCfmLAAEECfoTAAFoCfsNCfrXAACCAAByAAE2Cf1NCfwTAAFoCf0LCfzXAAHcAAByAAHiAABkAABECgPNCgKTCgBJCf8XAACCCgAPCf_jAAAyAABEAAByCgJLCgEXAABWCgIPCgHjAAAyAABEAAByAAAACgOPCgNjAAAyAABEAADyCgZLCgYJCgTTAAAUCgXPCgWjAAAyAABEAADyAABkAAACAAEKCg_PCg-bCg9jCggdAADSCg8XCgvLCgoFCglJAAEECgnNAACMAABkCguTCgrJAAFACgtNAABWAABkAAA2Cg3NCgyJAACgCg2FCg1TAABUAAAUAAAACg7FCg6TAABUAABiAAACAABgAABEAAEKAAFuAABSAADKCm8RCj3PCj2XCihZChIbAAAiCigjChxDChMhAAAyChOBAAAGChkNChbTChSFAAA2ChaHChVJAACCChXdAADuChZLAABWAAD4AABCChjHCheJAACCChiLChhFAACAAABeAADsAABCChsLChrJChoFAAAAChqTAAAUAABeAABwChwTChvFAAA2AAB4AACcCiHNCh0hAAAyCiGBCiFHCh4dAABACh6JAACCCiALCh9FAACMCh_TAABWAADmCiETCiDFAABUAAAAAADsAAEKAAISCiXLCiKhAAAyCiWBCiVHCiOdAABACiUJCiRFAABcCiTTAAAUAADmAABwAAEKAAISCifTCieFCibBAABUCidhAAAyAAISAAFcAACcAAIMCjLBCjKhCilDAAAGCinjAAAyCjJbCi8NCi1FCisLAACMCi0HCivdAAEaCixJAACCCizTAABUAACSAABECi7TCi4LAABWCi6JAACCAAAAAAFOCjELCjDJCjAFAABcCjCTAAAUAAFOAAFUCjIFCjHTAABUAACcAACIAAIMAABSCj1hCjOjAAAyCj0DCjzbCjiFCjbNCjUJAACCCjWTAAA2CjaHCjZLAACAAACSAADKCjdTAAA2CjhLCjgJAAAAAAFUAACcCjqLCjpTCjmNAABWCjoJAAAUAAFUAAGgCjyNCjtJAACCCjxHCjwdAABqAADgAADKAAE4AAIMAACkAABSAAAeCm7ZCm6XClJBCkkbCkjhCj-DAAAuCkAjAAA8CkWNCkPTCkELAABWCkKdCkHnAAEQCkJHAABAAABECkMFAACECkOJAACCAAAACkVFCkSJAACCCkULAAFaAACSAAFOCkeLCkdJCkaFAABoCkcTAAAUAAFOAAFUCkiFCkhTAACEAACcAACIAAA6ClIjClHhCkoDAAC2ClGHCkrdAABACk5LCkyJCkvFAAEECkxTAAAUAADmCk4NCk1FAAHcCk3TAABWAADmAABwClBNCk8JAACCClATCk_FAAFoAAAAAADsClFTClEFAAFoAAEuAAB2AAEKAAA6AAIMCm5hCmINCl1jClObAAA8Cl0HCljTCladClTFAAFMClVJAACCClXDAAD2ClZLAABWAAAACliDCldFAAA2ClfJAACCClhLAABWAAFGAADMClrdClqFClnLAAH8ClpJAACCAADsAABUCltJAACCClzLClyDClxFAACAAABUAADMAADsAAAcCmHDCmATCl5FAAA2Cl_bCl8JAACCCl-LAABWAACUAAIMCmCJAACCCmGLCmFFAACAAABUAACSAACOCmoLCmfjCmMbAAA8CmeHCmVdCmUJCmRFAAECCmTTAAAUAABUAABwCmdJCmcDCmZFAAAACmbTAAAUAABUAADMAABwAAAcCmnDCmmJCmjFAAAACmlTAAAUAABUAAFUAACOCm4TCm3FCm0jCmtbAAA8CmvDAAA2CmzdCmyHAAFMAAAcAADMCm2DAAA2AACOAAGsAACcAAA6AAAeAAAsCqmbCqljCogZCnBhAAA8CofXCnyBCnXNCnWPCnHDAAAuCnPFCnKLAACMCnMTAABUCnOJAABuAAAUCnVTCnSJAABuCnULAABWAAAAAAA2AAA6CnxJCnkLCnbDAAAuCndFAABoCnjHCniPCnhTAAE-AAA2AAA6AAAwCnwTCnnDAAAuCnrFCnqPAABUAAA6CnvHCnudAABAAAB-AAAwAACcAAFgCoINCoHPCoGDCn3JAABuCn_FCn-HCn7LAAFeCn9TAAB0AAAUAABCCoFHCoELCoDTAABWAABeAAB6AABCAAB8AAA6CoeJCoVLCoUDCoTHCoOFAAAACoSPCoRTAAE-AABeAAA6AABCAAB8CodTCocFCobDCoaPAAB0AAA6AAB8AAB4AACcAAFgAAAeCqkPCpPBCpOXCpNhCo2NConDAAC2CovFCoqLAACMCosJAACgCouTAABUAAAUCo1TCoyJAACgCo0LAABWAAAAAAA2CpMJCo_LCo6DAAC2Co8FAAEECo-TAAFAAAA2CpLTCpCFAABUCpEDAAC2CpKHCpJdCpInAAEAAAFmAAB-AAAwAACcAAFgAABSAAAeCp1dCp0HCpzhCpmNCplXCpcFCpXLAAGkCpZJAACgCpbTAACqAAAUCpkTCpfJAACgCphDAABqCpjLAABWAAAAAAGgAAAeCpyJCptLCpqFAAD6CpsTAAFAAAGgCpxTCpwFAACqAAE4AACcAAFgAABSAADKCqjXCqihCqPNCqETCqDDCp8FAACYCqCHCp_JAACgCqBLAABWAADoAABAAACsCqOFCqNDCqMHCqJJAACgCqLLAAHqAAAUAABAAACsAAFYCqhJCqaLCqZHCqUTAAFACqYFCqXDAAAAAACsAAFYAABACqgFCqfTCqeDAACYAACsAAB2AACwAAA0AABQAAAeAAAsAAA4AAAm"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2868
