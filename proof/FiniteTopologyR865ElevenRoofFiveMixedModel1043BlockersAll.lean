module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1043

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1088, 1984, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 130, 132, 136, 144, 258, 260, 264, 272, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [130], [68], [258], [136], [132], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨49260, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨816, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨924, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨50576, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1066384, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558480, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1574288, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1575936, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2448, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨2572, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨1382, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨559712, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨64080, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨571984, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50598, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1067616, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1079888, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12336, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨13056, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1068032, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3264, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨14992, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨14858, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨13904, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨774, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨12294, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37008, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12444, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨50026, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2314, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨51558, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36874, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨172, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨14604, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [68]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨40972, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39168, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2470, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨2720, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨938, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨41120, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2618, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨2710, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44128, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20560, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨24672, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨22022, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1622, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨1632, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨22064, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨59696, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1482, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨559440, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43312, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21760, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨20682, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1360, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨25904, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨23238, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨23562, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨39430, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572972, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2364, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨3180, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨27660, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨38336, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38598, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨22976, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨51536, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40016, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23696, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨25862, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨39472, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50442, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42438, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23146, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨41110, ⟨[(1,6), (2,6), (1,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20582, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1586444, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1574154, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13772, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨24780, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26012, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨24662, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨57402, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41018, ⟨[(1,6), (4,6), (1,7), (2,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12458, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨51798, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13664, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨49242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3162, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨21344, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨44118, ⟨[(1,6), (2,6), (1,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1740, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨21452, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨53308, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36924, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25546, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [66]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26026, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨40038, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25424, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨559462, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43270, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22172, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨14026, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨22186, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37644, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37792, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27798, ⟨[(1,6), (2,6), (1,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨37030, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26972, ⟨[(2,6), (4,6), (1,7), (3,7), (1,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨50848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27078, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨27328, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27808, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨50700, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558604, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38492, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27226, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨38252, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27706, ⟨[(1,6), (4,6), (1,7), (2,7), (3,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨42688, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14752, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨42586, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50838, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨566784, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨22892, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨1069200, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42346, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50492, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50746, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15452, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨50012, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15466, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨58122, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41738, ⟨[(1,6), (4,6), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23718, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨23612, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨58256, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41872, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AfcXANZVAEcdAAFfAAAuACBPAAINAAAyAAqJAALZAACYAANRAAAYAAdTAAWHAARFAAAaAATDAAAGAAVbAACQAAA-AAYbAACQAAcFAAbDAABeAABKAABQAApbAAkFAAhDAADkAAjHAACKAABKAAoHAAnDAAAGAAA8AADgAAAsABQLAAtbAADwAA_HAA2DAAxRAABGAAzTAABWAA1ZAACAAAAsAA4FAABMAA6TAABWAA-RAA9ZAAB2AAA-AAA8ABPFABIDABDRAABUABFTAABWABHZAAEcAAAsABKTAABWABORABNZAAB2AABKAAEaAABQABmHABbDABURAABGABaTABXZAACAABZbAACQAAAqAAAIABlFABebAACKABgTAAAaABkRABjZAAB2AAAqAAAIAAAAAB2ZABtbABqRAAB2ABsTAACQAAAIAB1DAB0FABxRAAB2ABzTAABmAAAIAABQAAC2ACAbAB_FAB-DAB7RAACaAB9TAACQAAAIAABKAADMAAAqADPZACebACFTAACQACHRAAB2ACRFACKHAACKACMDAAA-ACQJACPLAAAqAABYAAAGACZLACUJAAAqACYDACXHAACAAAAKAAA8ACdHACcDAACAAAA8AABMADOLAC3JACiNAABiACsHAClDAACAACnFAAEeACpRAAB2ACrTAABsAAA8ACuTAABsACwpAAAwAC2FACzDAAAAAC1RAAB2AAEaAABQADFHAC6DAACAADEFAC9NAACIAC_pAAAwADBRAAB2ADDTAAAaAAEiAACkADNDADMFADJTAABmADLRAAB2AAEiAABQAAAGAABaAEDbADqHADTFAACKADpJADeLADXNAABkADZDAAD8ADbRAAB8ADdTAACQAAA8ADoDADhNAADAADjpAAAwADlRAABGADnTAACQAADiAADmAABAAECJAD5LADuNAABkADwRAAB8ADypAAAwAD4DAD1FAAAAAD3TAACQAADgAABKAEBFAEADAD9RAACaAD_TAACQAADiAABKAABMAABAAEbLAEaJAEVHAEMDAEJRAABGAELTAABcAAAsAEUFAEPNAACIAERRAACGAETTAAAaAAAsAAA-AEZDAEYFAAAAAABQAABKAABAAABaAIqNAEfPAAAyAGbJAFILAEjTAABqAElRAAB6AE1DAEoFAAAAAEqHAADAAEwZAEtbAAAqAEvfAACWAABQAE0bAEzfAABgAADgAAAsAE_bAE-FAE5HAACIAE7ZAAAqAE9fAABgAABKAAA8AFHFAFCHAACIAFGfAFFZAACWAAAsAAEYAAA8AFyfAFdHAFMZAACWAFODAADAAFWFAFRTAAAaAFTRAAB6AFVbAABQAAAsAFYRAAB6AFcTAFbbAAA6AAA-AAA8AFfRAAB6AFpTAFibAAA6AFoFAFlDAABoAFnZAACWAAC4AABMAFxDAFwFAFtZAACWAFvbAADEAAAsAABMAABYAGGHAF1DAADAAGFbAF-ZAF5FAAESAF7RAAB6AF9TAAA4AAA8AGEFAGBRAAB6AGDTAAAaAADiAADmAABaAGabAGRZAGKTAAA4AGQFAGNDAAA-AGPRAAB6AABYAABMAGZDAGYFAGVRAAB6AGXTAABoAADiAABMAABKAABaAHrLAHCfAGfTAABqAGvHAGiFAACIAGoZAGlDAABKAGnRAABSAAA8AGqbAABgAGuDAGtRAABGAAAsAAA-AG5RAGyZAABSAG4DAG1FAAAcAG3bAABgAABCAAAGAHBFAHADAG9ZAADSAG_bAABgAAAsAAAGAAAKAHWHAHFFAACIAHVZAHObAHJDAAEWAHLRAAC8AHNTAABqAAA8AHQTAABqAHURAHTDAABGAACkAAEgAABAAHqZAHhbAHaRAAC8AHgDAHdFAAA-AHfTAABqAAAKAAAGAHjTAABqAHpRAHoDAHnFAAAcAABQAAAGAAEgAABAAITfAICHAH3ZAHwRAABSAH2TAHzFAAAaAH1DAABKAAAAAAAIAIBbAH6TAAA6AIARAH9DAABGAH_FAABQAAAAAAAIAAAqAISDAIRFAIKZAIHTAACCAIJRAABSAAAIAIQbAINTAAA6AIPRAADYAAAIAAAqAABMAAAGAIpZAIobAIjHAIcRAIZDAABGAIbFAABOAAAAAIiTAIfDAAA2AIhFAAAaAAAAAAAIAInDAImFAAA-AABMAAAGAABaAABAALOPAKBJAJYLAIvRAAAYAIxTAABWAJFDAI8ZAI1FAAAAAI3HAAAGAI5bAAAqAI7fAABAAABQAI-FAAAAAJAHAAAGAJEbAJDfAABaAADgAAAsAJPbAJOFAJJHAABMAJLZAAAqAJNfAABaAABKAAA8AJXFAJSHAABMAJWfAJVZAABAAAAsAAEYAAA8AJaRAAAYAJuTAJtbAJefAAA6AJmFAJhDAABeAJjHAAAaAJlZAAA0AABKAJsHAJpDAAAGAJrZAAA0AACmAAACAABkAKAZAJxfAABAAJ5HAJ0DAAAGAJ4FAJ3bAABCAABkAAA8AJ_DAJ-FAJ9bAAA-AABkAAACAABEAADCAKrLAKETAABWAKYRAKXZAKIbAAEAAKQDAKLHAABGAKNFAABUAKPfAABSAABQAKWFAKTHAABMAKVfAABSAAC-AACyAABiAKqbAKbfAABaAKjHAKeFAABMAKiDAKhZAAC4AABiAAA8AKpDAKoFAKnZAAA-AABiAAEUAAC-AADUALNbALMZAK7TAKwfAAA6AK2HAKzDAAA2AK1FAAAaAAAAAK6FAK5DAAA-AAC-AAACALLRALEFAK_HAABOALBDAAA-ALDfAABSAAC-ALKDALHHAABGALJfAABSAAACAAAAAAAIAABiAABkANYfAMVHALwZALbbALUTAAA6ALWRAABSALYDAABKALaFAABQAAA8ALdDAABKALnFALgTAAAaALmLALjJAADMALlRAABSAADUAABkALvJALuLALrRAABSALtTAACcAAA8AABkAACyAMEbALzTAAA6AMDJAL8RAL3DAABGAL5FAABQAL7LAAB0AACmAL-FAABQAMCDAMBLAAC2AADCAAA8AABiAMUJAMTLAMMFAMJTAAAaAMLRAACGAAAsAMSDAMPRAABGAMRTAABcAAAsAAA-AABkAABiAM7ZAMobAMZTAAA6AMbRAABSAMjFAMeDAAA-AMiJAMhLAAAqAABYAAAGAMnLAMmJAAAqAAAKAABMAM6FAMrRAABSAMzTAMuDAACCAMyJAMxLAACcAABkAAAGAM5DAM4JAM3LAAAAAABkAADUAADOAACuANPbANOJAM_TAAA6ANHLANGDANDFAAAAANFRAAB0AADIAAB4ANNFANMDANLRAADYAADCAAB4AABMAABiANXJANWLANVDANUFAAAAAACuAAB4AABkAABiAAAEAUxRAPOTAOLJANeLAAAIANgPAAAYAN6fANjbAAA6ANrFANmDAAA8ANoHAAAaANqZAABSAAC4ANzNANuZAABSANyDANxHAABGAABMAAA-AN5HAN2DAABGAN4ZAABSAAA-AABMAOKbAODFAN-DAAA8AOAZAAAsAOCHAAAaAABKAOJHAOGZAAAsAOIDAABGAADmAABMAABaAOnZAOWDAOPHAABGAORFAAA8AOTbAAAsAOVfAABSAABQAOYbAAAsAOafAABSAOiLAOdPAABWAOhFAOgHAAAaAAAGAACkAOmHAOlFAAAaAAAAAAC2AO5DAOqHAABGAOsFAAA8AO0LAOvPAABWAOzbAOyfAAA6AABAAABCAO4fAO3bAAA6AAAqAADMAPFPAO8LAABWAPEbAPDFAPAHAAAaAPCfAAA6AABKAAAAAAAqAPNfAPIbAAA6APMFAPLHAAAaAAAGAAA-AABAAREfAP9JAPSPAAAYAPoLAPVbAAB0APZNAPYdAACUAACQAPhHAPcFAACGAPeDAABGAPgZAABSAAA-APnFAPkDAAAAAPmZAABSAADcAADGAP8NAPrdAACUAPtZAABSAP1DAPwHAABGAP0FAPzbAADYAACQAABMAP7FAP6HAP5bAABQAACQAADeAABmAABqAP_ZAABSAQvbAQUFAQJLAQEPAABaAQGDAADYAQIHAABQAAAGAQTdAQSNAQNPAAAEAQPDAADYAQRHAABQAAAGAABqAABsAQkLAQXPAABaAQfdAQaNAABkAQeDAQdHAABGAADGAABoAQjDAQiHAABGAADaAABmAQuDAQtNAQsdAQpPAAAEAQrHAABGAABMAABsAABqAAAAARDNARCdARBLAQ6FAQ1DAABIAQ3HAAACAQ5PAAAEAAAGAQ8PAAAEARADAQ_HAABGAABCAAA-AAAqAACQAAA4ASuPAR1HARIJAAAYARgLARVbARMFAABMARODAABGARUNARRZAAEAARTdAABkAABmAABoARXFAABMARZDAABGARfNAReZARddAACSAACQAAA-AABoAR0NARrZARkDAABGARqFARnbAABOARpdAACSAACQAAAAARzbARuDAABGARyFARxdAACuAABsAAAAAAAqAABqASdFAR4JAAAYASMbASDDAR8LAABUASCNAR_ZAAA-ASBdAADsAABsAABqASLZASGLAAEAASKNASJdAACSAAEQAABqAABKASWLASPDAABUASVNASUZASTdAACSAACQAABKAAECAScdASbNASaZAACSAAAqAABqAACQASfJAAAYAStdASsbASnNASkLAABkASmZAACSAADMASrLASqZAAEAAAD2AABqAABQAADyAT4HATjbATGZASzFAABOAS9LAS2JAAAqAS4DAABGAS8NAS7dAABkAAEEAABoATFNATADAABGATEJATDdAABiAADqAAAAAABqATadATRNATQJATLFAADoATNDAABGATPLAABkAADmAABAATTDAABGATZFATYJATXLAACGAABqAABAAACOATiJAThLATeFAACGATgDAABGAABmAADqAABAAT3NAT2LATnDAABGATvFATqJAACGATuZATtdAAEIAACQAABAAT1JAT0ZATzdAABiAACQAAA-AACkAABaAAD-AUoFAUVbAUKDAUBLAT-JAAAAAUAZAAA-AABAAUJdAUINAUFJAACyAUHZAAA-AABAAABqAADqAUUJAUTZAUOLAAAqAUSNAURdAABiAADqAABqAABKAAAGAUnLAUmNAUfJAUaDAAAAAUeZAUddAABiAACQAABKAUlZAUkDAUjdAACmAACQAAAGAABAAAD-AABaAUwNAUvLAUubAUtdAABkAADyAABQAABMAADGAbNTAWkPAU1LAABWAV7JAVSZAU5bAAA0AVBDAU8fAABAAU-FAABeAVAHAAAGAABQAVLdAVENAABiAVKFAVHHAAAaAVJfAABAAAEMAAAcAVRFAVOHAAAaAVQfAABAAACeAACaAVmDAVVFAABeAVfNAVedAVZHAAAGAVbbAADuAVdfAAAEAABQAAB2AVhHAAAGAVlbAVkfAAA6AAD6AAC8AVyNAVxdAVqbAADuAVwFAVtHAAAaAVvfAAAEAABKAAA-AAB2AV6FAV1HAAAaAV5bAV4fAAA6AABKAAC8AAAcAWjNAWQdAV_bAADuAWPZAWIDAWDFAAB-AWFHAAB4AWHfAAAEAABQAWOFAWLHAAAaAWNfAAAEAAC2AAAAAAAqAWibAWTfAAA6AWbHAWWFAAAaAWaDAWZZAAA2AAB2AAAAAWhFAWgDAWfZAAA-AAB2AACeAAEOAAB8AAB6AZYJAXrfAW-ZAWpLAACcAWrbAAA6AW1HAWuDAABKAWwFAAAaAW0NAWzdAABiAACaAAAcAW9FAW4DAACCAW8NAW7dAABiAADQAABwAABMAXAbAAA6AXWFAXDHAAAaAXLDAXGLAAAAAXKNAXJdAAC6AAB2AAC8AXVNAXULAXTdAXQnAAAeAXSpAAAmAACqAAB2AAC4AABwAXqDAXlNAXcHAXbdAAC-AAB2AXkLAXjdAXgnAAAeAXipAAAmAACoAAB2AABMAXpHAXoLAABcAAC8AACsAAA-AYzNAYSLAX_dAXwZAABiAX4DAXzFAAAAAX1HAABcAX3bAABkAABQAX-HAX7FAAAaAX9bAABkAAA-AABKAYJHAYCDAABcAYEFAAAaAYIZAYHbAAAqAACaAAB2AYRDAYMFAAAAAYQZAYPbAAAqAABQAAB2AACeAYkHAYjbAYcZAYXDAAA2AYZdAABiAYbFAAAaAAAkAYeFAAAaAYiDAYhdAAD4AAB2AADmAABaAYuDAYtbAYsFAYpZAAA-AYrdAACyAAB2AABMAABaAYyZAYxdAABiAACeAABKAZHHAY-LAY9ZAY4DAABcAY6FAAAaAY8bAAAqAACgAACMAZGZAZFbAZCDAAA2AZEFAAAaAAAcAABaAACMAZXDAZQFAZPZAZMLAAAAAZObAAA-AABaAACMAZWLAZVZAZUbAAAqAABQAACMAABMAABwAaifAZ9HAZcbAAA6AZ2dAZ1NAZuLAZhFAAACAZpDAZkZAABKAZmnAAAeAZopAAAmAAAUAZrnAAAeAZtpAAAmAAAUAZwFAAAaAZ0DAZzZAABKAAAqAAAAAAB6AZ8ZAZ5FAAAaAZ7DAABKAACaAAB2AahNAaAbAAA6AaaLAaRdAaQDAaLFAaGZAACCAaInAAAeAaKpAAAmAAAUAaNnAAAeAaPpAAAmAAAUAAAGAaZFAaYpAaXDAaWZAACCAAB2AAAGAAAOAACwAagDAafZAaeFAACCAABMAAAqAAAGAAB6AbMdAbLNAa4LAavHAauZAapDAACiAarFAAAaAatbAABkAACkAABAAa3DAa2ZAazFAACmAa1bAABkAABQAABAAAAGAbCHAa7FAAAaAbBDAbAZAa_bAAA2AABaAABAAAAAAbKDAbJFAbIZAbHbAAA-AABaAABAAABMAAAGAAB6AAAMAeHJAc0ZAcDDAbobAbTLAAAqAbVFAAA-AbfHAbYPAAAGAbeNAbbdAABiAbdfAABKAADqAABqAbnNAbmPAbjdAABiAblfAABAAADyAABMAABqAb2fAb1dAbsNAABiAbuPAABAAbwHAABKAb0FAbzLAAAAAABqAADGAACQAcCdAb5NAABiAcBPAb8HAAAGAcAFAb_LAAAAAABqAABQAAD-AACQAcbbAcGLAAAqAcaFAcRPAcKHAABCAcQNAcNdAABiAcPfAABAAACeAABqAcZHAcYNAcVdAABiAcXfAABQAADqAABqAABYAAA8AczdAcofAcfNAABiAchPAABAAcnHAcmFAclLAADKAABqAAA8AABwAcqNAABiAcyPAcxHAcwFAcvLAABMAABqAAA8AAEaAAD-AACQAeGbAdfDAdMLAc5FAAAAAdDHAc8fAAC2Ac-PAAAGAdCNAdBdAABkAAB2AACMAdLfAdGPAABaAdKNAdJdAABkAAB2AADGAADgAdeNAdddAdWPAdRFAACyAdTHAAAGAdVfAAAEAADgAdYFAACyAdcHAdbfAAC-AADiAABMAAB2AABqAeFFAd0HAdrLAdkPAABMAdoNAdndAABkAAB2AdqfAABQAACMAdzNAdydAdvPAACuAdxfAABQAADiAAB2AABqAeEdAd9NAd4LAABkAd8PAd7fAAAEAABKAABYAeDPAeCLAeBfAABaAABKAABqAABwAAB2AAA8AAAsAe1dAe0NAefPAeeLAeNbAABkAePfAAAEAeXHAeSFAABMAeWDAeVZAAB4AAAsAAA8AedFAecDAebZAACmAAAsAAEaAABQAAAIAezLAeibAABkAeyfAerFAemHAAACAeqDAepZAACmAAAsAAAGAexHAewDAevZAABKAAAsAAA8AAAKAAEiAAAIAAB6AfbbAfMPAfLLAfCFAfBZAe8HAABMAe-DAAA-AfAfAABaAACeAAB2AfKDAfJZAfGHAAC4AfIfAABaAADyAAB2AAA8AAAIAfafAfZZAfUDAfRFAAA-AfTHAABKAAAKAfYFAfXHAABQAAAGAAA8AAB2AAAMAACQAxgVAqJRAjuTAg1JAgIdAfjbAACQAfzPAfmfAAAMAfoZAAB2AfuDAfrFAAA8AftHAAAGAABQAfyFAfxHAAAKAABKAAA-Af1LAAAIAf_FAf4DAAA8Af6ZAAB2Af-HAf9fAADyAABaAAC4AgBZAAB2AgHHAgGDAgFfAACeAABaAAA-AABMAgKNAAB6AggPAgNLAAAIAgfbAgQfAAEiAgYFAgTHAAAKAgVDAAA8AgXZAAAsAABKAgeHAgbDAAAGAgdZAAAsAACmAAACAABkAgiLAAAIAg0bAgzfAgsHAgnFAABQAgpDAAEaAgrZAAAsAACmAgyFAgvDAAA8AgxZAAAsAAB4AABMAAAEAABkAiJZAg4bAAAsAhgDAg7FAAA8AhNHAg-dAAB2AhGNAhBPAABwAhDLAABqAhFfAABKAABaAhMLAhJPAABYAhLfAABKAAAEAABkAhXLAhQNAABqAhSdAAB2AhWPAhVfAADiAABQAACuAhfPAhcNAhbfAACMAABQAhedAAB2AABkAABMAh0LAhjNAABqAhldAAB2AhtPAhsFAhpHAABMAhrfAADiAAC-AACyAhzFAhyHAhxfAADgAAAEAAAGAACyAiIFAh_HAh4fAADgAh-PAh7NAADGAh9dAAB2AABkAABaAiHfAiGPAiDNAACMAiFdAAB2AABkAAAGAAC2AAAAAi7DAikbAiNdAACQAiZfAiYNAiRPAAD-AiTHAAEaAiVFAAA8AiXLAABqAABMAABiAijNAiiPAidHAABwAifFAAA8AihLAABqAADKAABAAABiAi6LAinFAAA8AixPAiqHAABYAisNAABqAiwdAivfAADqAABQAABiAi5HAi0NAABqAi4dAi3fAACeAABAAABiAABCAAAqAjXbAjKfAi_dAACQAjJNAjCPAAD-AjIHAjFFAABQAjHLAABqAAAAAAAGAABiAjMdAACQAjWNAjVPAjUHAjRFAADGAjTLAABqAAAAAABKAABAAABiAjtLAjsFAjjHAjcNAABqAjePAABMAjidAjhfAADyAABAAABiAjrPAjmNAABqAjqdAjpfAADqAABKAABiAAAGAAA-AAAqAoYPAllJAkcfAjzdAAAMAj1NAAB6AkJLAkAHAj5DAAAGAj7FAABMAj9ZAABAAj_bAABaAAA-AkIFAkDDAAAAAkFZAABAAkHbAABaAAA2AAAaAkTHAkMDAAAGAkOZAABAAkSFAkRbAABQAABkAACmAkVZAABAAkbDAkaFAkZbAACkAABkAAAaAACiAlCHAkfNAAB6AlBbAkoLAkjDAAAGAklZAAAqAknFAABMAACCAkydAkrFAACwAktpAAAOAkvDAAAGAkxZAAB2AACCAk0DAAAGAk6FAk5nAk4pAAAUAAAmAAAeAlAZAk_nAk-pAAAUAAAmAAAeAACCAAA6AlkbAlLdAlGZAAB2AlKFAlJDAACaAABKAAAaAlNNAAB6AlVLAlUFAlRDAAAAAlTZAAAqAABKAAAaAljFAlcDAlbnAlapAAAUAAAmAAAeAliZAlhnAlgpAAAUAAAmAAAeAABKAAACAAA6AnTfAmMNAl5HAlqDAABwAlyFAltLAABMAlvZAACMAlxbAABQAAAqAl0ZAACMAl4LAl3bAABaAAA-AAAAAmDLAl8ZAACMAl-bAABaAmCDAmBFAAAcAAAaAAA2AmFZAACMAmLDAmKFAmJbAACgAAAqAAAaAABcAmuLAmdHAmUDAmRZAABKAmTdAACeAABiAmWbAABaAmYFAABMAmcZAmbdAAB2AACyAAA-AmfbAABaAmnZAmmFAmjDAADmAmldAAB2AAD4AAAaAmtDAmsdAmrFAAAkAAAaAABiAAA2AnCdAm5HAmyDAACeAm4FAm1ZAAB2Am3bAABQAAAqAAAAAnBDAnAFAm9ZAAB2Am_bAACaAAAqAAAaAABcAnSZAnLDAnGHAABKAnKFAnJbAAA-AABkAAAaAnRFAnQHAnPbAABQAABkAABcAAAAAABiAoBZAoAbAnrFAnYDAAA-AneNAnbHAACsAndLAAC8AABcAnoHAnhLAABMAnjdAAB2AnnnAnmpAACoAAAmAAAeAnqdAAB2AAC-An_HAn4DAnvNAABwAnxLAAC4AnzdAAB2An3nAn2pAACqAAAmAAAeAn-LAn7NAAC8An9dAAB2AAC6AAAAAAAaAAA6AoXLAoWbAoNHAoGFAABMAoMDAoJNAABwAoLdAADQAABiAACCAoVDAoUFAoRNAAAcAoTdAACaAABiAAAaAABKAAA6AACcAqILApDJAocNAAB6AowdAofbAAB8AovfAooHAojFAAEOAolDAACeAonZAAB2AAA-AouFAorDAAAAAotZAAB2AAA2AAAaAAA6ApCbAozZAAAqAo7DAo2FAAAAAo6HAo5fAAC2AAAEAAAaApBFApAHAo_fAABQAAAEAAB4AAB-AADuAptZApaDApPNApIFAAAcApOHApLbAAC8ApNfAABKAAA6AAAaApRdAAB2ApZbApUFAAA-ApYHApXfAABKAAAEAAAaAADuApsFApjNApiHApfbAAC8AphfAAD6AAA6AAAGApldAAB2AprHApqbAppfAABQAAAEAADuAAAGAABeAqHbAqADAp3dApyFAACaAp2HAp1fAACeAABAAAAaAp_NAp6FAAAcAp-HAp9fAAEMAABAAAAaAABiAqGfAqFFAqEHAABQAAAGAABeAABAAAA0AABWAvtTAt4fAsPPArGHAqXFAqQNAADGAqSLAABMAqUbAABQAqWdAADyAABkAqrbAqaLAABaAqcNAAD-AqkJAqfZAABAAqhDAAAGAqjdAACQAACmAqqDAqnZAABKAqpdAACQAABiAAAAAq3DAquJAAAGAqwZAABKAq2LAqzNAABqAq1dAADqAABiAAAqArBLAq6dAADqAq8NAABqArAJAq_ZAABAAAA-AACyArFJArEZAABAAAA-AAAAArcbArJNAAD-ArLLAABaArbDArUFArPJAACkArRZAAA-ArTdAACQAABiAraJArXZAABAArZdAACQAAEIAACGAABGAr6ZArndArgJAABAAriLAADqArmFArlDAABmAABGAACGArxNArwDArrFAACOArtJAABAArvLAABqAACGAABGArzJAABAAr5FAr4DAr3LAADmAABkAABGAADoAsOFAsFLAr-NAABqAsEDAsBJAAAAAsDdAADqAABiAABGAsNJAsMDAsJNAABoAsLdAAEEAABkAABGAAAqAABOAtJHAsiFAshJAsUdAADyAsWbAABQAscNAsZLAABqAsbZAAD2AAEAAsgLAsfZAADMAACSAABkAAAYAtIJAs1bAssLAsndAACQAspNAABqAsrZAAAqAACSAs0DAsvNAAECAsxZAABKAszdAACQAACSAABUAs_DAs4ZAABKAs-LAs7NAABqAs9dAAEQAACSAAEAAtHLAtCNAABqAtGZAtFdAABsAADsAAA-AABUAAAYAt3JAtgLAtNNAABqAtXZAtQbAAAqAtWDAtTFAAAAAtVdAABsAACuAABGAtfDAtaFAAAAAtebAtddAACQAACSAABOAABGAtsbAtrFAtqDAtlNAABoAtnZAAA-AtpdAACQAACSAABGAABMAt2FAt1DAtwNAABoAt0ZAtzdAABmAABkAAEAAABGAABMAAAYAvAJAu_ZAuQbAt9NAAA4At_dAACQAuBLAAAqAuJFAuIPAuFDAAA-AuHHAABCAABGAAAEAuPDAuOHAuNPAAAGAAAEAAACAABIAusFAudLAuUDAAAAAuWNAABqAuYdAABsAucPAubHAABMAABGAAAEAurPAukdAuhDAABmAujHAADaAABGAuqNAunDAABoAupHAADGAABGAABkAABaAu4LAuvdAABsAuxNAABqAu3PAu2DAu1HAAAGAABQAADYAAAEAu-PAu9DAu8HAAAGAABQAADYAABaAABSAvsPAvXLAvENAABqAvWdAvVZAvODAvJFAABmAvLHAADeAvNbAACQAABQAvUHAvRFAABMAvTbAACQAADYAABGAABSAACUAvrbAvoNAvhHAvcFAADGAvgDAvfZAADcAABSAAAAAvnFAvmDAvlZAAA-AABSAABGAACGAvqdAACQAACUAAB0AAAYAwxJAwWZAwFDAv6PAvzfAABAAv5bAv2FAAA-Av4HAAAGAAAaAAA6AwELAv9bAAAqAv_FAAAAAwDHAwCfAABKAAA6AAAaAABWAwVHAwUFAwNLAwKfAADMAwMbAAAqAAA6AwTPAwQbAABCAwSfAABAAAA6AABWAAA8AABGAwoDAwnbAwmfAwfLAwcHAAC2AweFAAAAAAAaAwlPAwiFAACkAwkHAAAGAAAaAABWAABSAAAsAwwHAwvFAwubAwtfAABQAABSAAAsAAA8AABGAxfLAxePAxFfAw2bAABaAw-FAw5HAABMAw9ZAw8DAADmAABGAAAsAxEDAxDZAxCHAABKAAAaAAAsAAA8AxdbAxWFAxPNAxKHAABMAxODAxNZAAA-AABSAABGAxVZAxSDAAA-AxUHAABMAABGAABSAxcDAxbHAxaZAAC4AABSAAAaAAA8AAA6AAAYAAAIA6edA2RNAzuPAxlfAAAEAypHAyEZAxxbAxqJAABiAxsLAABkAxuDAAB4AxwFAACuAAAAAxzJAABiAyDTAx8LAx3FAABMAx5DAAB4Ax7RAADCAADYAx-DAAB4AyCFAyBRAADIAAB0AAAAAAA6AyYbAyHFAACuAyXRAyQTAyLDAADOAyNJAADUAyPLAABkAAAAAyWDAyTJAAAGAyVLAABkAACcAACCAABSAyoTAynRAygFAydLAABMAyfJAAAKAAAqAymDAyjJAAAGAylLAABYAAAqAAA-AABSAAA6AzPZAy8bAytJAABiAyvLAABkAy3FAyyDAAA-Ay2RAy1TAAAsAABcAABGAy7TAy6RAAAsAACGAAAaAzOTAy_JAABiAzHRAzGFAzDDAAA8AzFLAADCAAC2AABQAzNDAzMFAzLLAACmAAB0AABQAABGAAA6AzlbAzkDAzbFAzUJAACyAzWLAABkAzaRAzZTAAA8AACcAABSAzjTAzeLAABkAziJAzhRAADUAABSAADMAAAaAABKAztTAzsRAzrDAzqFAAA8AABQAABKAABSAAA6A08JA0TLAzybAABkAz0ZAABiA0GTAz3RAAAIAz_FAz6DAAAAAz-HAz9fAAACAABSAABGA0FHA0EDA0DfAAC-AABSAAA-AABOA0SfA0NHA0KFAAACA0MDAAC-AAA-A0RDA0QFAAAAAAAaAAA2AAA6A07TA0oRA0XbAADUA0nfA0gHA0bDAAC-A0dFAAEUA0fZAABiAAA-A0mFA0jDAAA8A0lZAABiAAC4AABMAABaA0qZAABiA06bA0zDA0uFAACyA0yHA0xfAAC-AABSAABMA05HA04FA03fAABQAABSAABUAABGAAEAAABWA1mLA1lRA1STA1BZAADCA1RfA1KHA1FDAABEA1HFAAACA1JbAABkAAA-A1QDA1NFAAA8A1PbAABkAABCAAAGAABAA1UbAABkA1kfA1dFA1YHAAACA1cDA1bZAACmAAA0AAAGA1jDA1iHA1hZAABKAAA0AAAaAABeAAA6AAAYA2QRA2PTA18DA1zbA1sFAAA8A1yHA1vfAAEYA1xZAAAsAABAAABMA11FAAA8A17HA16ZA15fAABKAABaAAAqAABMA2GZA2FFA2EHA2BbAAAsA2DfAADgAABaAAAGAAAAA2OFA2NHA2MbA2LfAABQAABAAAAqAAAGAAAAAABWAAAYA6dPA4iJA3TLA2sfA2XZAABAA2ZbAABaA2fHA2cDAAAGA2eFAABMAAA-A2nRA2iTAAAIA2mDA2lFAAAAAAAaAAA2A2rDA2qFAAAAAABOAABGA2-HA2vDAAAGA2xFAABMA25ZA20bAAAqA24TA23RAAAIAADYAAA6A29TA28RAAAIAABSAACCA3KZA3BbAAAqA3JTA3ERAAAIA3IDA3HFAAAAAABQAABGAAA6A3SRA3NTAAAIA3RFA3QDAAAAAABKAAAaAABSA39fA3qHA3XZAABAA3hbA3gTA3bRAAEgA3dDAAAGA3fFAABQAAAcAABqA3pRA3kDAAAGA3oFA3nTAAAKAABqAAA-AAC8A38FA3tZAABAA31bA30TA3xRAAEgA3zDAACkAABGAABqA37DA36RA35TAAA8AABqAAC8AAEWAACIA4hTA4SHA4JRA4CFAAAKA4EDAAAGA4IZA4HbAAAsAABgAADSA4RZA4MDAAAGA4QFA4PbAABCAABgAAAcAABSA4gFA4bZA4abA4XDAAA-A4ZRAAAsAABGAABgA4fDA4eRAAA8AABSAABKAACIAABqA52LA5NfA46HA4nbAABaA4xZA4qDAABKA4sFAABMA4wRA4vTAADiAABoAAB6A45TA40FAABMA44DA43RAABYAAB6AAA-AAA4A5MDA49bAABaA5FZA5AFAADmA5ERA5DTAADiAAAaAAB6A5LFA5KRA5JTAAA8AAA4AAB6AAESAADAA5jHA5iRA5ZTA5SDAABYA5UFAABMA5YZA5XbAAAsAADEAACWA5hbA5cFAABMA5gDA5fZAAC4AACWAABoAAA6AAB6A51ZA50DA5tFA5sRA5pTAAA8A5rbAAA-AAA6AAB6A5zTA5yRA5xbAAAsAABQAAB6AAAaAADAAACWA6cTA6bRA6MDA6DbA58FAAA8A6CHA5_fAAEYA6BZAAAsAACWAACIA6FFAAA8A6LHA6KZA6JfAABKAABgAAAqAACIA6aFA6ZHA6UZA6RbAAAsA6TfAADgAABgA6YbA6XfAABQAACWAAAqAADAAAAAAAB6AABqAAAyA-2fA87PA7uZA67bA6kLAABaA6mJAABAA6sHA6pDAABKA6rFAABQAAAAA62DA6vFAAA-A61NA60RA6zTAAAsAAAaAACGAACIA66RA65TAAAsAABcAABGA7VHA6-JAABAA7ILA7BFAABMA7DDAABKA7HRA7GTAADiAACQAACaA7UNA7TRA7SpA7NDAABKA7RFA7QTAADgAACQAAAAAAAwAAB8AABkA7tFA7YJAABAA7kLA7bDAADmA7jNA7ipA7hRA7gTAADiAACQAABGAAAwAADAA7sNA7rDA7qRA7pTAAA8AACQAAB8AAD8AABkAACKA8gbA7xLAABaA8JJA78HA71DAAAGA73FAABQA77TA76RAAEiAAB2AABmA8IDA7_FAACkA8HNA8GpA8FRA8ETAAEiAAAaAAB2AAAwAACIAACAA8fNA8WHA8VTA8UpA8PFAABQA8TDA8SRAAEaAAB2AAAAAAAwAABsA8eDA8dFA8cRA8bTAAA8AABsAAB2AAEeAACAAABiA86TA85RA8wFA8pLA8mHAABMA8oDAAA8AACAA8vJA8sDAAA8A8uHAAAKAACAAAAqA84HA83DA80JAAAGA82LAABYAAAqAAA-AACKAAB2AACQA-1NA-UJA9vLA9aHA9LZA9CbAAAqA9EFAADMA9GDAABKA9KRA9JTAAAIAACQAACaA9VbA9ODAAC2A9QFAABQA9URA9TTAAAIAABmAAB2A9ZRA9YTAAAIAACQAAB2A9mDA9dFAAAAA9lbA9kTA9hRAAAIA9jZAAAqAAB2AAAaAACKA9uRA9pTAAAIA9tZA9sbAAAqAACQAACAAABGA-TbA-CHA9zFAABQA97DA96TA93RAAEaA95ZAABKAAB2AABWA-BRA-ATA9_ZAAAsAAEcAABWAABUA-MDA-LFA-KTA-HRAAA8A-JZAAA-AAB2AABWAABMA-SRA-RTA-QZAAAsAACAAABWAABGAADwA-0ZA-zRA-kTA-ZbAAAsA-fFA-cHAADgA-eDAAA8AAAGA-jDA-iHAABKAACKAADkA-sHA-rbA-oFAABQA-qDAABKAABeAACQA-yFA-xDA-wbAAA-AACQAAAGAAAaAAAYAACYAAAyAAAu"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1043


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1043

open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 9), (3, 5, 10), (4, 5, 9), (4, 5, 10)]

private theorem triangle_roster : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem fixed_weights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster triangle_roster fixed_weights

#print axioms weights_checked

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1043


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1043

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_000 :
    witnesses000.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_000 : witnesses000.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_000 blocker listed)

theorem checked_weights_001 :
    witnesses001.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_001 : witnesses001.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_001 blocker listed)

theorem checked_weights_002 :
    witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_002 : witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_002 blocker listed)

theorem checked_weights_003 :
    witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_003 : witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_003 blocker listed)

theorem checked_weights_004 :
    witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_004 blocker listed)

theorem checked_weights_005 :
    witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_005 : witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_005 blocker listed)

theorem checked_weights_006 :
    witnesses006.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_006 : witnesses006.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_006 blocker listed)

theorem checked_weights_007 :
    witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_007 : witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_007 blocker listed)

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002
#print axioms checked_003
#print axioms checked_004
#print axioms checked_005
#print axioms checked_006
#print axioms checked_007

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1043


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1043

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_008 :
    witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_008 : witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_008 blocker listed)

theorem checked_weights_009 :
    witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_009 : witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_009 blocker listed)

theorem checked_weights_010 :
    witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_010 : witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_010 blocker listed)

theorem checked_weights_011 :
    witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_011 : witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_011 blocker listed)

theorem checked_weights_012 :
    witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_012 : witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_012 blocker listed)

theorem checked_weights_013 :
    witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_013 : witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_013 blocker listed)

theorem checked_weights_014 :
    witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_014 : witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_014 blocker listed)

theorem checked_weights_015 :
    witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_015 : witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_015 blocker listed)

#print axioms checked_008
#print axioms checked_009
#print axioms checked_010
#print axioms checked_011
#print axioms checked_012
#print axioms checked_013
#print axioms checked_014
#print axioms checked_015

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1043


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1043

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_016 :
    witnesses016.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_016 : witnesses016.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_016 blocker listed)

theorem checked_weights_017 :
    witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_017 : witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_017 blocker listed)

theorem checked_weights_018 :
    witnesses018.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_018 : witnesses018.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_018 blocker listed)

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1043


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1043

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1043
