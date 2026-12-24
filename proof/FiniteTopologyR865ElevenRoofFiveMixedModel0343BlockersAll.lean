module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0343

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1088, 1920, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 68, 72, 80, 130, 132, 136, 144, 258, 260, 264, 272, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [130], [132], [72], [258], [260], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨816, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨50848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558752, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1632, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨1542, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨560128, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51718, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨559622, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13056, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51536, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨63840, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557068, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨559440, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2448, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨1738, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨12336, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1360, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24778, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨59904, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21760, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨20560, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨559712, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53392, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2668, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨2720, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41120, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23696, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨27658, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨24582, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨3084, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨37008, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37792, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨1572876, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14752, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨50698, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39168, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24672, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨40970, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44038, ⟨[(2,6), (3,6), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42508, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21420, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨40016, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20636, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨1065126, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20534, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨21254, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24748, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨2570, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨22796, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨22950, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨49318, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14602, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨15450, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨13574, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12374, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨13904, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨37642, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38490, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38156, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36956, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37740, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39472, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51808, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26010, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨21344, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨1436, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨557162, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36922, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41068, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨922, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12442, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨43312, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22170, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨44128, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14992, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨13980, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [72]⟩⟩,
  .edge ⟨23190, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨49258, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨38250, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3178, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨15510, ⟨[(2,6), (3,6), (1,7), (4,7), (3,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨1065066, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2362, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨2396, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨3264, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨27148, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [72]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1066298, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25904, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨39510, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2758, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨1708, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨50576, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50490, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14790, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [68]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22976, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨27328, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨1334, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨42300, ⟨[(3,6), (4,6), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14940, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [72]⟩⟩,
  .edge ⟨3238, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨1068032, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27808, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41872, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41820, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22890, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨42688, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25424, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨25500, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨854, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨37830, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41158, ⟨[(2,6), (3,6), (3,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23610, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨38336, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51510, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1066506, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22064, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨26940, ⟨[(3,6), (4,6), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨23100, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13770, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨43350, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42390, ⟨[(2,6), (3,6), (1,7), (4,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14700, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (2,9)], [72]⟩⟩,
  .edge ⟨38310, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13740, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [72]⟩⟩,
  .edge ⟨13664, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨50070, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50010, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21450, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨39990, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38460, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1067344, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26970, ⟨[(2,6), (4,6), (1,7), (3,7), (1,8), (4,8), (2,9), (3,9)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AgefAMPXAEKdAAFVAAAWAB3NAAIPAAAEAAwTAALLAACQAANbAAAyAAdJAAQRAAAgAAWFAATHAAAAAAVDAAAaAAAIAAYZAAA2AAcHAAbDAAByAAB-AAEKAAnHAAgFAAAAAAiDAAByAAmRAAlZAABYAAAsAADUAAvDAAqFAAAaAAuRAAtZAABYAAAsAACWAAAIABGHAAzFAAAAABFDAA2LAACuAA-RAA5JAAAgAA7ZAABYAA9bAABeAAAsABEJABBZAAA2ABDbAABeAAAeAAAKAAASABaJABJRAAAgABTFABMZAAA2ABSbABPDAABIABRLAABcAAAIAAAeABZLABWZAAA2ABYbAABcAAAeAADIABsLABlFABeDAAACABkRABhZAABYABjbAABcAACgAACeABrRABoZAABYABqbAABcAACqAACWAB2FAB1DAB0RABxZAABYABzbAABIAAAsAAAKAAAIAADIAC_TAB6bAAAyACeFAB9DAAAaAB_HAAAAACPPACIJACDZAAA6ACFLAAA-ACHRAAAoAAEMACKLAAA-ACORACNZAABYAAAsAAAuACXZACWLACTJAACOACVRAABYAAAuAAAIACdJACcLACbRAAAKAAEAAAAIAACgACyJACnPACiZAAA6ACkLAAA-ACmRAAAoAAEMACxHACqDAAByACwLACtRAAAKACvZAACOAAB-AAACAAAUAC-RAC1ZAABYAC9DAC4HAAByAC8LAC7PAAA-AAAUAAAsAACAAAAuADnFADCHAAAAADmLADVPADOJADHZAAA6ADJDAAB4ADLRAAAoADNbAABCAAAeADQbAABCADURADTZAABYAACCAAAuADlDADeJADZRAAD2ADbZAABsADdbAABIAAAeADkRADhZAABYADjbAABIAACCAAAuAAAqAAAQAEJLAD8JADxPADsZAAA6ADuRAAAoADwbAABCAAAeAD7HAD6DAD1RAAC4AD3ZAACaAD5bAABeAAAeAAASAAAUAEIRAD_ZAABYAEHbAEGDAEDHAABeAEFPAABCAAAUAAASAACCAAAuAAAQAJMNAGDVAEOPAAC8AE2FAERHAABKAEjDAEUTAAASAEWbAABgAEcJAEZRAAAuAEbZAABmAAAeAEeLAAACAEiRAEhZAABYAAAsAAAKAE1LAEmTAAAQAEuJAEpRAAAuAErZAABmAEtbAACmAAAeAE0RAExZAABYAEzbAACmAACgAACeAAAIAFKLAE5bAACmAE7TAAAQAFJDAE-HAACyAFEJAFBRAAAuAFDZAABmAAAeAFIRAFHZAABYAABoAADqAABIAFwDAFdHAFOTAAByAFWJAFRRAAAuAFTZAABmAFVbAABeAAAeAFcRAFZZAABYAFbbAABeAAAsAAAKAFnJAFgRAAAuAFiZAABmAFmTAFlbAABAAABwAABkAFvZAFqRAABYAFuTAFtbAABAAABwAAAKAABoAF6JAFzRAAAuAF5bAF2TAABAAF4ZAABmAABuAABIAGCZAGBbAF-RAABYAGATAABAAAAKAABIAABsAHfTAGkLAGHPAAA-AGPHAGKFAAA8AGMDAAByAGObAABAAABIAGVJAGSRAAAKAGUZAACOAAA0AGfFAGYDAAACAGabAABAAGeRAGdZAABYAACgAACSAGjRAGiZAABYAABoAACWAGmbAABAAHKFAG9JAGwRAGrDAADsAGtHAAC6AGvPAAAoAAAIAG0HAGzZAACKAAA0AG4DAG3ZAADEAAA0AG8PAG7ZAABMAAA0AAAIAHFHAHAnAAAkAHERAHDZAABYAAAsAADCAHJRAHIZAABYAAAsAADCAHeDAHVRAHOHAAByAHUPAHRJAAAoAHTZAABYAAAsAABwAHXHAAByAHdPAHcJAHbZAABMAAA0AADCAABwAABIAIXRAIWbAH1JAHsFAHlHAAC6AHnPAAAoAHpDAAECAHrLAACiAAAIAHuPAAAoAH0DAHxHAABeAHzLAACiAADIAAASAIFDAH4HAABeAH-PAH7LAABCAH9ZAABYAAD6AIAZAABYAIEFAIDLAAACAAD6AABoAIVFAIMHAIJLAACcAILZAABYAAD6AISPAIPLAABCAIRZAABYAAD6AIUZAABYAACkAAASAABQAJLbAIyDAIbHAABeAIjPAIeLAABCAIiJAIhZAABMAAA0AAAKAIrFAImLAAACAIqJAIpZAACAAAA0AAAKAIxJAIwLAIvZAAAsAAA0AADIAACWAJKFAI7HAI2LAACcAI6JAI5ZAACKAAA0AAAKAJDPAI-LAABCAJCJAJBZAABMAAA0AAAKAJJJAJILAJHZAAAsAAA0AAAIAACeAAASAABQAK0bAJPTAABAAKPLAJSPAABCAJuHAJVDAABeAJjFAJYVAABKAJeJAJbRAACiAJdZAAAsAAA0AJiRAJhZAABYAAA2AAAuAJpRAJmJAACiAJoZAABYAAA2AJtJAJsZAAAsAABuAADsAJ-JAJxRAACiAJ5VAJ4FAJ1DAABgAJ3ZAAAsAAESAAAUAJ9DAJ8ZAAAsAAA0AAAqAKIVAKHFAKCDAABgAKGRAKFZAABYAAA2AACeAAAUAKODAKNRAKMZAABYAAA2AAAuAAAqAKzVAKiFAKTHAABKAKVDAABgAKhPAKcJAKZRAAAoAKbZAABMAACUAKgRAKfZAABYAAA2AAAKAAAIAKyDAKlHAABeAKxPAKsJAKpRAAAoAKrZAABMAACUAKwRAKvZAABYAAA2AAAKAAAUAAACAAAQAMOLALbTAK4PAAA-ALKHAK7DAAByALJFAK-VAABKALEJALBRAAAKALDZAACOAAA0ALIRALHZAABYAAA2AAAuAABIALaFALZDALOVAAASALUJALRRAAAKALTZAACOAAA0ALYRALXZAABYAAA2AAAuAAAwAAAUAMNVAL4FALfHAABKALrPALmJALjRAAAoALlZAABMAAAeALqRALpZAABYAAA2AADoAL3DALyJALvRAADUALxZAAEUAAAeAL2RAL1ZAABYAAA2AADoAAAwAMMDAMHJAMAPAL9RAAAoAL_ZAABMAAAeAMGHAMDRAAC4AMFZAACaAAAeAAAUAMLRAMKZAABYAAA2AADoAABIAABQAABcAWbPAQQHANndAMUNAAAEAMWFAAAAANADAMrJAMaZAAA6AMcLAAAIAMkTAMfVAABWAMhRAACeAMjbAABeAAEMAMqVAMnRAADKAMpbAABeAAAeAAAQAMtLAAAIAM3TAMwVAABWAM2RAMzZAACEAM1bAABeAAAsAAAuAM_RAM-VAM7ZAAA0AM9bAABeAAAsAAAQAAAKANmLANTJANEZAAA6ANMTANHVAAAMANJRAAAKANLbAABCAAB-ANSVANPRAADKANRbAABCAAAeAAASANdTANWVAAAMANcRANZZAABOANbbAABCAACAAAAuANlRANkVANhZAAA0ANjbAABCAACAAAASAADsAAACAO5NANqFAAAUAOQDANtLAAAIAN_VANwTAAAqAN4JANzZAABMAN1RAAAuAN3bAABeAAAeAN-RAN7ZAAD0AN9bAABeAAAsAAAKAOBbAABeAOJJAOITAOFRAACeAOHZAABMAAA0AABQAOPRAOOTAONZAACEAAAsAABQAADCAOkVAOjbAOUTAADmAOcZAOXJAABMAOZLAABCAObRAAD0AAAKAOeLAABCAOiJAOhRAAAuAABuAABsAABIAO4bAOvZAOoJAABMAOqLAABCAOuRAOtTAAAeAAASAADUAOxLAABCAO3JAO2RAO1TAADgAAASAAA0AABsAABIAPlLAPQJAO9bAABCAO_DAAAIAPPFAPIVAPDTAADIAPFRAACWAPHZAABMAAAeAPOTAPLRAAAKAPNZAABMAAA0AABQAABIAPSbAABCAPeVAPbFAPWTAADIAPaRAPZZAACIAAA2AADoAPdDAAAIAABIAPkRAPjTAPiZAABOAAA2AABQAAAuAQPbAP6JAPpDAABeAP5FAPyVAPtRAACWAPvTAABiAPxZAABMAACUAP4TAP1RAADgAP3ZAABMAAA0AAAQAAACAQGRAQFZAP-DAABeAQEFAQBVAACIAQDTAAAeAAAQAAACAAA2AQOVAQLFAQKTAABiAAAKAQNDAABeAAACAAAuAABcASWdAQTNAAAEARHLAQuJAQXZAAA6AQjTAQaVAAAMAQiFAQdDAAB4AQfRAAAKAQhbAABCAAB6AABKAQtDAQmFAAB4AQsVAQpRAADKAQrbAABCAAAeAABKAAByAQ8FAQxDAAB4AQ7TAQ0VAAAMAQ6RAQ3ZAABOAQ5bAABCAAB8AAAuAAByARGVAQ_TAAAMARFRARCZAAA0AREbAABCAADYAAC6AABKARrJAReVARLZAAA6ARVTARORAADKARQbAABQARUFARTDAAASAAB6AAEGARdFARcDARZRAADKARbbAABIAAAeAAByAAA8ARqFARhZAAA6ARpDARoTARlRAAEOARnbAABIAAEMAAAQAACyAABKASLFASADAR3VARwTAAASAR2RARzZAAA0AR1bAABIAAAsAAAKAR_RAR-TAR7ZAABuAR9bAABIAAAsAAAQAAAuASKVASJRASITASFZAAA0ASHbAABQAAAsAAByAAC4AACyASVRASUVASTTASQZAAA0ASSbAABQAAAsAAA8AABKAAC6AVOVATfNAS0TASbLAAAQASdbAADmASnJASgRAAAuASiZAABMASmFASlDAAASAAB6AAB0ASvFASqDAAASASuRAStZAAD0AAAsAAC4ASzRASyZAAD0AAAsAAD8ATKRATJDATAFAS5ZAAD0AS7JAAAuAS9LAAACAS_bAADwAAAsATCZAAD0ATEJAAAuATILATHbAABCAAC-AAD-AAByATeDATVFATObAADwATQLAAACATUJATTZAABMAAAeAAAKATdZATYJAABMATcLATbbAABCAAC-AAAKAAB0AAByAUPLAT4JATtTATkRAAAKATmZAABMATsFATpDAAASATrbAABCAAB6AAB0ATvbAABCAT3FAT2DATzRAADUAT1ZAABMAAAeAAByAAC-AUGRAT9TAT8ZAABOAAA2AT_bAABCAUFFAUEDAUDZAAEIAAA2AAByAAC-AUIbAABCAUOFAUNTAUMDAAASAAEaAADoAAC6AU3FAUkDAUbJAUabAUVRAAEEAUXTAAASAUZZAABMAACUAABcAUdTAAASAUjRAUiZAUhbAAB-AABcAAA2AAAKAUuJAUnZAABMAUtRAUsTAUrbAADgAABcAAByAADkAU2RAU1ZAU0TAUzbAAAeAABcAAByAAA2AAC4AVDJAVCDAVBTAU8ZAABMAVARAU_bAADgAABcAAB0AAA8AAACAVNRAVMDAVLTAVKZAVJbAAAeAABcAAA2AAA8AAACAAC6AV2bAVRLAABCAVlNAVkFAVVDAADwAVdJAVcTAVZRAADgAVbZAABMAAA0AAByAVjRAViTAVhZAAAeAADyAAByAAC4AABKAV1DAVuJAVtTAVqRAADgAVsZAABMAAA0AAAQAV0RAVzTAVyZAAAeAAA2AAAQAAAuAACyAWaDAWLNAWKFAWJTAWCRAV9JAADsAV_LAAACAWBZAADuAAAsAWELAAACAWIJAWHZAABMAAA0AADCAABQAABKAWZTAWURAWTLAWQJAAAKAWSZAABOAAA2AABcAWYJAWXZAABMAAA0AAAuAABQAABGAcxHAYedAWfFAAAAAXNDAW2LAWjNAACuAW1VAWmTAABWAWuJAWpRAADMAWrZAACaAWtbAABeAAAeAW0RAWxZAAA0AWzbAABeAACoAAAoAAC8AXMTAW5VAABWAXDRAXCNAW9JAAEQAW_ZAACEAXBbAABeAAAsAAC8AXLJAXKNAXHZAAA2AXJbAABeAABUAAC8AAAoAAA-AYJNAX2VAXjJAXaLAXTRAAAuAXVTAAAQAXXZAAA2AXZbAABcAAAeAXcRAAAuAXiTAXfZAAA2AXhbAABQAABUAAA-AXtLAXsRAXnTAAAQAXpZAAA0AXrbAABcAACoAAAoAX1RAX0TAXxZAAA0AXzbAABQAAAsAAA-AAAoAYILAX5bAABcAYBZAX8JAAA2AYARAX_TAACUAAASAAAoAYHJAYGRAYFTAAAKAAASAAB-AAC0AADaAYdVAYcTAYNbAABQAYVZAYULAYRJAAD6AYTRAAA0AAAoAAACAYbJAYaLAYZRAAAKAADOAAACAACAAADGAAC8AbgNAZtFAZGVAY3LAYkDAAACAYuJAYnRAAAuAYpTAAAQAYrZAACKAYtbAACcAAAeAY2RAYxTAAAQAYzZAACIAY1bAACcAACoAAAoAZFTAY6bAABiAZAJAY9RAAAuAY_ZAACKAABUAZERAZDZAACIAAAsAAAoAAA-AZcLAZRJAZKZAACKAZMbAACcAZQRAZPTAAAKAABQAAA0AZTbAACcAZbZAZWnAAAkAZaRAZZTAACMAABQAAAoAABEAZsbAZlJAZgZAACKAZkRAZjTAADiAAA-AAA0AZrRAZqTAZpZAAAeAABEAAA-AAAoAADeAanDAaUVAaDLAZ6JAZzZAACaAZ1RAAAuAZ3TAAAQAZ5bAABeAAAeAaCRAZ9ZAACwAZ_TAAAQAaBbAABeAACoAAAoAaTTAaMJAaHZAACGAaJRAAAuAaLbAABeAABUAaSRAaPZAACEAaRbAABeAAAsAAAoAAA-AaWbAABeAamLAafZAaaJAACaAaeRAadTAACEAABQAAAoAalJAakRAajTAAAKAABQAAA0AABEAADeAbNVAa6LAarTAAAQAazJAauRAAAuAayZAaxbAAAsAABIAABuAa5ZAa4RAa3bAAEMAABIAAAoAACsAbEJAa9RAAAuAbDZAbCTAbBbAACCAABIAAA-AAB2AbMZAbLRAbKTAbJbAAAeAABIAAA-AAAoAABsAbfLAbeTAbXJAbSRAAAKAbWZAbVbAAAsAABIAAA0AbdZAbcRAbbbAAAeAABIAAAoAABEAAASAADaAcwVAcJFAb2RAbtTAbmZAACIAbobAABiAbsJAbrLAAAKAABcAAA2Ab1bAbwZAACIAb0JAbzLAADWAAA-AAA2AADSAcATAb_JAb6bAABiAb-LAb9ZAAEWAADQAABcAAAoAcIbAcHJAcGLAcFZAAAsAADQAAA-AAAoAADSAcdDAcMbAABeAccTAcVRAcULAcRJAAAKAcTZAACEAAA2AABcAcbJAcaLAcZZAACaAADQAABcAAAoAADSAcvLAcuTAcnJAciRAAAKAcmZAclbAAAsAABIAADQActRAcsZAcrbAAAeAABIAAA2AAAoAADGAAACAAC8AfRFAeIDAdZNAc2LAAACAdYTAc5VAAASAdJdAdCJAc9RAADsAc_ZAAA2AdBbAABIAABUAdIRAdFZAABuAdHbAABIAAAsAAAoAdRJAdMRAADsAdQZAdPbAACAAADeAAA0AdXRAdWZAdVbAAAeAADeAABEAAAoAAA-AdxdAdwVAddTAAASAdnRAdmLAdhJAADUAdjZAAA0AdlbAABIAACoAAA-AdvJAduLAdrZAABsAdtbAABIAAAeAAA-AAAoAAC8AeHVAd0TAAASAd-RAd9bAd8LAd5JAADUAd7ZAAB-AAA2AAA-AADSAeGJAeFLAeEZAeDbAAAsAADSAADQAAA-AAAoAAC8AfQLAfPTAesNAeNVAAAQAeddAeWJAeRRAAAKAeTZAAA2AeVbAABcAAB6AecRAeZZAACUAebbAABcAACgAAAoAelJAegRAAAKAekZAejbAAAsAABGAAA0AerRAeqZAepbAAAeAABGAABEAAAoAe-dAe9VAe2JAexRAAAKAezZAAD6Ae1bAABQAAB6Ae8RAe5ZAAA0Ae7bAABQAACgAAAoAAC8AfGJAfFbAfCRAAAKAfEZAAAsAADQAAAwAfORAfNVAfMZAfLbAAAeAAAwAAA2AAC8AAAoAAByAAAIAgdNAgcVAfzLAfWTAAAQAfmJAffbAfaRAAAuAfcZAAAsAfedAABcAAB0AfldAfiRAAAuAfkZAAA2AAAeAAC-AfyRAftZAfqbAAEMAfsdAAA0AAC-AfxbAfwdAABcAABoAACoAAAoAgHdAf-JAf9TAf4RAAAuAf6ZAAA2Af8bAABQAABUAAA-AgGRAgFTAgCZAAA0AgEbAABQAAAsAAA-AAAoAgbDAgSJAgLRAAAuAgRTAgQZAgPbAACCAABwAAB0AAA-AgaRAgZTAgYZAgXbAAAeAABwAABoAAA-AAAoAAAIAABKAAAUA0uXAqjPAkOHAhvFAgkNAAAUAgmVAABKAhQLAg9dAgqDAAAIAg0JAgtRAAAoAgvTAAA-AgxZAABoAgzbAABwAAAeAg8RAg3TAAA-Ag5ZAAB0Ag7bAABwAACCAAAuAhHJAhARAAAoAhCTAAA-AhGZAhFbAAAsAABQAAA0AhJTAAA-AhPRAhOZAhNbAABUAABQAAA2AAAuAhuTAhfJAhURAAAoAhaZAhXbAACoAhZdAABoAABcAhebAhddAAC-AAA0AAEMAhnbAhidAAC-AhmRAhlZAAAeAAA2AAAuAhtRAhsZAhrdAAB0AABcAAAsAAAuAAAQAi5DAhyLAAAIAh0TAAByAiYNAiHdAiAJAh5RAAAoAh7VAAC8Ah9ZAAA2Ah_bAAAwAAAeAiCbAAAwAiGRAiFZAADQAAAsAAAKAiJVAAC8AiRJAiMRAAAoAiQZAiPbAACgAABQAAA0AiXRAiWZAiVbAAB6AABQAAD6AAAKAi4VAipdAiiJAidRAAAoAifZAABEAihbAABGAAAeAioRAilZAAA0AinbAABGAAAsAAAKAixJAisRAAAoAiwZAivbAACgAABcAACUAi3RAi2ZAi1bAAB6AABcAAA2AAAKAAAQAjpNAjSdAi9VAAC8AjRTAjIRAjBJAAAoAjDLAAA-AjFZAADQAjHbAADSAAAsAjKbAADSAjMLAAA-AjQJAjPZAAA2AAB-AADUAAASAjUVAAC8AjoTAjfRAjYJAAAoAjaLAAA-AjeZAjdbAAAeAABIAABsAjhLAAA-AjnJAjmZAjlbAACoAABIAAA0AADUAAASAkNLAjsTAAA-AkMVAj9dAj2JAjxRAAAoAjzZAABEAj1bAADeAAAeAj8RAj5ZAAA0Aj7bAADeAACAAADsAkFJAkARAAAoAkEZAkDbAAAsAABIAABuAkLRAkKZAkJbAABUAABIAAA2AADsAAASAAACAoidAlhNAkSVAAC8Ak6FAknDAkWLAAACAkYTAADGAkgJAkbRAAAoAkdZAAA2AkfbAABIAAAeAkmRAkjZAADQAklbAABIAAAsAAAKAk5bAkqTAADSAkyRAktJAAAoAkvLAABcAkxZAADQAACaAk0LAABcAk4JAk3ZAAA2AACEAAAKAABeAlORAlFTAk-bAADSAlAJAAAoAlCLAAA-AlEZAADQAAAsAlHJAAAoAlNbAlKLAABcAlMZAADQAAEWAABiAlYTAlRbAADSAlXZAlUJAAA2AlWLAAA-AADWAACIAlgZAlfbAlcJAAA2AleLAABcAAAKAABiAACIAnVFAmcDAl3VAlmLAADaAloTAAASAlwJAlrZAABEAltRAAAoAlvbAABIAAAeAl2RAlzZAAA0Al1bAABIAAAsAAAKAmLLAmCJAl7ZAABsAl9RAAAoAl_TAAA-AmBbAABIAAAeAmKRAmFZAAB2AmHTAAA-AmJbAABIAACCAAAuAmbTAmUJAmPZAACsAmRRAAAoAmTbAABIAAEMAmaRAmXZAABuAmZbAABIAAAsAAAuAAAQAmwVAmvbAmgLAADeAmoZAmjJAABEAmlRAAA0AmnTAABQAAAKAmuJAmrRAAAoAmtTAABQAACEAACaAABeAnCLAmzTAAA-Am7JAm2RAAAoAm6ZAm5bAAAsAABeAACEAnBZAnARAm_bAABUAABeAAAuAACGAnMJAnFRAAAoAnLZAnKTAnJbAACoAABeAAAQAACwAnUZAnTRAnSTAnRbAAAeAABeAAAQAAAuAACaAn9VAnoLAnZbAADeAnhJAncRAAAoAneTAAA-AngZAABEAAAeAnnZAnkRAAA0AnmTAAA-AADiAACKAn0JAnzbAnsZAABEAnynAnvRAAAoAnxTAABQAACMAAAkAACcAn8ZAn7bAn4RAAA0An6TAABQAAAKAACcAACKAoNLAoATAAA-AoMbAoHJAoERAAAoAoGZAAAsAACIAoLRAoKZAABUAACKAAAuAABiAohDAoYJAoRRAAAoAoXTAoWZAoVbAACoAACcAACIAAAQAogRAofTAoeZAodbAAAeAACcAACKAAAQAAAuAAACAqiFAp1DAo6NAonVAAC8AopTAADGAo5bAoyZAotJAACAAovLAAACAoxRAADOAAAKAo0LAAACAo4JAo3RAAAoAAA0AAD6AABQApOVAo9LAADaApNbApGZApBJAAC0ApDRAAB-ApFTAAASAAAKApMJApJRAAAoApLTAAASAACUAAA2AABcApiJApZLApSRAAAoApUTAAA-ApYZApXbAAAsAABQAAA0ApbRAAAoAphTApgZApfbAACoAABcAAA0AAAQApsLAprRApmTAAA-ApqZAppbAABUAABQAAA2AAAuAp0RApzTApyZApxbAAAeAABcAAA2AAAQAAAuAqNLAp4TAAA-AqMVAqDRAp8JAAAoAp-NAAC8AqCZAqBbAABUAABeAAA2AqFNAAC8AqLJAqKZAqJbAAAsAABeAACEAAEQAABWAqhNAqQVAAC8AqgTAqZJAqURAAAoAqYZAqXbAACoAABeAAA0AqfRAqeZAqdbAAAeAABeAACaAADMAABWAACuAAAAAwvHAuqdArzVArMbAqpDAABGAq5NAqsTAABQAqyRAqvJAAAuAqxZAAA0AABMAq0LAABcAq4JAq3ZAAA2AABOAAAKAq7FAABKAq9TAABQArFRArELArBJAADCArDZAAA0AABMAAACArLJArKLArJZAAAsAADuAAACAADsAryLArfNArQDAACyArYJArTRAAAuArVTAAAQArXZAAA2AAAeAraTAAAQAreRArdZAAA0AABMAADgArhFAABKArxDArqJArlRAAC4ArnTAAByArpZAADyAAAeArsTAAByArwRArvZAAA0AABMAADgAADwAABCAtjNAs0LAsNFAsCJAr5RAAC6Ar7DAAACAr9TAAA8Ar_ZAAA2AsBbAABcAAAeAsEDAAACAsGTAAA8AsMZAsJRAAB0AsLbAABcAADgAABMAshDAsYJAsRRAAC4AsTZAAA2AsVTAAByAsXbAABcAAAeAsgZAsbRAADkAsdTAAByAsfbAABcAADgAABMAsrJAsqTAslRAAAKAsnZAAA2AspbAABcAAB-AAASAstbAABcAszRAsyTAsxZAACUAABMAAASAAEEAtMJAs_RAs-bAs5FAAC6As7TAADoAs9DAAEaAAASAABCAtJTAtIbAtDFAAC-AtFDAAByAtHZAAA2AAEIAABCAtLZAAA2AABOAtYTAtXbAtQFAAC-AtSDAAByAtWRAtVZAAAeAABMAADUAABCAtiRAthZAtcFAAB0AtgDAtfbAAB6AABCAAASAABMAAAKAuPTAt6RAtnDAAByAtxFAtqZAAB0AtwJAttLAAAKAtvbAAC-AABCAABMAt5bAt4LAt1JAAAKAt3ZAAAeAABMAAACAADwAt8DAAByAuGFAuFZAuEJAuBLAAD-AuDbAAC-AABCAAAuAAD0AuOZAuNJAuMLAuLbAAAsAADwAAACAAAuAAD0AupLAuobAufJAuYFAuVRAAD8AuXZAAAsAAD0AueDAubRAAC4AudZAAAsAAD0AAASAunRAumZAujFAAB0AulDAAB6AAASAABMAAAuAADmAAAQAwuNAv7LAvYJAu5FAuwRAAC6AuyVAABKAu0TAAA8Au4ZAu3bAAAsAABQAAA0AvFDAu8VAACyAu-RAAC4AvATAAByAvEZAvDbAAAsAABQAAA0AvPVAvIRAAAuAvKTAAAQAvOZAvNbAAAsAABIAABuAvXTAvSRAAAKAvWZAvVbAAAsAABIAAA0AAASAvmVAvbFAABKAvlZAveDAACyAvgTAAAQAvkRAvjbAAEMAABIAAEOAAA6Av6ZAvxTAvqFAAA8AvsDAAByAvwRAvvbAAAeAABIAADKAv5RAv4bAv1FAAEGAv3DAAB6AAASAABQAADKAAA6AwVJAwIFAv_VAABKAwHTAwCRAAC6AwGZAwFbAADYAABCAAA0AAAMAwUDAwLTAAByAwTVAwORAAAuAwSZAwRbAAB8AABCAABOAAAMAAB4AwtZAwiTAwZDAAByAwhFAwcVAABKAwgRAwfbAAAeAABCAADKAAB4AwsVAwlFAABKAwrDAwqRAwpbAAB6AABCAAAKAAB4AAAMAAA6AAAEAzZdAyINAxdLAw0bAABcAxKJAw_RAw4VAAAuAw8FAw7DAAACAABeAw-TAAAKAABiAxBZAAA2AxJDAxEFAAACAxIVAxHTAAAQAAAeAACIAABeAxcDAxNFAAACAxVVAxQTAAAQAxURAxTZAAA0AABMAADgAxbRAxaTAxZZAACUAABMAABiAACWAABeAxzJAxybAxnVAxiRAAAuAxkTAABQAxmZAAA2AABOAxrFAxqDAABIAAAIAxxTAxuRAADoAxwZAAA2AACIAADIAABCAyHbAyGDAx3FAABIAx_VAx6TAABQAx-RAx9ZAAA0AABMAAAKAyFTAyERAyDZAAAeAABMAACWAADIAAAIAABCAzYFAyzDAygVAyNbAABIAyXZAyWLAyRJAABsAyTRAAA0AyVTAAASAADgAABCAyfJAyeLAybRAADUAydTAAASAAAeAABCAABMAyibAABIAyyTAyrZAyqLAynJAABsAypRAABuAAAuAABCAyxJAywLAyvRAAAKAAD0AABCAABMAADmAzXLAzGVAzFbAy-JAy5RAADCAy7TAABQAy9ZAAAsAACEAzATAABQAzERAzDZAAA0AABMAACeAABeAzWTAzPJAzKRAAAKAzOZAzNbAAAsAABeAAD0AzVZAzURAzTbAAAeAABeAAAuAABMAAAqAAAIAAAUA0tNA0sFA0DDAzeLAAACAzyJAzpTAziRAADsAzkVAAASAzoZAznbAACAAABCAAA0AzxVAzsRAAAuAzwZAzvbAACAAABCAABOAAAMA0CZAz7TAz2VAAASAz6RAz5bAAAeAABCAADKA0BVA0ARAz_bAAB-AABCAAAKAAAMAAA6A0ZJA0YLA0PTA0IRAAAKA0KVAAAQA0OZA0NbAAAsAABeAAA0A0XVA0SRAAAuA0WZA0VbAAAsAABeAACEAABWAAAIA0rZA0qLA0jTA0eVAAAQA0iRA0hbAAAeAABeAADKA0pVA0oRA0nbAAEMAABeAACeAABWAAAIAAA6AAAAAAAEA80dA3zNA2MbA0zLAABcA1nTA02VAABQA1MFA05DAABIA0_JA08RAADoA0-ZAAA2AABYA1HPA1CHAAAUA1GRA1FZAAAeAACaAAC4A1LRA1KZAAAeAABMAAAoA1mHA1bPA1QDAAAwA1WJA1TRAADoA1VZAAA2AABYA1aRA1ZZAAAeAAEUAADUA1hJA1eRAADoA1gZAAA2AABYA1lRA1kZAAAeAABMAAAoAABKA2LPA16HA1rFAAAUA1tDAAAwA15VA10JA1xRAAAuA1zZAAA2AABYA14RA13ZAAA0AACOAAAKAAASA2KDA19FAABIA2JVA2EJA2BRAAAuA2DZAAA2AABYA2IRA2HZAAA0AACOAAAKAABKAAByAAA-A3yTA2zLA2QVAAAQA2iFA2TDAAACA2hHA2WPAAAUA2cJA2ZRAAAKA2bZAAA2AABYA2gRA2fZAACUAABMAAAoAABeA2yHA2xDA2mPAAAIA2sJA2pRAAAKA2rZAAA2AABYA2wRA2vZAACUAABMAAAoAABgAABKA3xPA3WHA3HJA2-VA25DAAAqA27RAAAuA29ZAAA2AABYA3AFAAAUA3GDA3DRAACeA3FZAAA2AABYAABgA3VRA3OVA3LDAAAqA3NZAAA0AAAsA3QFAAAUA3UDA3TZAAESAAAsAABgAACiA3wDA3jFA3eRA3bJAADsA3dZAABuAAAsA3iJA3hZAAA2AABYAACiA3vVA3qJA3nRAAAuA3pZAAA2AABYA3uRA3tZAAA0AAAsAACiAABKAABeAABCAABAA69VA5iTA4rRA34bAABQA4SDA37FAAASA4LHA4EPA3_JAACeA4BLAAAIA4DZAAA0AAAsA4KLA4HJAAAKA4JZAAA0AABMAABCA4RLA4OJAAAKA4QZAAA0AACKAACcA4qHA4jPA4cFA4XJAACWA4ZLAADIA4bZAAA0AAAsA4iLA4fJAAAKA4hZAAA0AACAAAACA4pLA4mJAAAKA4oZAAA0AABMAABCAABeA4tbAABQA5PJA5ADA4xFAAASA47HA42PA41ZAACkAABYA46LA45ZAAD6AABYAABCA4_LA4-ZAAD6AABYAACcA5OHA5JPA5IZA5FFAABoA5HLAAD6AAACAABYA5NLA5MZAAD6AABYAABCAABeA5ZFA5YPA5TDAAASA5XHA5WLAADIAACiAABeAAAoA5hHA5gPA5fDA5eLAAAIAACiAAECAAAoAAC6A6eLA6dbA56FA5nDAABIA5xRA5wHA5rPAABwA5tJAADCA5vZAAA0AABMAAByA55HA50PAABwA54JA53ZAAAsAABYAAAoAAByA6IJA6BHA5-RAADCA6AZAAAsAABYA6HnA6ERAADCA6GZAAAsAABYAAAkA6WRA6THA6QDA6NPAAAIA6PZAAA0AABMA6SZAAA0AADEA6VZAAA0AACKA6cDA6bHA6aPAAAIAAAoAAC6AADsAABAA68PA61HA6wJA6nFA6kRAACWA6mZAABoAABYA6vDA6ubA6rRAACSA6tZAACgAABYAABAAAACA60RA6zZAAA0AACOAAAKA67FA66DA65bAABIAABAAAByAAA8AAA-A8zPA8MFA75LA7UDA7LJA7EZAABsA7GbAABIA7KRA7JTAAAKAABAAABYA7TRA7ObAABIA7STA7RZAABuAABmAABAAAAuA7oHA7fJA7YZAABoA7eRA7bTAAAKA7dbAABwAABAAABYA7nRA7mZA7jTAABkA7lbAABwAABAAABmAAAuA74TA7xJA7sRAAAKA7wZA7vbAAAsAABeAABYA73RA72ZA71bAAAeAABeAABmAAAuAAByA8LbA8KTA79DAABIA8JHA8EJA8BRAADqA8DZAABoAABYA8IRA8HZAAAeAABmAAAuAACyAAAQAACmA8yHA8hDA8QLAAAIA8gTA8ZJA8URAACeA8YZA8XbAACgAACmAABYA8fRA8eZA8dbAAAeAACmAABmAAAuAAAQA8xTA8wbA8rJA8qLA8nRAAAKA8pZAAAsAABYAAACA8vRA8uZAAAeAABmAAAuAABgAAASAABKAAC8BA6VA_JNA-CTA9bFA86LAAAQA9IJA89RAAAuA9HZA9AbAACCA9CDAAASA9GHA9FPAAAUAABCAABeAABYA9UPA9LHAAAUA9NDAAASA9TRA9SZA9RbAAAeAABeAACaAAC4A9aZA9ZRA9YbAAAeAABCAAAoAAA6A-BHA9eLAAAQA9wPA9hDAAAqA9pJA9kRAAAuA9oZA9nbAACCAABIAABYA9vRA9uZA9tbAAAeAABIAABsAAD2A94JA93bA90RAAAuA92ZAACCAABYAABCA-AZA9_DA9-RA99bAAAeAABCAAAoAAB4AAA6AAAAA_IbA-lFA-SJA-HRAAAuA-RZA-KDAACAA-QHA-NLAAAsA-PPAAAUAAA-AAByAABYA-ePA-VHAAAUA-dDA-YLAAACA-cRA-bZAAB-AACOAAAKAAByA-kZA-jLA-iRAAEMAAAoAAA-AAA6A_HDA_GHA-3PA-wZA-rJAACgA-tLAAAIA-vRAAEAAAAKA-yLAAAIA-2JA-1RAAAuAABYAACOA-_JA--LA-7RAAAuA-9ZAAAsAABYAAA-A_FZA_ELA_DRAAEMAAAoAAA-AAA6AAAAAAAaAAAyBA5PBASTA_9HA_qJA_ZLA_QFAADIA_SDAAAIA_URAAAKA_YZA_XbAAAsAABIAABYA_hFA_cRAACWA_gZA_fbAACqAABcAABYA_pDA_kRAACeA_oZA_nbAACgAABcAABYAAACA_8RA_zFA_uLAADIA_yZA_xbAAAeAABcAAA2A_7ZA_2bAAAeA_6DA_5LAAAIAABcAABIAAA2AAAgBARFBAADAAASBAQLBAJRBAEJAAAKBAIZBAHbAAAeAABeAAA2BAPJBAOZBANbAAAsAABeAABYAAAgAACuAAAABA4LBA3bBAoJBAfHBAYDAAAIBAeFBAbRAACWBAdZAAAsAABYAAAaBAnFBAmDBAjRAADUBAlZAAAsAABYAAByAAAABA2RBAxFBAwZBAtHAAEKBAvDAAB-AAByAAA2BA1HBA0DAAAIAAAaAAAAAAAgAAAyAACQAAAEAAAW"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0343


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0343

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0343


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0343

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0343


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0343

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0343


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0343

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

#print axioms checked_016
#print axioms checked_017

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0343


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0343

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0343
