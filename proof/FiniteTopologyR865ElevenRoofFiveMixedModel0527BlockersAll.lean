module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0527

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1280, 1920, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [68, 72, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [130], [132], [72], [258], [260], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49158, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨792, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1066576, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨1539, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨102, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1068032, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51715, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1067523, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13056, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51496, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨63792, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1064966, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1067304, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2376, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨1637, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨12312, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1320, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨38240, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55832, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40965, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59904, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨13669, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨55552, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12365, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨1067568, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24624, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨36936, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14920, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨20520, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨3125, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24579, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨560128, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13864, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨559619, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨571944, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12331, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3078, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨23624, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1575936, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15435, ⟨[(2,6), (3,6), (1,7), (4,7), (3,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨39976, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1622, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨13571, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨44035, ⟨[(2,6), (3,6), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22880, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨14672, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨27728, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨21760, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨557152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41040, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14691, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨39168, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3155, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨50693, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49965, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49205, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨811, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨1572960, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14597, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨22040, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24677, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨27653, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨38430, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36893, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24662, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨21251, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨20558, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨22790, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41800, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37712, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2350, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨2333, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨26925, ⟨[(2,6), (4,6), (1,7), (3,7), (1,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨1065013, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22837, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨42502, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1358, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨845, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨42592, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13616, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨49235, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572870, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14646, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (2,9)], [72]⟩⟩,
  .edge ⟨44080, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49995, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50504, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41014, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15405, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨36910, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20507, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨25880, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨37731, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26910, ⟨[(3,6), (4,6), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨43288, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37637, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21349, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨21296, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨37686, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38150, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38445, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨559400, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43307, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21334, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨1573677, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2565, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨1307, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨41059, ⟨[(2,6), (3,6), (3,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23581, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25384, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨39963, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25422, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨41774, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2659, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨42270, ⟨[(3,6), (4,6), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065043, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22867, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨23115, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨27232, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨50461, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27142, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨38197, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23070, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨39448, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51483, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22093, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨13902, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [72]⟩⟩,
  .edge ⟨13654, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [72]⟩⟩,
  .edge ⟨38227, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2614, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨42315, ⟨[(2,6), (3,6), (1,7), (4,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25933, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨39467, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14894, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [72]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AhgdARbXAESfAAFVAAAWABxLAAINAAAEAAmTAALJAAA4AANbAAA2AATRAAQHAAAgAASZAAA-AAAsAAZDAAWBAAAaAAYFAAAAAAAIAAhFAAcBAADoAAgHAAfZAABMAABsAADqAAlHAAkZAABMAAEUAACwABGRAApHAAAgAArZAAA-AA1FAAuDAAAAAA0BAAxJAACGAAzbAAA0AAAsAAASABBDAA8BAA5JAAACAA7bAABQAAAsABAJAA_bAABGAABAAAAIABFJABEbAABGAAESAABqABcDABJFAAAAABTBABMJAAACABSHABPZAABMABRbAABQAAAeAAAKABbHABaJABXZAABMABZbAABGAAAeAAAIAACyABwBABnFABgJAACGABmHABjZAABMABlbAAA0AAAeAAAKABvHABuJABrZAABMABtbAABGAAAeAABqAACwAAASAC_TAB0bAAA2ACUDAB3BAAAaACDZAB6RAAA-ACCHAB9JAAAyAB_FAAAAACBNAABIAAAIAAAuACFFAAAAACNNACIJAAA6ACMHACLRAAAoAAC2AAAsACTHACSJACRRAAAKAAA8AAAIAABAACqRACXZAAA-AChHACaNAAAoACgFACdBAADoACfJAAAKAAACAAAUACpBACkFAADoACoNACnJAAA6AAAsAAAUAABaAC-HAC1JACuZAAAyACwNAAA6AC0FACzBAADoAABsAAAUAC9BAC4FAADoAC8NAC7ZAABIAAC2AAAUAAACAAAuADnRADCZAAA-ADWDADVJADGFAAAAADONADJBAAC4ADLHAAAoADNbAAB6AABUADUBADRHAAEOADTbAABQAABUAAAqAAAQADmJADdNADaHAAAoADcbAAB6AABUADlFADkBADhHAACmADjbAAA0AABUAAASAAAUAAAQAD9DADqFAAAAAD8JADzNADubAAB6ADyHADxZAABIAAAeAAAuAD7BAD6HAD3ZAADKAD5bAABQAAAeAAAuAAAqAAAQAERBAEQJAEHFAECbAAA0AEGHAEFZAACWAAAeAAAuAEPNAEOHAELZAABIAENbAAB6AAAeAAAuAAAUAAAQAAASAKUNAGFLAEWVAABgAFADAEZFAAAUAEtBAEcTAAD4AEeJAAACAEmHAEhRAAAoAEjZAABMAElbAABQAAAeAEsRAEpZAABwAErbAABQAAAsAAAKAE_bAEwTAAECAE4RAEzHAAAoAE1JAABGAE3ZAABwAACWAE6JAABGAE-HAE9ZAABMAADUAAAKAAA0AFcTAFDJAAA6AFFbAAECAFPHAFIRAAAoAFKZAABMAFOFAFNBAADoAABsAADcAFXFAFSBAADoAFWRAFVZAABwAAAsAADqAFbRAFaZAABwAAAsAAD6AFwRAFfHAAAoAFvBAFoFAFjJAAAIAFlZAABwAFnbAACQAAAsAFqZAABwAFuJAFtbAABGAACuAACUAAASAGEBAF7FAF0JAAAIAF6HAF3ZAABMAF5bAACQAAAeAAAKAGDZAF-HAABMAGCJAGBbAABGAACuAAAKAADcAAASAH1VAGwDAGJFAABeAGdBAGMJAACAAGOTAAASAGWHAGRZAABiAGTRAAAoAGVbAABQAAAeAGcRAGZZAAB2AGbbAABQAAAsAAAKAGvbAGgJAAB0AGoZAGjHAABiAGlRAAB2AGnTAABCAAAKAGuHAGrRAAAoAGtTAABCAADUAACWAAA0AHIJAGzTAAA6AG1bAAB0AG7HAG4RAAAoAG6ZAABiAAAeAHDFAG-BAAAIAHCRAHBZAAB2AABaAACIAHHRAHGZAAB2AADIAAD2AHgHAHfBAHUFAHNZAABiAHPRAAAoAHRTAADoAHTbAACSAAAeAHWZAABiAHYpAAAYAHaRAAAoAHeTAHdbAABCAADEAADaAAACAH0BAHrFAHkbAACSAHmTAADoAHqRAHpZAAB2AAAsAAAKAHzZAHuRAAB2AHyTAHxbAABCAADEAAAKAADIAAACAJpDAIgFAINJAH6BAAAIAIEHAH9RAAAoAH_TAAA6AIBZAACcAIDbAACYAAAeAIMRAIHTAAA6AIJZAACeAILbAACYAABUAAAuAIfTAIQBAADoAIYHAITRAAAoAIVZAACcAIXbAAEGAAC2AIeRAIbZAACeAIdbAAEGAAAsAAAuAAAQAJEBAIzJAIkTAAA6AIsHAInZAADKAIpRAAAoAIrbAABQAAAeAIyRAIvZAAD-AIxbAABQAABUAAAuAJDTAI8HAI3ZAAEAAI5RAAAoAI7bAABQAAC2AJCRAI_ZAACaAJBbAABQAAAsAAAuAAAQAJWHAJHRAAAoAJPJAJKTAAA6AJOZAJNbAAAsAAA0AADUAJVZAJUTAJTbAABKAAA0AAAQAAEIAJgJAJZTAAA6AJfZAJeRAJdbAAByAAA0AAAuAADeAJoZAJnRAJmTAJlbAAAeAAA0AAAQAAAuAACWAJ_TAJsJAAA6AJ-BAJvFAADoAJ3HAJyRAAAoAJ2ZAJ1bAABKAADEAADcAJ9RAJ8ZAJ7bAAAeAADEAADIAAAuAAACAKTJAKSBAKDFAAAIAKLHAKGRAAAoAKKZAKJbAAAsAACuAADcAKRRAKQZAKPbAAByAACuAADIAAAuAAASAAAQAOyFALrDAKYVAABeAK8LAKtJAKcTAAEYAKmHAKfRAACkAKhBAAACAKjZAABMAKlbAABGAAAeAKobAABGAKsRAKrZAACeAABIAACgAK7bAKwTAAEGAK2HAKzRAACkAK1ZAABMAACiAK6RAK5ZAACeAABIAAAKAAB6ALWTALJRALAZAACeALCbAAEGALEpAAAkALIHALHJAAAKAAB6AABIALLpAAAkALNbAAEGALVZALUnALTHALSJAAEKAAB6AAAuAAB4AAAwALqbALjRALaZAACeALinALdpAAAkALhHALgJAADQAAAQAABIAAB4ALpHALoJALnZAAAsAAAwAAAQAAAuAAC0ANbLAMoJAMDVAL6HALxRAAAuALzTAAAQAL1BAABOAL3ZAABMAL5bAABGAAAeAL8TAAAQAL-bAABGAMCRAMBZAAB2AABIAACgAMXBAMOHAMHRAACmAMJTAADoAMLZAABMAMNbAABGAAAeAMQTAADoAMWZAMTRAACsAMVbAABGAACgAABIAMnTAMgHAMbRAAAKAMdZAABMAMfbAABGAABsAMmZAMjRAADYAMlbAABGAAEaAABIAAASANCHAMzVAMybAMtRAAAuAMvTAABCAMxZAABMAACiAAB6AM7RAM6bAM3BAACoAM5TAADwAAASAAB6AM9ZAABMANBBANATAADoAACiAAEWANabANLVANGTAABCANKRANJZAAB2AABIAAAKANTBANOTAADoANSRANRZAACMAABIAAAKANZRANYTANXZAAAeAABIAAASAADqAAB6AOLVAN0BANfbAACSANzJANoHANjRAACmANlTAADoANnZAADuAAAeANynANrpAAAYANtTAADoANxRANwZAAB2AABIAACgAAB4AAB6AOKbAN3TAABCAODRAOCnAN7pAAAYAOBJAN-HAADMAOAZAAB2AABIAAACAAB4AOJHAOIJAOHZAAAsAADOAAACAACIAADsAOfBAOOTAADoAOebAOXRAOWJAOTHAACmAOVZAACMAABIAAAQAOdHAOcJAObZAAAsAAAwAAAQAAAuAAC0AOxbAOwJAOpHAOoTAOlRAAAKAOnZAAAsAAAwAAASAOvRAOuTAOtZAAAeAABIAAASAAAuAAACAADsAQKLAPfJAO2bAABGAPITAO5VAAAQAPHBAO8DAAACAPCHAO_RAAAKAPBZAABMAADcAPGRAPFZAADYAABIAACwAAA0APUHAPPVAPMRAAAuAPOZAABMAAAeAPTDAPSBAAACAAA0AACuAPeBAPXDAAACAPdVAPcRAPbZAAB2AABIAACgAACuAAA0AP1HAP0bAPpVAPkRAAAuAPmTAABCAPoZAABMAACiAPzBAPsDAABQAPwRAPvTAADwAABqAPyZAABMAADcAAAIAAB6AQJbAQIBAP5DAABQAQBVAP8TAABCAQARAP_ZAAB2AABIAAAKAQHRAQGTAQFZAAAeAABIAABqAACwAAAIAAB6ARaDAQxBAQeVAQPTAAASAQRbAABQAQdJAQYHAQVRAADqAQXZAADKAAAeAQcRAQbZAAB2AABIAACgAAB6AQgbAABQAQwTAQpZAQoJAQlHAADKAQnRAACaAAAuAAB6AQvHAQuJAQtRAAAKAAAwAAB6AABIAAC0ARHVARGbAQ9ZAQ2RAAB2AQ4TAABCAQ8HAQ7JAAAsAAAIAACyARFHAREJARBRAADMARDTAABCAADUAAAIAABIAAA0ARZTARYJARRHARMRAAAKARQZARPbAAAsAAA0AAAwARXZARWRARVbAAAeAAA0AAAuAABIAAAIAAAqAAAUAXPLAUCNARffAAAEASzFARiDAAAUASEVARzTARmJAAAQARobAABCARuHARrRAAAuARtZAABMAAB-ARyRARxZAAB2AAAsAADSASDbAR2BAACQAR4JAABGAR-HAR7RAAAuAR9ZAABMAAB-ASCRASBZAAB2AAEMAAAKAABcAScBASHbAACQASJpAAAGASbTASSRASNHAACyASPJAAAIASRZAADWAAAsASanASVJAAAIASZHASYZAABMAAB-AADSAABSAABcASybASxnASgJAABGASqHASjpAAAGASpTASmRAADwASoZAABMAAB-AAASASwRASvTASuZAAAeAADyAAASAADqAABSAABuATXVATGTAS3JAAAQAS5bAABCAS_RAS8HAAAuAS-ZAAB2AAAsATFBATEHATDZAABMAAB-AADSAAA0ATWBATVbATKJAABGATQZATNHAABMATPRAAB2AAAKATUHATTRAAAuAAB-AAEMAABcAADoAUBDATsBATbJAAACATdbAABQATlHATkTAThRAACIATjZAABMAAB-AABcATrRATqTATpZAACaAAAsAABcAADSAUAbAT3ZATwHAABMATyJAABGAT2RAT1TAAAeAADoAACmAT5JAABGAT_HAT-RAT9TAADwAADoAAB-AACWAAA0AABeAVyJAUzHAUGZAABMAUIbAABGAUeRAULTAAAKAUVBAUOVAAAuAUUfAURFAACGAUTDAAACAABeAABcAUXVAAAuAUdfAUcDAUbFAAAAAADoAAASAABcAUyfAUpFAUiBAACGAUkDAAAAAUoVAUnTAAAQAAAeAABsAUxBAUsDAAACAUwVAUvTAAAQAAAeAABeAACMAAB-AU1bAABGAVZTAU4VAAAQAVKDAVDFAU8fAAAAAU-pAAAkAVCRAVBZAADYAABIAAAoAVFBAAACAVJZAVIRAADYAAAoAABAAVYFAVTBAVOfAACGAVSRAVRZAADYAABIAAAoAVXRAVWZAADYAABmAAAoAABeAVxfAVmFAVdDAAAAAVfBAACGAVlZAVkVAVjRAAB2AAAoAAASAABKAVwBAVpDAAACAVvVAVuRAVtZAAB2AABKAAAoAABeAADoAABcAXOTAWlHAV8VAV3bAABCAV5RAAAuAV7ZAABMAAByAWSDAV_ZAABMAWJRAWCBAACIAWIFAWFfAAAAAWHbAADwAAB6AAAIAWRfAWMFAAAAAWQBAWPbAABQAAByAAAIAAB-AWkBAWjFAWcfAWXRAACEAWZZAABMAWbbAAA0AAByAWeZAABMAWiRAWhbAADwAAB6AAB-AABeAACAAXNRAW8ZAWpVAAB2AWzDAWsBAACaAWyFAWvfAAAAAWxbAAAeAAB6AAAIAW7BAW6FAW3fAADUAW5bAAAeAAB6AABeAACAAXMbAW_VAABCAXLfAXGDAXDFAAAAAXFBAABQAAAIAXKFAXJBAAA0AACAAABeAABIAAAsAAAoAAA6AeBVAZ6DAYfTAX6FAXVfAAAAAXnNAXYJAABqAXgRAXbHAACwAXdZAAB2AXfbAABCAAAsAXibAABCAXmHAXlZAACcAAB-AADSAXxRAXqZAAB2AXsbAABCAXwHAXvJAAAKAAB6AABIAX5HAX0bAABCAX4JAX3ZAACOAAB-AAB6AAAoAX8BAAASAX-bAABCAYOJAYNfAYCNAAAMAYIHAYFRAAAKAYHZAACOAACMAYMRAYLZAAB2AABAAAAoAAA0AYeNAYXRAYSZAAB2AYWHAYVfAADCAAA0AAAsAYdHAYcZAYbfAABIAAA0AACMAACmAAAIAZNRAY2FAYjfAAAAAYtNAYsbAYnHAACwAYpJAACYAYrZAAB2AAEMAABcAY1bAYwZAAB2AY0HAYzJAADMAAA6AABIAABcAZMBAY5bAABQAZDJAZCfAY9NAAC4AY_HAADqAZBZAAB2AABKAABcAZLNAZGZAAB2AZKHAZJfAADCAABcAAAsAAA6AADoAZlfAZQFAAAAAZkBAZbNAZUJAAC4AZaHAZXZAABIAZZbAABQAAAeAAAKAZjHAZiJAZfZAADKAZhbAABQAAAeAAA6AAAoAADoAZ5bAZyNAZvFAZqJAACYAZuHAZtZAACcAAB-AAAKAZxBAABQAADoAZ4HAZ3JAZ2ZAAAsAAB-AAA6AAAoAABcAbmTAatRAaYNAaLJAaAHAAAKAaCfAAAMAaEZAAB2AaKFAaHBAAAIAaJbAABCAABaAADIAaNbAABCAaPZAAB2AaXHAaWBAaTFAACyAaVfAADCAADEAAACAAAsAaabAABCAamfAalFAaeBAACCAakJAahHAAAKAajZAAB2AABaAAACAAAUAasJAapHAAAKAarZAAB2AABIAAB6AbPNAa8JAaxfAAAMAa1HAa0ZAACOAAB-Aa7FAa4BAAAIAa6bAABCAADiAACkAa-bAABCAbIFAbHBAbCfAACCAbGHAbFZAAEQAAB-AADSAAACAbOHAbNZAbMfAABIAADEAAC8AACkAblFAbcfAbTBAACCAbVbAABCAbbZAbaHAbZJAACOAAACAAAoAAB8AbebAABCAbkHAbjJAbiZAACOAAB-AAB6AAAoAAAUAdcNAchfAcOFAb7BAbyHAbtbAAA0AbvRAADCAbxZAABIAAAeAb0JAAAIAb6RAb3ZAAB2Ab5bAAA0AAAsAAAKAcFHAcEJAb_RAADCAcBZAABIAcDbAAB6AAAeAAACAcNJAcMRAcJZAAB2AcLbAAB6AABaAACIAAACAcYHAcXJAcSRAADCAcUZAABIAcWbAAB6AAAeAAEYAcgRAcfJAccZAAB2AcebAAB6AAEgAAEYAACkAdFFAc2BActRAcsbAcnHAAEcAcpJAAAIAcrZAAB2AAEMAABcAc1ZAcyHAcxbAABAAABcAc0JAAAIAAAKAAB-AdAHAc_bAc-JAc7RAADMAc9ZAAAsAAB-AAACAABcAdERAdDZAAB2AAEeAACIAdRRAdQBAdJZAAB2AdPHAdOJAdNbAADMAABcAAEYAADIAADoAdbHAdaBAdZJAdYZAdXbAAAsAABcAAB-AAEYAADoAACkAeABAdxfAdwFAdvJAdoHAdjRAAEEAdlZAACWAdnbAAA0AAAeAduRAdrZAAB2AdtbAAA0AABKAAAoAAA6AAAUAd_JAd6HAd5bAd2RAADMAd4ZAAAsAAB-AABcAd-RAd9ZAAB2AABIAAAoAAA6AAD4AgHDAgGNAetfAeGFAAAAAeaBAeJJAAC4AeZTAeSRAeNHAADAAePZAACaAeRbAABQAAAsAeYHAeVZAABIAeXbAABQAAC2AAAuAAAQAesJAedbAAB6AelZAegHAABIAekRAejTAACiAADoAAAuAerHAeqRAepTAAAKAADoAACMAADGAABOAftJAfIFAe7HAeyZAACcAe0bAACYAe2pAAAkAe6RAe5TAAAKAABcAAB-AfHnAe-pAAAkAfAbAACYAfGZAfFRAfETAADkAABcAAAuAABoAABSAfcBAfTHAfMZAADKAfSRAfPTAAAKAfRbAABQAABcAAB-AfbRAfaZAfXTAACaAfZbAABQAABcAABoAAAuAfsTAflHAfgRAAAKAfkZAfjbAAAsAAA0AAB-AfrRAfqZAfpbAAAeAAA0AABoAAAuAADoAgFbAf-HAf7FAfyZAACcAf6nAf1pAAAkAf5RAf4TAAD0AAAQAAB-AABSAf9BAABQAABOAgERAgDTAgCZAAAeAABoAAAQAAAuAAC-AABgAhfNAg2fAg1FAggBAgNJAAAIAgXHAgWTAgRRAACyAgTZAABIAgVbAAA0AAC2AAAQAgfRAgeTAgbZAADUAgdbAAA0AAAsAAAQAAAuAg0JAgrHAgqTAglRAAAKAgnZAABIAgpbAAB6AABsAAASAgzRAgyTAgvZAACiAgxbAAB6AABaAAASAAAuAAACAABeAheFAhNBAg6JAAAIAhEHAhDbAhCTAg_RAACyAhBZAABAAAB-AAAQAAC-AhMRAhLTAhKZAhJbAAAeAAC-AABoAAAQAAAuAhdTAhcbAhXHAhWJAhTRAAAKAhVZAAAsAAB-AAACAhbRAhaZAAAeAABoAAAuAABuAAASAABeAABgAxmXArzLAlCVAi9DAhmNAABgAiQfAhpFAABeAh7BAhsTAAASAhubAABuAh0HAhxRAAAuAhzZAABoAAAeAh2JAAACAh6RAh5ZAAB-AAAsAAAKAiPJAiGHAh_RAAAuAiBTAAAQAiDZAABoAiFbAAC-AAAeAiIbAAC-AiKTAAAQAiORAiNZAAB-AABAAACyAAAIAiSFAABeAioBAiVJAAACAifHAiYRAAAuAiaTAAASAieZAidbAABaAAB6AACiAihTAAASAinRAimZAilbAABsAAB6AABIAAAKAi8JAizHAisRAAAuAiuTAAAQAiyZAixbAAAsAAA0AADUAi1TAAAQAi7RAi6ZAi5bAAC2AAA0AABIAACyAAAIAi_NAABgAkZfAjaJAjDbAAC-AjLHAjGRAAAuAjITAAAQAjKZAABoAAAeAjPFAjOBAABOAABQAjZZAjSnAABSAjYpAjVRAAB-AjXTAAAQAAD0AAAkAACcAkAFAjtBAjeTAADoAjmHAjhRAAAuAjjZAABoAjlbAAA0AAAeAjsRAjpZAAB-AjrbAAA0AAAsAAAKAj3HAjwRAAAuAjyZAABoAj2TAj1bAABcAABQAACaAj_ZAj6RAAB-Aj-TAj9bAABcAABQAAAKAADKAkOHAkDnAABSAkNpAkMbAkHZAABoAkJRAAAuAkLTAABcAADkAACYAAAkAkYZAkXbAkWpAkTRAAB-AkVTAABcAAAKAAAkAACYAACcAlBFAkuBAkdJAABOAktbAkmZAkhHAADGAkjRAACMAklTAADoAAAKAksHAkpRAAAuAkrTAADoAACiAABIAAB6AlAJAkxTAAAQAk5RAk0HAAAuAk4ZAk3bAAC2AABQAABIAk_HAk-ZAk9bAAAsAABQAACaAADAAAC4AAAAApKDAnfTAlqNAlHBAAD4AlXfAlKJAAA6AlQHAlNRAAAoAlPZAABIAAB2AlSbAABcAlWRAlVZAAB-AAAsAADMAlZFAAAUAlbJAAA6AljHAleRAAAoAliZAlhbAABKAAA0AAB2AlpRAloZAlnbAAAeAAA0AACWAAEEAmmfAmDFAl4RAlvHAACkAlxBAADoAlzJAAEYAl1ZAAB-Al3bAABcAAAsAl6BAADoAmCZAl9HAADIAl_JAAEYAmBbAABcAADMAAB2AmTBAmKHAmHRAACIAmJZAAEeAAB2AmMbAABcAmOJAAACAmSRAmRZAAB-AAAsAADMAmdRAmWZAAB-AmaHAmZJAAAKAAAIAmcbAABcAABAAmfbAABcAmlHAmkJAmjZAAEMAAB2AAAIAAEcAm6FAmxHAmqRAACkAmsJAAEYAmwZAmvbAAEgAAB6AAB2AmzJAAEYAm5RAm4ZAm3bAAAeAAB6AABIAADCAnOBAnFHAm-JAAACAnARAACIAnEZAnDbAABaAAB6AAB2AnHJAAACAnNRAnMZAnLbAAAeAAB6AABIAADCAnYHAnXJAnSRAAAKAnWZAnVbAAAsAAA0AAB2AAAIAnebAndRAncZAAAeAABIAADCAAA0AoZRAn4NAnjFAAAUAntfAnsbAnnHAAAoAnpJAAB6AnrZAAB-AACOAABCAn3BAn2bAnxZAAB8AnzHAAAoAn1JAAACAACOAABCAACCAoMJAoLbAoCFAn9HAACkAn_ZAAC8AoBfAADEAABIAoEBAAACAoKfAoHHAADSAoJZAAB-AAEQAACCAABCAoYfAoVHAoQFAACkAoUBAoTbAADiAABCAAAIAoXZAAB-AACOAAAMAovNAoubAojfAoeJAAB6AoiHAohZAABIAAB2AAAKAolFAAAUAotBAooJAAACAosHAorZAABaAAB2AAAKAACCAABCAo9JAo8bAo7ZAo0HAAAsAo2BAAACAo6FAo5fAADEAADCAACyAAB2AABCApJHApIfApHZApCFAADIApGBApFbAABaAABCAAAIAAB2AAAMAAAKAqmTAp5RApifApPbAABcApXNApSHAAAoApUJAAA6ApWZAAB-AAAsApbFApaBAADoAABQAphJApeHAAAKApgZAAB-AACcAACYAp4FAplBAADoApvNApoHAAAoApqJAAA6ApuZAptbAAAeAABQAADKAp3JApyHAAAKAp2ZAp1bAAAeAABQAABIAAC4AAAAAqRFAp8BAADoAqQbAqHJAqANAAA6AqGZAqDHAAAsAqFfAABcAADCAAB2AqJfAABcAqPNAqOHAqNZAABKAAB2AADqAAC4AABQAqlfAqcNAqVbAABcAqbZAqYHAABIAqaJAAA6AADMAAB2AqebAABcAqkHAqjJAqiZAAEMAAB2AACYAACwAAAAArMFArLBArKbAq7JAqsNAAAIAq0RAqvHAACmAqxZAACMAqzfAAA0AABIAq6ZAq3HAAAsAq5fAAA0AADCAAB2Aq9fAAA0ArJNArEHArBRAAAoArDZAABAAAB2ArIRArHZAACMAACOAAAKAAAMAABCAAASAryfArhNArYRArRHAAAoArXbArUJAAB6ArWZAAB-AACOAABCArgZArfbArcHAABIAreJAAB6AAAKAABCAAB2ArxJArqRArpbArmHAADSAroZAAB-AACcAABCArwHArvZArubAAAsAABCAAB2AACwAABqAAAAAvBNAtSJAr3TAAA6AshHAr6RAAAoAsMZAr9bAAAsAsLVAsAfAABIAsGDAsDFAABeAsFBAACAAAA0AsKFAsJBAAAIAABQAAAAAABCAsgVAsXDAsQBAACAAsSFAABeAsWfAsVbAAB6AAAeAADUAsfBAsaFAAAIAsefAsdbAAB6AAAeAAAAAACaAAB2AtLVAs2DAslBAACAAsnFAABeAsvfAsuZAsrRAAB-AstbAAB6AADwAABMAs1RAs0ZAszbAAByAAA0AABMAACEAtKZAtBRAs6fAAB-AtAFAs9BAAAIAs_bAAByAABQAAAAAtJBAtEFAAAIAtIfAtHbAAB6AADwAAAAAACIAABMAtRbAtQRAtPZAAByAABMAAAuAABCAuSHAuRbAtuTAtXfAABcAtjFAtaBAADoAtiDAtdVAABeAtfRAAAoAthZAABKAAB2AAACAttDAtsBAtnZAABKAtpVAAASAtrRAAAoAAB2AACGAAAAAuQVAt_DAtyFAABeAt4BAt1RAAAoAt3ZAABmAADYAt-fAt7RAAAoAt9ZAABIAADYAACGAuHFAuGBAuDZAABAAuFRAAAoAADYAAACAuPfAuOpAuLRAAAoAuNZAABIAADYAAAkAAAAAAAQAABGAvAZAu_bAuqRAuXfAAB-AuhFAuaBAACMAugDAudVAABeAufTAAAeAAAQAAACAupBAuoDAulVAABsAunTAAAeAAAQAAAAAACGAu-TAu1BAu0VAuvfAABcAuxDAAASAuzFAADoAAAAAAAuAu9VAu4fAABcAu8FAu7DAABeAAACAACGAAAuAAAKAABGAABMAxlfAwSFAvvVAvGDAABeAvcBAvJbAAA0AvTZAvSJAvNHAACWAvPRAAB-AvRTAADoAADwAABGAvbHAvaJAvXRAACmAvZTAADoAAAeAABGAABMAvuJAvtbAvmHAvhRAADSAvjTAABcAvlZAAAsAACaAvoTAABcAvsRAvrZAAB-AABMAACIAABQAAACAwBTAvyBAADoAv0bAABcAwAJAv7ZAv4HAAEMAv6RAAB-AAAuAv_HAv-RAAAKAAB2AABMAABGAwRJAwQbAwLRAwGBAAA0AwIHAADSAwKZAAB-AABMAwPHAwOZAAAsAAB2AAAuAABCAAAQAxkDAxDVAwsBAwXbAABuAwZnAABSAwrJAwiHAwdRAADqAwfTAAASAwhZAADyAAAeAwqpAwlTAAASAwpRAwoZAAB-AABMAADwAAAGAABGAxCbAxBpAwwTAABcAw6RAwznAABSAw5JAw2HAADSAw4ZAAB-AABMAAAIAxAHAw_JAw-ZAAAsAADWAAAIAACyAAAGAACQAxVTAxGbAABcAxUBAxTJAxOHAxLRAAAKAxNZAAEMAAB2AxSRAxRZAAB-AABMAAAuAABGAACQAxjJAxibAxdHAxaRAADSAxcZAAAsAAB2AxhRAxgZAAB-AABMAAAuAABCAAAQAAAUAAAEA-wfA4vNA0SFAy7LAxsDAAAUAyWBAyBVAxwTAAAqAxyJAAAIAx6HAx1ZAABIAx3RAAAuAx5bAAA0AAAeAyARAx9ZAAAwAx_bAAA0AAAsAAAKAyDbAAA0AyNZAyGHAABIAyIJAAAIAyMRAyLTAADUAABCAADMAyVRAyUTAyRHAACyAyTJAAAIAAAsAABCAAB2AyqVAypbAyaTAAC0AyiZAydHAABIAyfJAAB6AyhRAAAwAAAKAykJAAB6AyoHAynRAAAuAACaAADKAABQAy6TAy5bAyuJAAB6Ay0HAyxRAACgAyzZAABIAAB2Ay4RAy3ZAAAeAADKAADqAABQAAASAznJAzSHAy_bAAB6AzBBAAAIAzRDAzKVAzFRAACwAzHTAABqAzJZAABIAAAeAzQTAzNRAAAKAzPZAABIAAB2AABCAABQAzUbAAB6AzgVAzXBAAAIAzfDAzcRAzbZAADcAABMAzeTAABqAADwAABQAzmRAzlTAzkZAACiAABMAABCAAAuA0RbA0ATAz1HAzsBAAA0Az0DAzvVAACuAzxRAACgAzzZAABIAAB2AAACAz7VAz4DAACuAz6BAAA0AAACAz_RAz-ZAAAeAABMAAAuA0QVA0DBAAA0A0PDA0KHA0HRAACwA0JZAABIAADYA0ORA0NZAADcAABMAAAKAAACAAAQAABGA3aDA1rLA08VA0pBA0YbAADsA0aJAAACA0iHA0dRAAAuA0fTAAASA0hZAABIAAAeA0kTAAASA0oRA0nZAAAwAAAsAAAKA07TA0sbAAC0A00RA0vHAAAuA0xJAAAQA0zZAAAwAAAsA02JAAAQA06HA05ZAABIAACMAACmAADoA1UBA0_bAADsA1TTA1IRA1DHAACIA1FJAAACA1HZAADOAAAsA1KnAAB4A1SpA1NJAAACA1RHA1QZAABIAAB2AADMAAAYAABCA1qbA1XJAAB6A1jHA1anAAB4A1ipA1hTA1eRAACgA1gZAABIAAB2AADoAAAYA1pRA1oTA1nZAAAeAADuAADoAACmAACSA2fJA2GHA1vbAAB6A1_VA14BA1zRAADqA11TAAASA13ZAABIAAAeA1-TA17RAAAKA19ZAABIAACMAADoA2FTA2CRAAAKA2EZAABIAAB2AABCA2WVA2PRA2OZA2LBAAEWA2NTAACiAADoAABMA2RbAAB6A2VBA2UTAAASAADwAACoA2YbAAB6A2eRA2dTA2cZAACiAABMAABCAAAuA3FVA2yBA2jTAAASA2rHA2mZAABIA2qRA2pbAAEaAABGAADYA2xRA2wZA2vbAABsAABGAABMAAAKA28HA27TA22ZAABIA26RA25bAACgAABGAACsAADoA3ERA3DTA3CZA3BbAAAeAABGAABMAADoAACmA3PHA3OTA3NbA3KRAACgA3MZAABIAAB2AABGAAAQA3ZRA3YTA3XBA3WZA3VbAAAeAABGAABMAABOAAAQAAAuA4uVA4LLA3yTA3fbAAC0A3nRA3iHAAAuA3kJAAAQA3mZAAAwAAAsA3xZA3qnAAB4A3wpA3tHAABIA3vJAAAQAADQAAAkAACeA4ARA3_pA3-bA33ZAAAwA35nAAB4A37HAAAuA39JAAB6AAEKAAEGAAAkA4KZA4JbA4IpA4FHAABIA4HJAAB6AAAKAAAkAAEGAACeA4bJA4ObAAB6A4aTA4VHA4SRAAAKA4UZAABIAACeA4ZRA4YZAACiAABMAACkAAEGA4tTA4kHA4jbA4gRAACgA4iZAABIAACeAABGA4sRA4rBA4qZA4pbAAAeAABGAABMAAACAACkAAEYAABeA8_LA7QVA5dDA5ITA41JAAAQA43BAAASA5HFA5AHA47RAAAuA49ZAADIA4_bAACuAAByA5GRA5DZAADcA5FbAACuAAAsAAAoAAAIA5cJA5LBAAACA5bFA5UHA5PRAAAuA5RZAADIA5TbAADEAAAeA5aRA5XZAADcA5ZbAADEAABKAAAoAADoAAA6A6nFA6EBA5zHA5qJA5jZAACWA5lRAAAuA5nTAAAQA5pbAAA0AAAeA5yTA5tZAADeA5vRAAAuA5xbAAA0AAByAAA6A6DRA58JA53ZAAEIA55TAAAQA57bAAA0AABKA6CTA5_ZAADUA6BbAAA0AAAsAAA6AAAoA6WJA6HTAAAQA6PHA6KRAAAuA6OZA6NbAAAsAABQAACaA6VZA6URA6TbAAC2AABQAAAoAAEAA6mTA6fHA6aRAAAuA6eZA6dbAABUAABQAAD-A6lZA6kRA6jbAAAeAABQAAAoAADKAAA6A67JA6qTAAAQA66BA6zHA6uRAAAuA6yZA6xbAAAsAAEGAACeA65RA64ZA63bAAC2AAEGAACcAAAoAADoA7PBA7GHA6_RAAAuA7FTA7EZA7DbAABUAACYAACeAAA6A7ORA7NTA7MZA7LbAAAeAACYAACcAAA6AAAoAAAIA8WDA7_JA7oHA7VBAAACA7fFA7YZAADIA7eRA7bTAAAKA7dbAADEAABCAAB2A7nbA7mTA7jRAAAKA7lZAAAsAAB2AADoAACSA7qBAAACA72FA71ZA70pA7zRA7wTAADaA7ybAADEAABCAAAoAAAYAABiA7-ZA79RA78TA77bAAAeAACSAADoAAAoAABiA8VTA8UbA8PHA8IFA8FRAAD2A8HZAADIAAB2A8OBA8LRAACIA8NZAABaAAB2AAAIA8TRA8SZAAAeAABiAAAoAAB0AAA6A8-FA8rBA8abAAA0A8qJA8jZA8eHAACWA8iRA8hTAADUAABCAAAoA8pHA8oRA8nTAAAKAABCAAB2AABiAAB0A89JA88TA81HA8wRAAAKA80ZA8zbAAAsAABQAAB2A87ZA86RA85bAAAeAABQAAAoAABiAAASAACAAABeA-vVA-GDA9rTA9YRA9FBAAASA9PFA9IZAADcA9OHA9LJAAAKA9NbAACuAABGAABMA9XJA9SHAAAKA9WZA9VbAAAeAACQAABMAAAIA9qHA9bBAAASA9jFA9iZA9fJAACUA9hbAACuAABGAABwA9pJA9oZA9nbAAAsAACQAABwAAAIAAAoA-FJA-EbA97HA90FA9xRAAD6A9zZAAAsAABwA96BA93RAADqA95ZAAAsAABwAADoA-DRA-CZA9_FAADcA-BBAABsAADoAABMAAAoAAECAAA6A-uFA-bBA-KbAAA0A-aTA-TRA-SJA-PHAAAKA-RZAADUAABMAABGA-ZHA-YJA-XZAACWAABwAABGAAAoAAECA-tTA-sJA-lHA-gRAAAKA-kZA-jbAAAsAABQAABwA-rRA-qZA-pbAAAeAABQAABMAAAoAAACAAD4AAAUAABgBC-VBBTLBAGTA_fRA_KDA-3BAAASA-5JAAAQA_DFA-8NAAAUA--HAAAuA_CZA_BbAAAeAAB6AABIA_JbA_GHAAAuA_IZAAAeAACWAAA0A_eFA_NJAAAQA_XNA_QBAAAqA_SHAAAuA_WZA_VbAAAeAABQAADKA_dbA_aHAAAuA_cZAAAeAABIAAB6AAAABAFZA_yDA_jJAAAQA_tNA_mFAAAUA_oBAAASA_sHA_rbAABUAAA0AACmA_xHA_wbAABUAAB6AAAoA_0JAAAQBAEFA_9NA_4BAAAqA_8HA_7bAABUAABQAAEOBADBBACHBABbAABUAAB6AAAoAAC4AAAAAAA-BBSbBAzDBAeRBALHAAAuBAVJBAOBAAACBAUFBARNAAAUBATZAAC2AABIAADoBAdZBAcNBAZFAAAUBAbBAABsAADoAAA6AAAyBAyZBApHBAiBAABaBAoFBAlNAAAUBAnJAAAsAAA6AADoBAxNBAsFAAAUBAwBBAvJAAACAAAKAADoAAAoAAA-BBRBBBGZBBFFBA-NBA5HAABABA7JAAAIBA9RAAA8AAAKBBEJBBBHAAAsBBDRAAC2AAAoAAA6AAAABBQRBBJHAAAuBBPJBBOFBBNNAAAIAABIAAAAAAAyAAA-AAAaAAA2BC9NBCgTBCBRBBsDBBZBAAASBBjFBBcHAACwBBeJAABqBBiZBBhbAAAeAABGAABMBBrJBBmHAAAKBBqZBBpbAAAeAAA0AABMAACGBCAFBB3BBBwHAACyBByJAAAIBB2ZBB1bAAAeAABGAABMBB_JBB6HAAAKBB-ZBB9bAAAeAABQAABMAAACAAAABCfHBCeZBCVFBCKDBCHJAABqBCJbAAESAABGBCQBBCNJAAAIBCPbAABAAABGBCUJBCTbAAAsAABQAAACBCdDBCYBAAASBCcJBCbbAAAsAAA0AACGAAAAAAA-AAAgBC8JBC7bBC2RBCxDBCqFBCnHAACwBCpZAAEUAABMBCwBBCtHAADqBCvZAABsAABMAADoBC1BBC0FAAAIAAAAAAAaBC6HBC5ZAAAsAAA-AAAgAAA2AAA4AAAEAAAW"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0527


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0527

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0527


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0527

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0527


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0527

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0527


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0527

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0527


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0527

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0527
