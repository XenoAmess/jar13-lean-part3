module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1030

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [320, 1984, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 516, 552, 560, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [65], [132], [68], [130], [136], [258], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨98412, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98496, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081434, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081536, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590016, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨921, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨1572972, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573721, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1574249, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨771, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨1083657, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1575177, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101526, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1285, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨101536, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4361, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨101008, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨172, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨2405, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1692, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨2505, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨5132, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨5270, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨24746, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨43520, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52224, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨87040, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨78336, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29091, ⟨[(0,6), (1,6), (2,7), (4,7), (0,8), (4,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨4517, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨81932, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨75276, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24582, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4499, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨100773, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41040, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨50768, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨100755, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42592, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨49248, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2387, ⟨[(0,6), (1,6), (1,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨104448, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨106640, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨114838, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26112, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨1087488, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55446, ⟨[(1,6), (2,6), (1,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨47248, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨106662, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨114848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55456, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨47270, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨41062, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨49238, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨83600, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82080, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨75424, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨73872, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨73894, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨595968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88160, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6252, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨79974, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82070, ⟨[(1,6), (2,6), (1,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88150, ⟨[(1,6), (2,6), (1,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6234, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨79952, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102992, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨78854, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3158, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨3276, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨76998, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨119344, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85184, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24624, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨45760, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨51760, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨1542, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨1575590, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4774, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨2662, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨54464, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨594534, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86534, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2762, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨76480, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84678, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44080, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨51718, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨4618, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨53958, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨78896, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101030, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27728, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100874, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1083914, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51882, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨29344, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨76892, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨73788, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41162, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨101388, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592394, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨73738, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29706, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨30826, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨1706, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨30812, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨55308, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨47114, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨55354, ⟨[(1,6), (4,6), (1,7), (2,7), (3,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨116234, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83466, ⟨[(1,6), (4,6), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47164, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨98394, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99932, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5178, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨54362, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (4,8), (2,9), (3,9)], [66]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1102848, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76396, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50890, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨49356, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨51868, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨44038, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1086560, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46186, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1579008, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27232, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨29196, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨45676, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨4668, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨103510, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85082, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29840, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103014, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100924, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27850, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨821, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨594512, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86576, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24732, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨589914, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨81978, ⟨[(1,6), (4,6), (1,7), (2,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44188, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨84586, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99946, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46278, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨101434, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1084576, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1449, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44202, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨42700, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨27340, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨53852, ⟨[(2,6), (4,6), (1,7), (3,7), (1,8), (4,8), (2,9), (3,9)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Ag0PAMThAFkNAAFfAAAEACRXAAIZAAA0ABKHAAhDAAMTAAC6AAOJAAAOAAYLAARFAAAqAATVAAAoAAVdAACAAAXbAADiAABoAAgVAAbFAACeAAdbAADiAAfdAACkAACmAAAuAAzFAAkVAACeAAmLAAAqAAodAABKAAuTAArJAABSAAtbAAC8AACmAAyJAAxbAACEAABoAAAuAA_VAA2LAAAoAA-JAA5TAABSAA7bAACEAA9dAACkAABOAAAAABJTABCJAABSABILABFdAACAABHbAAC8AABOAAAAAACsABqVABVTABOLAAAoABQJAABSABSbAAC8ABUdAACkAACmABpDABgFABZJAACcABbLAAAoABdbAACgABfdAACkAACmABidAACkABkLAAAoABoJABnbAACEAAEUAAEYAADEACATAB_FAB2DABvLAACyABxdAAC-ABzJAABSAB1bAAC8AACmAB4bAAC8AB-dAB7LAACAAB9JAABSAAD8AADkAAA2ACQFACPDACIdACFJAACQACHLAACAAAAuACObACLJAACEACNLAACGAAAuAABoAADEAAA2ADLZACoTACVJAAA6ACdVACYLAAB-ACabAABEACcdAABCAACmACfbAABEACnLACkFACjdAACAAABAACmdAACAAABAAADAAC2VACrLAAB-ACtdAABCAC1JACyDACxbAACEAAA-AC0bAACEAAA-AACqADKbAC_DAC6JAACEAC-LAC9dAACAAABAAAAuADJFADIdADDHAABKADFLAACAADHJAACEAAAuAABAAACsAAA-AEXHADwdADXbADQJAACEADSLAACAADUFAABKADWDAADiAAAAADZLAACAADjJADcDAAAOADiTADfFAABKADhVAAB8AAEKAAA-ADvVADmFAABKADonAAAKADupADtTADsDAAD0AAAAAAA-AABqAADAAEWVAELTAD6JAD1DAAAOAD3FAAAwAD5bAACEAABOAEELAD9FAAAqAD_DAADoAEBnAAAKAEDbAACCAABOAEKbAEHDAADiAEJFAABMAAAAAACmAEVbAEODAADiAEUFAERLAAAqAETJAACEAACqAADCAAA-AABAAFHdAEsbAErpAEcJAACEAEeLAACAAEmFAEhDAABOAElTAEkVAABoAAD8AADEAEqTAEpVAABoAAA2AAEYAABqAFGDAFFpAE6FAExJAACQAE5TAE0nAAAKAE2VAACsAE4LAACAAADAAAA-AE8LAACAAFEJAE_nAAAKAFDTAFCVAAB8AAA2AAA-AAD2AABqAADuAFjVAFWTAFVFAFMDAACsAFUpAFTbAFQJAACEAFSLAACCAADwAADuAABqAADsAFiDAFhFAFgpAFfbAFcJAACEAFeLAACGAACqAAA-AABqAADsAADEAABAAIULAGJJAFodAACAAFqbAACEAF6TAFtZAAA6AFvVAAAuAF1HAFyDAAAOAF0FAAAqAABOAF5FAF4DAAAAAADkAAA2AGIVAF9ZAAB-AGDHAGADAAAOAGCFAAAqAABOAGHDAGGFAAAAAAEUAADEAABoAGLdAACAAHBVAGkFAGPZAAB-AGRHAAAqAGbDAGUbAACGAGafAGXXAAAiAGZTAACsAABSAABWAGjXAGefAAAiAGiTAGhbAACCAABWAADEAACUAG0XAGnfAAAiAGzDAGqZAAB-AGuHAGtbAADiAABWAGyTAGxbAACCAABWAAFGAAB6AHATAG3ZAAB-AG9HAG6DAADoAG8bAACCAABOAG_bAACCAADqAABSAH9XAHgfAHFZAABiAHTFAHMDAHJTAADMAHLbAABwAABoAHOHAAAqAHSTAHRbAAA-AADkAADEAHfHAHaDAHXTAADQAHZbAADiAABoAHeTAHdbAAA-AABOAACsAAA2AHsZAHrTAHmDAHlbAABEAABWAHqFAHpbAABEAABWAAB6AABYAH0HAHvFAAAqAHzDAHybAADiAABWAAB6AH8DAH7TAH6FAH5bAACGAABWAAA2AABYAAD-AITfAISbAIJDAICFAABwAIITAIFZAABEAIHHAADiAAA2AABSAIRFAIQTAINZAABEAIPHAAAqAACUAABSAACcAADOAABAAKaJAIXbAACEAJRTAIwDAIbHAAAOAIdZAAA6AInFAIgVAACsAIkfAIjXAAAmAAAoAImdAACQAABeAIvXAIuVAIrfAAAmAItdAAB8AABeAAA2AACMAIyZAAA6AJCfAI1XAAAmAI9HAI8VAI5FAAAwAI7dAAB8AABOAAAoAJBVAJAdAAB8AADmAAAoAJKVAJJFAJGHAAAwAJIdAAB8AABeAAB4AJQHAJPdAJOFAABKAAB4AABeAAEOAKFXAJwfAJVZAABiAJjDAJcFAJZdAABmAJbVAAAeAABoAJeHAAAOAJiVAJhdAABAAAEUAAA2AJvHAJqFAJnVAADeAJpdAABKAABoAJuVAJtdAABAAABOAACsAADEAKEVAJ1ZAJ0dAABCAABeAJ9HAJ4DAAAOAJ8FAJ7dAABKAABeAAB4AKDFAKCDAKBdAACQAABeAADEAAEWAABcAKZdAKQFAKJDAACQAKPVAKMZAABCAKOHAABKAADEAAAoAKYDAKXVAKUZAABCAKWHAAAOAACMAAAoAACyAAESALuXALRfAKeZAABiAK2HAKrTAKiDAADQAKqFAKlVAADeAKnbAAA-AKpdAABKAACmAAAAAK1VAKuFAADeAK0DAKxbAADiAKzdAABAAACmAAAAAAAuALGTAK9VAK6bAAA-AK8dAABAAACmALFDALEFALBbAAA-ALDdAADCAACmAAA2AAD8ALQVALPFALODALLbAAEKALNdAABAAACmAADEAAEYAAAuALtdALsbALZZALWTAABEALYVAABCAAAuALfHALcDAADiALeFAABKAAAAALnVALiTAABoALmDALlFAABOAAEYAADEALrDALqFAABOAAA2AAD8AABWAABeAMSTAMRVAMCDAL5dAL0HAAD0AL2ZAABCAL4FAACsAACMAMBbAL8FAACsAL-ZAABEAMAHAADiAACMAACmAMQFAMJZAMGdAABCAMIbAABEAACmAMPHAMMbAABMAMOdAABKAACmAACUAAAAAAAoAABSAWDZAQCHANhDAMYJAAAOAMaTAADEAM-LAMvNAMeXAAA0AMofAMhVAAB-AMjFAAAqAMlbAADcAMndAABeAABoAMqVAAB-AMubAMtdAAA8AABAAAA-AMxVAAB-AM9XAM4fAM1bAADuAM3dAAB0AABoAM8bAM7dAAA8AABYAABWAABSANQNANBXAAA0ANJfANIVANFdAAC0ANHbAADcAACmAAAuANPVANObANNdAADkAACqAAA-AAAuANgXANZfANYVANVdAABAANXbAADuAACmAAAuANfVANebANddAADkAABeAABWAAAuAABSAOpFANkLAAAqANmVAAA2AOIXANpNAAA0AN5fANyTANtJAAA6ANvbAAA-ANxdAADsAACmAN4JAN1bAABuAN3dAADsAABoAAAuAOBTAN8JAAA6AOAbAN_dAAEUAABeAABWAOHJAOGbAOFdAAEsAABeAABcAAAuAOoNAOZfAOSTAONJAAA6AOPbAACoAORdAAEGAACmAOYJAOVbAABWAOXdAAEGAABoAAAuAOhTAOcJAAA6AOgbAOfdAAEUAABAAADAAOnJAOmbAOldAAEsAABAAAA-AAAuAAAoAPZXAOsNAAA0APCfAO3VAOwLAAB-AO2JAOzbAABuAO1dAABAAABOAAAAAPBTAO6JAAA6APALAO9bAAA-AO_dAAB0AABOAAAAAACsAPOJAPFTAAA6APNVAPILAAB-APMbAPLdAAEeAABeAAB4AACsAPYLAPRVAAB-APXdAPWTAPVbAADWAABWAACsAAB6AAAAAPtVAPcLAAB-APsJAPfTAAA6APrNAPmfAPjdAAC0APlbAABWAABOAPqbAPpdAAEeAADCAAA-AACyAAAAAQBTAPwJAAA6AQANAP5fAP4LAP1bAACoAP3dAABeAABOAAAAAP_bAP-LAP9dAADWAABAAAAAAAEKAACcAACsATkfARHNAQGXAAA0AQidAQJVAAC0AQRbAQMTAACoAQOLAABeAQQJAABWAAAuAQhDAQaFAQVJAAB6AQXLAABeAQZTAADGAAAuAQgTAQdJAAA6AQfLAABeAADaAABMAADiAQ2bAQlTAACoAQvDAQuFAQpLAAB4AQrJAABWAQtVAAE4AAAuAABKAQ1VAQyLAAB-AQ0JAABWAAEwAAD0ARGDARFFAQ-LAQ7VAAB-AQ9TAACwAABoAREJARBTAAA6ARDVAAA4AABoAACmAABKAADiASLXARkdARLLAAB0ARNVAABAARXJARQbAABuARWDARTFAABsARVTAAA6AABMAADiARfFAReTARbDAADCARdbAAA-AADiAAAuARjTARibAAA-AADaAAAuAR6bARnJAABuARxLARwFARrDAAB2ARtVAAB-ARvTAAA-AAD0AABKAR5DAR4FAR1TAAA-AR3VAAEKAAAuAABKAAEwASKDASJFASCLAR_VAAB-ASBTAACwAABoASIJASFVAAA4ASHTAAA6AABoAACmAABKAADiAS3JASiLASPTAAA6ASZDASSFAAAAASUVAAB-ASYbASXdAACmAABKAABMASbVAAB-AShFASgbASfdAACmAAD0AADiAACsASkTAAA6ASuDAStVASoFAAA4ASsdASrbAAEeAAECAABKAAAoAS2FAS1dAS0VASzbAAEeAADiAAAoAAE0AACyATNLAS6VAAB-ATEDATDTAS-FAACwATCbATBdAADWAABKAADYAABSATMTATLFATKbATJdAADWAAEcAADiAACcAABSATZDATYTATXVATSFAACsATWdATVbAABoAADaAABKAAAoAABSATjFATidAThTATgVATfbAABoAADiAAAoAABSAAEwAAAAAVSDAUlFAT8LATpTAACwATrJAAAAAT1XATuNAAA0ATwVAAB-AT0bATzdAABOAABYAABWAT7bAT4VAAB-AT6dAABOAABAAAA-AUQJAT_VAAA4AUJXAUCNAAA0AUETAAA6AUIbAUHdAABOAABeAABcAULTAAA6AUPbAUOdAABOAABAAAA-AUgNAUTXAAA0AUbTAUWVAACsAUabAUZdAABOAABAAADAAUfbAUedAABOAACqAAA-AUkbAUjdAABOAABeAABWAU7XAUoNAAA0AU6LAUrVAAB-AUzTAUuJAAA6AUybAUxdAADWAABKAABWAU5JAU4bAU3dAACmAABKAABMAAD6AAACAVRVAU-LAAB-AVIJAVHNAVCTAAA6AVGbAVFdAAEeAABKAAA-AAACAVQNAVPTAVObAVNdAABoAABKAADaAAEiAAACAADeAVsTAVVJAAA6AVrNAViLAVZXAAA0AVbVAAB-AVhFAVgbAVfdAADWAABAAADiAADeAVqbAVlXAAA0AVpVAVodAABoAAEwAAE6AADiAAD4AWCXAVvNAAA0AWBJAV6VAVzLAAB-AV5FAV4bAV3dAAEeAABeAADiAAACAWAdAV_LAV-bAACmAADiAAE2AADyAAD4AADQAcHHAZ0XAXPNAWmTAWRVAWKDAAC6AWMLAAAoAWOJAABSAWQFAACeAAAAAWTDAAC6AWldAWeFAWXfAAEGAWZLAAAqAWbJAABSAWdbAAFEAADIAWgJAABSAWkLAWjbAAESAACaAAAAAABCAW8VAWpLAAAoAWzJAWsDAAAOAWuFAACeAWybAWxdAADOAAC4AABEAW7dAW2FAACeAW6DAW5bAAEkAABEAAAAAAEqAXOdAXFFAXALAAAqAXEJAXDbAAEsAABEAAAuAXNDAXIJAAAOAXMLAXLbAAA8AABEAAAuAACsAABCAY3TAYMVAXlLAXUDAADoAXWJAAAuAXefAXZbAAA-AXbFAAAqAXddAABAAABOAXgFAAAqAXkbAXjdAABoAAB6AABWAX9fAXwFAXpDAACsAXrJAAAwAXtbAAA-AXvdAABAAACmAX4DAXzbAAA-AX1JAAAOAX3dAABAAACmAX6bAAA-AX8dAABAAABOAYHJAYAFAAAwAYCDAAAOAYGbAYFdAABoAABeAAB4AYLbAYKdAABoAABeAABWAYkfAYjdAYYDAYRFAADCAYTLAADUAYVJAAAOAYXbAAA-AADIAYgFAYbJAAEIAYdLAAAqAYfbAAA-AADIAYibAAA-AACaAABCAY2LAYnFAAAqAYvDAYudAYrJAAAOAYtbAAA8AABWAABCAY1dAY0JAYzbAACmAACaAAEaAABCAADKAZXJAY6DAAAOAZKFAZFVAZEbAY_LAAAqAZBfAAEyAZDdAAEsAABeAABEAZJdAZIbAAEsAABEAABCAZWVAZRLAZQbAZPdAACmAAC4AABEAZVfAZUdAABAAAC4AAEgAACsAZtLAZsfAZjVAZibAZdDAAFAAZfFAAAqAZhdAABAAAC4AABEAZlFAAAqAZrDAZqbAZpdAAA8AABCAABEAACsAACYAZzfAZyVAZxdAABAAAEqAAAuAACYAcGfAa_NAaWbAZ5DAADcAaBdAZ8FAAEGAZ-JAABWAaALAABeAAAAAaVVAaKTAaFLAABcAaHJAABWAaJFAAFCAAAAAaUFAaTnAaOpAAAIAaQLAAAqAaSJAABWAAEqAACIAAC4AABCAaudAaZFAAEGAatTAaiVAadJAABYAafLAABeAahDAAEEAAAAAakpAAAIAasDAarnAaoJAAAOAaqLAABeAADIAACIAACaAABEAa-TAa9VAa2JAazDAAAOAa1FAAAwAABOAa8LAa5FAAAqAa7DAADoAABOAACmAABCAABEAbnJAbULAbDFAAAqAbFDAAAOAbNTAbIVAAAuAbMbAbLdAACmAABCAACaAbTVAbSbAbRdAACmAAC4AABEAACsAbmdAbXDAAAOAbfFAbeVAbbTAAAwAbdbAAEsAABEAAAoAblTAbkVAbjbAABoAACOAAAoAACyAACKAb9LAb8TAbzVAbsDAADoAbuFAAAqAbybAbxdAABoAACSAACWAb1FAAAqAb7DAb6bAb5dAAA8AABCAACWAACcAABSAcFTAcEVAcDbAcCdAABoAACKAACWAAAoAABSAABiAenXAduVAc9TAccNAcNLAAAoAcPJAABSAcXbAcSdAABoAcWDAcVFAACsAABKAAEwAcbDAcaFAACsAADaAADiAcmfAcfbAAA-AclDAciFAACsAckdAABAAABKAADiAcyDAcpFAACsAcxLAcsJAAAuAcwbAcvdAABoAABKAABWAAACAc8JAc1LAAAuAc7FAc6bAc5dAABoAABeAADiAAACAAD4AdtDAdUFAdJNAdCJAACcAdELAAAoAdIdAdHbAABOAABEAAEqAdTbAdMfAAEKAdSJAdPLAAAAAdRdAABOAABeAACYAABEAdgLAdXNAAAoAdfdAdafAABAAdeJAddbAACmAABEAACYAABKAdsJAdnNAdmbAdldAADOAABKAABEAdrdAdqfAABAAAACAABKAAEYAADEAeeTAedFAeGDAeFdAd8LAd1NAACyAd3JAAAAAd5bAABOAd7fAADCAABWAd-fAADCAeENAeBJAABSAeDbAABOAADIAADKAABCAeQNAePbAeKJAABSAeOLAeNdAAESAABCAAD8AADiAeUfAeTbAAA-AADiAecJAebLAeadAeZbAACmAADiAABCAADKAAD4AAA2AemDAelFAekdAejbAABOAABEAABCAAA2AADEAgzfAfyNAfXbAe8dAetJAABWAevLAABeAe3TAeyVAABoAe2DAe1FAABOAAA2AAD8Ae7DAe6FAABOAAEYAADEAfWFAfLDAfALAAB4AfKnAfJVAfEpAAAIAfGTAACsAfIJAABWAAEqAABCAACIAfVTAfUVAfPJAABWAfTnAfSLAABcAAEwAACIAABCAADEAABKAfxTAfwDAflFAfcVAACsAfkdAffJAAB6AfjnAfiLAABeAADIAACIAABCAfvVAfudAftnAfqJAABYAfsLAABeAADaAACIAABKAAA2AADiAABEAgcDAgJFAgATAf3VAACsAf_LAf6JAAAAAf-bAf9dAABOAABCAACWAAAoAgIJAgDLAAAAAgHdAgGbAABOAABEAACKAABSAgbLAgaVAgTTAgOJAAAuAgSbAgRdAABoAABKAACWAgZJAgYbAgXdAACmAABKAABEAABSAAA2AACMAgyJAgxTAgoLAghVAAAuAgnFAgmbAgldAACmAABCAADiAAA2AgwFAgvdAguVAgtbAABoAADiAAAoAACKAACMAADEAACUAABiA1WhArnZAlkHAjFXAg6fAABiAh8NAhTDAg-JAACUAhATAADEAhKLAhDFAACMAhFdAACKAhHVAAAoAhJbAADiAABoAhSVAhNFAAA2AhPbAADiAhRdAABCAACmAAAuAhnFAhWLAACMAhYVAAA2AhgTAhbJAABSAhdbAABEAhfdAABKAACmAhmJAhjbAACWAhldAABKAABoAAAuAhxTAhqJAABSAhwLAhtdAACKAhvbAABEAABOAAAAAh7VAh0LAAAoAh6JAh3bAACWAh5dAABCAABOAAAAAACsAiYbAh_TAABEAiBDAADiAiNFAiEVAAA2AiGdAABKAiInAACIAiMJAiLLAADaAABeAABYAiXVAiQdAABCAiWJAiTnAACIAiVLAADIAABeAAB6AACsAi0dAibFAABKAinDAieTAADEAigVAABCAimJAijnAACIAilLAAEwAABcAABWAizLAiqnAACIAisVAABCAiypAixTAiwJAAEqAABWAACsAAAIAAB4AjEJAjDLAi8TAi5DAADEAi7FAAEYAABOAjCVAi_DAAD8AjBFAAA2AABOAABoAABeAABWAj_VAjQTAjJDAADEAjLFAAA2AjNdAABCAjPbAABEAABOAjSFAAA2AjqDAjhNAjefAjXJAAD4AjZLAADKAjbdAABCAjdbAADiAACmAjgbAADiAAA-AjjbAADiAjpJAjmLAAD8AjodAABCAAESAABSAjsdAABCAj2LAj1fAjwNAADKAj0JAjzbAADIAABOAABSAADCAj-NAj9JAj8bAj7fAABWAADCAABOAAAAAACyAkxTAkCDAADEAkcFAkRLAkGJAAEYAkMNAkJdAABKAkLfAAACAABAAkObAABEAkQdAABKAADOAkbNAkUdAABKAkafAkXJAACYAkZbAABEAACmAABAAAAoAkoNAkfbAABEAknfAkiJAACYAkmLAkldAABeAABOAAAAAAEKAkwJAkvLAksdAAEqAkubAABEAABOAAAoAACcAlTNAlKfAk_DAk2JAAD4Ak-LAk5FAAACAk7bAADiAk9dAABeAABoAAAuAlJFAlCLAAACAlIJAlFbAABWAlHdAABKAABoAAAuAACsAlSbAlNDAADiAlRFAlQdAABKAABAAACsAAA-AljLAliJAlbbAlYDAADiAlaFAADaAACsAlhdAleDAAEwAlgFAABKAACsAABoAABSAAAoAn4XAlnfAABiAmvNAmIJAlzLAlsTAABSAluVAAAoAlwbAACWAlydAACKAABoAl1TAABSAl_VAl-FAl5DAACcAl7bAACWAl9dAABCAAA8AAAqAmHDAmGFAmDbAACWAmFdAACSAABoAAAqAADoAmcLAmLdAACKAmbDAmUFAmPTAACyAmRVAAAoAmTbAACOAABoAmWVAAAoAmaTAmZbAABEAAEsAAAwAAAOAmuFAmtDAmmTAmhVAACsAmjbAABEAmldAAC4AACmAmsVAmpbAACaAmrdAABCAACmAAAuAAAOAAAqAnZbAnCdAmzTAABEAm1VAABCAm9JAm4LAACmAm8FAm7DAABOAADoAAAqAnBDAnAFAABOAAAwAAAOAnYFAnFTAABEAnRVAnQpAnJDAACaAnLnAACIAnPJAnOLAADIAABeAAAOAAAIAnXJAnWLAnVDAAAAAAEEAABeAABYAAEGAn3DAnwdAndVAABCAnpTAngFAAC4AninAACIAnopAnnLAnmJAAEqAABWAAAqAAAIAnvLAnuJAntFAAAAAAFCAABWAABcAn2FAn1JAn0LAAAAAABeAABWAAEGAADcAqeNAo3TAoYJAoDLAn-fAACYAoAVAAAuAoCdAAEqAABAAoFfAACYAoPVAoOFAoJDAACsAoLbAABEAoNdAABCAAA8AAAqAoRbAABEAoXDAoWFAoVdAAC4AABAAAAqAAFAAo2DAonFAocVAACsAoiLAoffAAEgAohdAAC4AABAAokbAABEAomdAAC4AACmAotVAoqdAABCAosbAABEAAEsAovbAABEAo1LAo0fAozdAABeAAEsAAEyAAAqAAAOApjVApMfAo7LAADKApLFApEDAo_dAABCApBJAAEaApDbAACaAACmApGdAABCApKJApJbAABWAAA8AAAOAAAqApOdAABCApaDApTFApSbAACaAAA-ApZJApYLApXbAADIAAA-AAAqAAEIApiFAphLApgJApfbAADIAAA-AAAOAADUAADCAqLLAp0fAprJApobAABWApqdAABeAABoApzFApyDApvbAAB4ApxdAABeAABoAAAOAAAwAqCFAp7DAp6bAp5dAABOAABAAAA-AqBbAqAJAp_dAACmAABAAAAOAAA-AqKDAqJJAqIbAqHdAACmAABAAAA-AAAwAACsAqdDAqcJAqVfAqUFAqRbAABWAqTdAAB6AABoAAAqAqbbAqaFAqZdAABOAABAAAAqAAA-AAAuAADoArITAqzVAqidAABCAqsFAqlDAACsAqrJAqoLAAAuAqqbAABEAAA8AAAOAqyLAqvJAAAuAqxbAABEAAEsAAAqArHLAq-JAq3dAAEqAq9FAq6DAAAAAq8bAABEAAEkAACeArGDArFFArCbAABEArEdAAC4AADOAACeAAAOAAAoAreVArdDArMdAABCArUFArTJArQLAAAAArSbAACaAAESAABSArcfArbLAraJArZbAADIAAFEAABSAAAqAAEGAAC6ArmDArlLArkJArjFAAAAAACeAABSAAAoAAC6AxpHAuIfAsbDAsCTArtXAADQAsBNArwJAAD4Ar4VArzdAADyAr1LAAE2Ar3bAADiAACmAsALAr7FAAACAr9bAADiAr_dAABeAAEeAAB-AAA0AsaJAsFNAAD4AsPLAsIbAADiAsOXAsLVAAE6AsNdAAEwAABoAAA0AsZXAsYVAsTFAADeAsVbAADiAsXdAABAAADWAAB-AAA0AAA6AtJFAs0XAsfVAADeAszLAsqJAsjNAAACAslTAAEiAsnbAADaAspdAABKAABoAssNAAACAsyTAsvbAAA-AsxdAABKAAEeAAA6AAB-AtINAs3LAAACAtHVAtATAs7JAAD6As9bAABMAs_dAABKAACmAtGJAtDbAABWAtFdAABKAADWAAA6AAB-AAA0AtzLAtgJAtRNAtObAABWAtQdAABeAABOAtfXAtYTAtVbAAA-AtXdAACqAABOAteVAtbbAADAAtddAABAAABOAACsAAA0AtyVAtpXAtoTAtlbAAA-AtndAABAAABOAAA6AtxNAtwTAttbAABcAtvdAABeAABOAAA6AAA0AAA4AuHTAuGJAt9XAt4bAAA-At8VAt7dAABAAABOAAB-AuFNAuEVAuBbAABWAuDdAABYAABOAAB-AAA0AAAAAACwAwmNAvjXAu4JAujLAuYDAuPFAAAAAuRdAAEwAuTTAABSAuVVAAAoAuXbAADiAABoAuaTAABSAucVAAAoAuiFAufdAABKAuhbAADaAABoAACsAu3VAuuDAunTAABSAupFAACcAurbAADiAutdAAEcAADWAuwTAABSAu2FAuzbAADYAu1dAABKAADWAACwAAB-AvOLAvNTAvEDAu9FAACyAu_dAAE0AvBVAAAoAvDbAADiAAEeAvGVAAAoAvMFAvJdAABKAvLbAAECAAEeAAA4AAA6AviTAvZDAvYVAvTFAACsAvVbAADiAvXdAAD0AACmAAB-AvhFAvgVAvdbAABMAvfdAABKAACmAAB-AAAAAAA6AwLdAv2bAvnDAADiAvpFAABKAvxLAvsJAACmAvwVAvvTAABoAAA6AAA4Av1VAv0TAABoAACwAAB-AwKJAwBLAv6DAAEwAv8FAABKAwATAv_VAAAuAAEKAAA-AwDFAABKAwJDAwIVAwHTAAD0AAA-AAB-AAB2AABuAwlLAwkVAwbJAwUFAwRTAAAuAwTbAADaAAA-AwWTAAAuAwaDAwZbAADiAAA-AADCAwjbAweDAADiAwiFAwhTAABMAAA6AABsAABuAABAAAB0AxoXAxNdAw6bAwrDAADiAwtFAABKAw1LAwwJAACmAw0TAwzVAABoAAA4AAA6Aw5VAw4TAABoAACwAAB-AxMTAxDDAw-VAAD0AxCLAxBJAAEwAABWAAB-AxFFAABKAxLLAxKJAxJVAAAuAAE4AABWAAB4AACoAxnVAxgbAxRDAADiAxZFAxUTAABMAxYJAxXLAADaAABeAAA6AxfJAxeLAxdTAAAuAADGAABeAAB6AxmTAxlLAxkJAAAuAABWAABeAACoAAC0AAA0A0LDAzEFAyVXAyCVAxvTAACsAyBJAxyNAACcAx6fAx1bAAEKAx3LAAAAAx5dAABAAADWAx8LAAAAAyAbAx_dAABOAABeAACoAAA6AyULAyFJAAAAAyTTAyINAACyAyOfAyLbAAA-AyNdAADCAAEeAySdAyRbAABOAABWAAC0AAA6AAB-AzDNAyufAyjJAyaLAAAAAyiVAyddAAB6AyfTAACsAyhbAABWAADWAAB-AytTAymVAACsAysLAypbAAB4AyrdAABeAAEeAAB-AAA6Ay6VAyxTAACsAy5JAy0LAAAAAy4bAy3dAABOAAB0AAA-AAA6AzCLAy9JAAAAAzBbAzAdAABOAABAAABuAAB-AAA0A0KLA0JVAzoXAzJNAAAoAzZfAzSTAzNJAAAuAzPbAAA-AzRdAABAAAEsAzYJAzVbAADAAzXdAABAAAEUAAA6AzhTAzcJAAAuAzgbAzfdAABoAAEGAABWAznJAzmbAzldAACmAAEGAACoAAA6A0INAz5fAzyTAztJAAAuAzvbAABcAzxdAABeAAEsAz4JAz1bAABWAz3dAABeAAEUAAA6A0BTAz8JAAAuA0AbAz_dAABoAADsAABuA0HJA0GbA0FdAACmAADsAAA-AAA6AAA0AAA2AAAqA1VJA1UTA0xLA0gNA0RXAABSA0ZfA0UVAAAuA0WbAABWA0YdAABeAADkA0bVAAAuA0fdA0ebAACmAADuAABAA0wXA0pfA0kVAAAuA0mbAAA-A0odAACqAADkA0rVAAAuA0vdA0ubAACmAADcAAC0AAA0A1BNA1AVA01XAABSA07fA04bAABWA06dAABYAAA8A0_bA0-dAABoAAB0AADuAAB-A1TXA1KfA1JVA1GbAAA-A1IdAABAAAA8AAB-A1SVA1RFA1QbA1PdAABoAABeAADcAAAqAAB-AAA0AADEAAAOA8GNA5XLA3SJA1_XA1cTAABSA1eVAAAoA1uDA1hFAAAAA1pZA1kHAACUA1obA1ndAACmAABKAABMA1tdA1sbAACmAABEAABCA14dA1xbAACmA13FA12ZA11HAACMAADiAABEAACsA1-HA19ZA18FAACMAACsAABCAAD0A2dfA2CdAABeA2EbAABWA2YZA2THA2MVA2JDAAD8A2LFAAA2AABOA2STA2PDAADEA2RFAAEYAABOAABoA2XDA2WFAAAAAABKAADiA2cTA2bVAAAuAABCAABEA3RZA26HA2rTA2iVAAAuA2kFAAEYA2mDAADEA2qbA2pdAACmAABAAAEKA21VA2uDAAD8A2wFAAA2A20bA2zdAACmAADCAAA-A25bA24dAACmAABAAAA-A3GTA29VAAAuA3FFA3ADAAAAA3EbA3DdAACmAABAAADiAADeA3QDA3JFAAAAA3PVA3ObA3NdAACmAABKAAA-AADeAADQAABiA5WbA4dTA3qXA3XdAAESA3hFA3aDAACyA3cVAAAoA3gZA3fHAACMAAAOAABCA3pDA3kVAAAoA3oZA3nHAADEAABKAABCAACQA4AfA3tVAABcA39ZA32HA3xFAAEWA3zDAADEA31dAABeAACQA38DA35FAAB4A37dAABeAABKAAAOA3_dAABeAABCA4cZA4PDA4EHAADEA4KFA4HVAACsA4JdAABOAABAA4OVA4NdAABoAABKAADeA4XFA4WHA4TVAAA2A4VdAAEUAABAAAAOA4bdA4aVAABoAAAeAABmAABiA4_DA4-ZA4vfA4oVA4jHAAEOA4ldAABeA4nFAAB4AABKA4qFAAB4A4uHA4tdAABeAAB8AAAwA49XA42HA4zVAAAoA41dAADmAAB8A44VAAAoA48FA47dAABOAAB8AAAwAAAmAAA6A5VHA5UZA5LFA5EXAACMA5GVAAA2A5KfA5JdAABeAAB8AAAmA5TVA5QfA5PdAABeAACQA5SXAAAoAAAmAACsAAA6AAAOAACEA7jJA7idA6tVA5yXA5dfAABAA5fbAADOA5pDA5iFAACcA5kTAABSA5oZA5nHAACUAAAqAABEA5xFA5sTAABSA5wZA5vHAAA2AADiAABEAABwA6QfA6FZA5-HA53DAAD-A55TAABYA57FAAA2A59bAABWAACGA6EFA6BDAAB6A6DbAABWAADiAAAqA6HTAABYA6NDA6KFAAB6A6MbAABWAABEA6PbAABWAABEA6sZA6fFA6UHAAA2A6aDA6XTAACsA6ZbAABOAAA-A6eTA6dbAABoAADiAADQA6nDA6mHA6jTAADEA6lbAADkAAA-AAAqA6rTA6qbAABoAABwAADMAABiA7LFA68XA6xTAABSA67ZA62HA61bAADqAACCA66DA65bAABOAACCAADoAAB-A7KfA6_DAAB6A7JZA7GHA7DTAAFGA7FbAABWAACCA7IbAABWAADiAAB-AAAiA7hZA7gHA7XDA7QXAACUA7WfA7TTAADEA7VbAABWAACCAAAiA7fbA7afAABWA7eXA7dTAABSAACsAAAiAACGAAAqAAB-AACAA8FdA8EbA71TA7oVAABoA70ZA7vHA7sDAADEA7uFAAEUAAAAA7zDA7yFAABOAAAqAAAOAAB-A8DZA8CVA79HA76FAAA2A78DAADkAAAAA8BDA8AFAABOAAAqAAAOAAAuAAA6AACEAACABBmfA_bXA-iZA9XHA8odA8NVAABAA8bTA8QDAADEA8SFAADsA8UpAABqA8WbAAA-A8aJA8ZLAACqAACGAACEA8dFAADsA8nDA8gpAABqA8ibAADuA8mJA8lLAADwAACCAACEAACsA9EbA8rDAADuA8tpAABqA85FA84LA8xJAAD2A83nA80TAAA-A82VAAA2AAB8AAAKAACAA9DJA88TAAA-A9CnA9BVA9ALAADAAACAAACsAAAKAACQA9GpAABqA9WJA9VLA9OFA9LTAAEYA9NVAAA2AABoA9UDA9RTAADEA9TVAAD8AABoAABOAACAAACEA9_dA9aVAABAA9mTA9dbAAA-A9lDA9gFAADCA9kLA9jJAACqAACEAAAqAADiA94JA9vLA9qbAACmA9uDA9tFAAAAAABMAADiA93FA92DA91nA90bAABOAACCAAAKAADoAAAqA9-DA99FA98bAABOAACEAAAwAAAOA-ZbA-YLA-PJA-EVAADAA-OFA-NnA-IpAABqA-KTAAA-A-MDAAAAAAD0AAAKAABKA-XDA-STAAA-A-WFA-VVAAEKAAB8AABKAAAOAACAA-hJA-gLA-fFA-eDAAAAAADiAABKAACAAACEA_GTA-5VA-mbAAA-A-yDA-pFAACsA-rdAABAA-xHA-wLA-vJAAAuAACEAACAAABKA-4JA-1LAAAuA-3dAABAAACAAACEA_FLA_EdA-9JAACqA_BDA_AbAAA-AACEA_DbAAA-AACEAABCAAB-A_aJA_TVA_SbA_LLAADAA_PFA_OdAABAAACAA_RdAABAAACAAABEA_ZLA_YbA_XdAACmAABCAABEAAB-AAA6BBlZBAkHBAFVA_wTA_hFAAA2A_jDAADEA_rdA_mbAABoA_qJA_pLAAAuAACGAACEA_vJA_uLAAAuAACAAACQA_yFAAA2A_8DA_7bA_2dAADkA_6LA_5JAAD8AABSAACAAAC8BAELBADdBACJBABbAACmAAC8AABSAAC-AACyBAbTBAIDAADEBASFBARdBAQLBANJAAEYBAPbAAEUAACEAAAoAACkBAaJBAZLBAYbBAXdAACmAACkAACgAAAoAACcBAjLBAiJBAhbBAgdAACmAACkAAC8AABSAAAoBBODBA9FBAyVBApTAACsBAxJBAsLAAAABAwdBAvbAABOAAC8AACAAABSBA8LBA1JAAAABA7TBA6bBA5dAABOAACkAACEAABSAAAoBBNVBBMLBBLdBBGTBBDJAAAuBBFbAABoAACEBBKJBBJbAACmAAC8AABSAABKAAAqAACeBBkTBBjJBBaLBBTVAAAuBBZFBBYbBBXdAACmAACkAADiAACeBBiFBBhVBBgdBBfbAABoAADiAACAAAAoAAAqAAAOAAC6AAA0AAAE"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1030


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1030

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1030


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1030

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1030


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1030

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1030


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1030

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

theorem checked_weights_019 :
    witnesses019.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_019 : witnesses019.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_019 blocker listed)

theorem checked_weights_020 :
    witnesses020.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_020 : witnesses020.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_020 blocker listed)

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018
#print axioms checked_019
#print axioms checked_020

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1030


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1030

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1030
