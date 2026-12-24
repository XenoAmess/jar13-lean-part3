module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1029

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1344, 1984, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [65], [130], [68], [258], [136], [132], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨98412, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98496, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨921, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨771, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨821, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1285, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨101008, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100755, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101536, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104448, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130112, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2132624, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1449, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2133152, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2132233, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2136064, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1116425, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1120256, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2662, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨5270, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨29840, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1542, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨1117334, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114304, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1692, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨26112, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨172, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨4618, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨24732, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨122972, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1138780, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨114700, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43520, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨49248, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨51718, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨1117344, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53958, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨1114202, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1117242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5178, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨52224, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨4361, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨24624, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨44038, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨119344, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3158, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨111104, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24582, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨27728, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨100773, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨114848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨29706, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨4517, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨106640, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2762, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨119808, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨111664, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5132, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨4668, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨102992, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27850, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨106556, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102757, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41040, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨114746, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3276, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨106506, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98394, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100874, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101434, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29344, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨29196, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [68]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1331, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨44080, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨101388, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4774, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨24746, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨82080, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨78336, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨73872, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨73738, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1706, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨81932, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨44202, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨86534, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41162, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨41062, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨75276, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25859, ⟨[(0,6), (1,6), (0,8), (2,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨54464, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨6252, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨88160, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86576, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46278, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨83466, ⟨[(1,6), (4,6), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49356, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨84586, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81978, ⟨[(1,6), (4,6), (1,7), (2,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨111622, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45760, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨87040, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108192, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨106662, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨75424, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1116838, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨73894, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76480, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55308, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨6234, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨55354, ⟨[(1,6), (4,6), (1,7), (2,7), (3,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨42592, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨85082, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54362, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨3145920, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2405, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨27232, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨88150, ⟨[(1,6), (2,6), (1,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49238, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨103510, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨55446, ⟨[(1,6), (2,6), (1,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨1114220, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76396, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130028, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45676, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨82070, ⟨[(1,6), (2,6), (1,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101526, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85184, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103014, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨73788, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76892, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55456, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨51760, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨76998, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44188, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨47114, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨47248, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨79952, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨78854, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2132490, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51882, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨42700, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨3151872, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30826, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [66]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99932, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101030, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100924, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30812, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨53852, ⟨[(2,6), (4,6), (1,7), (3,7), (1,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨50768, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨116368, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1116816, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨83600, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84678, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47164, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨50890, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨78896, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46186, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨51868, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨2505, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27340, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨47270, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨99946, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨79974, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AhghAMfPAEifAAFNAAAEACHXAAIZAAAYAA0LAALVAAAWAAfHAAOdAABuAAYbAARDAACUAATJAAB4AAVFAAA6AAXTAABIAAAwAAeTAAbDAACYAAdFAAA6AABmAAA4AArTAAiJAAASAAqFAAlDAAEyAAndAABuAApbAABIAABwAACCAAtdAABuAAzbAAyFAAxDAADeAAA8AACCAAA4ABUJAA3TAAASAA5bAAB4ABHHABAFAA9dAABGAA_VAACkAAA4ABCDAAAGABGVABFdAABYAABmAAAwABTDABOFABLVAAEMABNdAAEKAAA4ABSVABRdAABYAACeAACCAAA8ABsHABhDABYTAACYABabAACUABgdABdFAABGABfVAABYAAAOAABcABrFABkdAABGABmVAACkABqTABpbAABIAABcAAAOAAAAAB8VABzTABwbAABIABydAABYAABcAB7FAB6DAB3bAABeAB5dAABYAABcAAA8AACEACGTACFDACEFACBbAABIACDdAABMAABcAACCAABWAAAOADRLACKdAABuACgbACNJAAB4ACfTACQVAADcACYDACTZAABkACVFAADeACXHAACUAACCACaZAABkACeFACdHAAA6AADqAABiAABqAC8VACjZAAByACtHACmFAAA6ACsDACpJAAAGACrTAACyAABqAABmAC1JACwTAAAOAC0DACzFAAAAAACeAAA8AC7FAC6DAC5TAAAwAABqAADqAAE2ADQJADHFADGTADBZAAB0ADDDAAAAADFHAAA6AABwAAA4ADPDADOTADLHAAAGADNZAAB0AACCAAA4AABmAABoAD5JADUbAAB4ADmdADlVADYTAAE8ADaZAAB8ADgFADdHAABGADfDAAEKAAA8ADkDADjHAAAGAADGAAAqAAC2AD4TADpZAAB0ADxHADsDAAAGADwFADvVAAA2AAC2AABmAD3DAD2FAD1VAAAwAAC2AADGAAEuAAD4AEhVAEQFAEFdAD-ZAAB8AEAHAABGAEEDAEDTAAAwAABqAADqAEPbAEOTAEJZAABkAELDAAAwAENHAADAAADqAABqAABcAEgTAEXZAEUbAABkAEWdAAB8AABcAEfDAEeHAEbbAACUAEddAADOAABcAADGAAAAAABqAAC2AHELAEldAACqAFvVAEoZAAByAFQXAErNAAC2AE9JAEuTAAAOAE2DAExHAAAGAEzFAAAAAE1bAACuAACeAE8HAE5FAAA6AE7bAACuAABmAAA8AFHFAFAHAAA6AFGbAFDDAADkAFFTAADgAAA8AACOAFPbAFODAFLHAACwAFNTAADgAAE4AAD8AACOAFgHAFTFAAA6AFbDAFWJAAAGAFYTAACyAFabAACwAABIAFfTAFebAADgAABmAABMAFoTAFnFAFkDAAAwAFmbAADgAAEeAADoAFuDAFtFAFsbAADkAABIAADoAAA8AHDXAGQNAFzZAABEAGBHAF2FAAA6AF8DAF5TAAB6AF7bAACwAAA4AGATAF_bAADmAABmAAAwAGJTAGIFAGFDAAAqAGHbAADmAABwAACCAGPFAGODAGNbAADkAAA4AAA8AACCAGqJAGfFAGUDAAAAAGcTAGXZAAB0AGZHAAA6AGbbAACuAABwAGebAACuAAA4AGhbAACuAGpTAGkZAAB0AGoHAGnDAAAGAABmAACCAAA4AG2FAG1bAGuDAADkAGyZAGxTAACsAAE6AG0HAAA6AADyAACOAHCDAHBTAG8ZAG7bAACsAACOAHAHAG_bAACwAACOAACCAAE6AAD8AABYAJSJAIlXAHwNAHJZAABEAHdHAHMDAAAGAHOTAABqAHWFAHRVAACSAHTbAACuAHVdAAC0AAA4AHcVAHZbAACuAHbdAAEOAABmAAAwAHfTAABqAHvDAHoVAHjFAABiAHlbAACuAHndAAEOAACeAHuFAHrbAACuAHtdAAEKAAA4AACCAAA8AHybAACuAIMTAIBDAH2ZAAB0AH4HAAAGAH8FAH7dAAEKAABKAIAVAH_dAAFAAABKAACCAILdAIEZAAB0AIKFAIHHAAC0AIJVAAFAAAFKAAC-AABKAIYDAIXdAIQFAAEKAISHAAAGAIWZAIVVAADaAADuAAEIAABKAIkFAIjVAIeZAIddAADaAABKAIiHAIhdAAC0AABKAAA8AADuAAC-AInbAACuAJRTAIqZAAB0AI6HAItDAAAGAIzFAIwVAAA2AIydAAC0AABYAI5NAI4VAI3dAAFAAABmAABeAAC-AJKNAJJDAJIrAJDFAJAVAAAwAJCdAAEKAABYAJHVAJGdAAFAAADoAACCAAAkAAEeAJQFAJPDAJOVAAAwAAC2AAEeAADGAABIALiNAKHXAJWZAABEAJsHAJhDAJaTAAB6AJgVAJdbAACwAJfdAAEOAABcAAAOAJrFAJkVAACSAJqTAJnbAADmAJpdAAC0AABcAAAOAAAAAJ8VAJzTAJwbAADmAJydAAEOAABcAJ7FAJ6DAJ3bAAEaAJ5dAAEOAABcAAA8AACEAKGTAKFDAKEFAKBbAADmAKDdAAFCAABcAACCAABWAAAOALJTAKQZAKLbAACsAKPVAKOdAADaAABcAACiAKwVAKhDAKUFAAAwAKaHAKXbAACwAKZdAADOAABcAKgrAKfbAKedAAA4AADoAAFEAAAkAKvFAKoHAKlbAADAAKndAAC0AABcAKurAKtbAKsdAAA4AADsAAEeAAAkAAAAAK-HAK9bAK0DAACwAK2pAAA0AK8rAK7FAK6dAAC0AABYAAAAAAAkAACiALIDALHFALGrALFbALEdAABmAABYAACiAAAkAACCAABWALhVALgdALNZAADaALZHALQFAAC0ALSpAAA0ALYrALXDALWbAACwAABIAAAAAAAkALfDALeFALdbAABmAABIAACEAAA8AAEYAAAOAMOXAMNbAMMdAL5FALwVALpZAADaALrDAABmALtHAAC0ALvTAAA4AAA8ALyDAABmAL2ZAL1TAACsAAAOAL4HAAC0AABWAMDVAL8ZAADaAMCDAL_HAACwAMBTAAA4AACEAAAAAMLDAMGHAACwAMKZAMJTAACsAAAOAACCAAAAAABKAACOAMeTAMdbAMcVAMTZAACsAMXFAMWdAAA4AABKAMbHAMaDAACwAAAAAADGAAC2AACOAABqAXXZAQyHAOVfAMkXAAAYANMFAMndAABGAM5bAMqDAACUAMsTAABkAMyLAMvJAACKAMxNAAACAABqAM0VAACCAM4JAM3NAACOAAC2AAAOANDNAM8LAAACANCJAM_VAACCANBTAACGAAA4AABcANFVAACCANLTANKJANJLAACEAAC2AABoAAA4ANwDANPbAACUANfdANSVAAB8ANYJANVLAACQANXNAACWAAC2ANaTAAA8ANeLANdNAABKAABqAAAOANhTAAA8ANpNANkJAACWANoLANnVAAB-AAA4AABcANvLANuVANtJAABWAABqAAA4AAD4AOCVANzdAAB8AOBbAN2TAABkAN8LAN5JAACAAN7NAAB-AABqAOANAN_JAACOAAAAAAAqAABmAOUTAOFbAABkAONJAOMdAOJLAABgAOLNAACGAAC2AABmAOTLAOSNAORdAABKAABmAABiAAAAAAAwAPPbAOgdAOZDAACwAObFAAC0AOdTAACsAOfVAADaAAAwAOiTAACsAPIXAOzNAOmJAAEiAOsFAOpLAADGAOrVAACCAAAOAOuDAACwAOyLAOxVAAC2AAAwAAAAAO1DAACwAO3pAAAoAO_FAO6VAACCAO-JAO9LAAESAABKAAE6APHJAPGrAPFVAPELAAFIAABKAAAwAAAaAAD8APOVAPLFAACCAPNDAACwAABMAABYAP_dAPSVAADaAP4XAPjNAPWLAADIAPcDAPZJAADqAPbTAAA8AAAOAPeFAAC0APiJAPhTAABqAAAwAAAAAPlFAAC0APnpAAAoAPvDAPqTAAA8APuJAPtLAADUAADuAACOAP3LAP2rAP1TAP0JAADKAACOAAAwAAAaAAC-AP-TAP7FAAC0AP9DAAA8AABeAABIAQpXAQYNAQNDAQEJAADqAQMLAQHFAADGAQJTAAA8AQLVAAC2AAA4AABcAQXFAQQLAADGAQSVAACCAQWJAQVTAABqAAA4AABcAABmAQoJAQnLAQgDAQdVAABWAQfTAAA8AAA4AQmFAQjTAACEAQlVAACCAAA4AABmAABKAACOAQxVAQwTAQtFAACCAQvDAAA8AABmAABIAABYAS2fAQ1XAAAYARrVAQ4dAAB8ARObAQ7TAABkARFJAQ-LAACAAREFARBDAADWARDNAACOAAB6AAA6ARNDARIFAADWARMNARLLAAB-AAA6AABqAAAGARgLARRNAAB-ARZJARUTAAAOARYDARXFAAAAAAFQAAB6ARfTAReDARdFAAAwAAA-AAAGAABqARqFARpDARkTAAAwARoNARnJAAD-AABcAAD4AACoAAA6ASRTAR-NARvbAABkARxJAACGAR9DAR4FAR1LAAEQAR3dAAC6AABcAR8LAR7dAABKAAA-AAA6AAAGASAbAABkASQLASJJASEdAABgASIDASHFAAAAAACSAACIASPDASOFASNdAAC6AABoAACSAAAGAAC2AStNASiLASZJASWbAACOASYdAABKAAA4AShFASgDASdbAAC-ASfdAABKAAA4AAAGAAA2ASsJASrDASqFASnbAACOASpdAAD8AAA4AAA6AACyAAAOAS1FAS0DASzJASyLAAAAAAC2AABqAAB6AACSAVgNAT7XATWLATDJAS8VAAC2AS-TAABqATAbAAEiATCdAADIAAA4ATFdAADIATVDATOFATJTAAAqATLVAAC2ATNbAAFWAAA4ATQVAAC2ATUTATTbAACsAAA-AAA2AAAGATqJATZbAAEiATpFATiDATdVAABiATfTAABqAThdAAD6AAA4ATkTAABqAToVATndAADaAACoAACyAAA6AT6DAT5FATyVATvbAAEkATxdAADaAABcAT4TAT1bAACsAT3dAAC6AABcAAAOAAA6AAAGAUlTAUOVAT_bAACsAUBdAADaAUJDAUEFAAAwAUIJAUHLAAAOAAA6AAA-AUNJAUMLAAAOAACoAAAGAUQbAACsAUeLAUZFAUYdAUVDAAC6AUXJAADKAAAGAABYAUddAUcJAADKAAEcAABYAUkDAUjFAUidAAC6AABYAAA6AAC4AU9VAUodAADaAU2JAUxDAUwbAUtFAAEkAUvLAAFIAAA6AABIAU1LAU0bAAFIAABIAAEoAU8DAU7FAU6bAAEkAABIAAFMAAAGAVVDAVMJAVFLAVEbAVDdAABcAABYAABIAVLbAVKFAVJdAABmAABYAAA6AABIAVULAVTFAVSbAVRdAABmAABYAABIAAA2AAAOAVfLAVeFAVdJAVcbAVbdAABcAABYAABIAAAGAAAwAACyAWsXAWLbAV0dAVlVAADaAVnTAACsAVvLAVqJAABcAVuDAVtFAABmAAA2AAAGAVzFAVyDAABmAACyAAA6AWKFAV3TAACsAWDVAV6DAAEkAV8pAAAoAWCrAWBJAWALAAFIAABKAAAGAAAaAWJDAWIJAWHLAAAAAABKAAE6AAFGAADQAWjdAWiDAWPVAADaAWbTAWSFAAC6AWarAWVpAAAoAWZLAWYJAADKAACOAAA6AAAaAWhFAWgJAWfLAAAAAADuAACOAAEqAAC8AWrFAWqDAWpJAWoLAAAAAABKAACOAAC8AADQAXCTAW3VAWwbAACsAWydAADaAW2FAW1DAAAwAAC8AADQAXBLAW6bAACsAXAFAW_DAW-JAAAAAACOAAC8AACSAAC2AXOVAXNDAXMJAXJFAXIbAAEkAABIAXLdAADaAADQAABqAAB6AXWDAXVJAXULAXTFAAAAAACSAAC2AABqAAB6AdnHAZ4fAYLFAXcdAABGAX0bAXfDAACUAXpLAXiNAAACAXkJAACKAXoXAXnTAABIAAB0AABEAXzVAXsXAACkAXyNAXvTAADAAXxJAACOAAB0AABEAAByAYALAX3NAAACAX_XAX6VAACkAX-TAX9JAAE0AAAuAAA4AABEAYKVAYJTAYEXAACkAYINAYHJAAEwAABcAABEAACcAAByAY5DAYObAACUAYmJAYbLAYSNAACWAYaXAYVVAACaAYXdAACQAYZTAACYAAA4AABEAYdNAACWAYlXAYgTAACYAYkVAYjdAABYAACcAAByAABEAY4TAYpXAACYAYxVAYwNAYtLAAFUAYvdAADOAABcAABEAY3LAY2NAY1dAABKAAAuAABEAAByAAB0AZlLAZUVAZFXAY-dAABYAZEbAZBTAABIAZDJAACiAAB0AABmAZTNAZMTAZJbAADuAZLdAABKAABmAZSJAZPbAACOAZRdAABKAABmAAB0AABEAZkJAZjTAZcXAZZbAABIAZbdAAEYAABmAZiNAZfbAACOAZhdAABKAABmAABEAAAwAAAsAZ3TAZ2VAZtXAZqbAABIAZsdAABYAABmAZ1NAZ0JAZxbAACOAZzdAAE6AABmAAAAAABEAAByAACmAcYXAbVNAasLAaXJAaIFAZ_DAAAAAaBbAAESAaDTAABqAaFVAAC2AaHdAAC0AAA4AaSDAaLVAAC2AaNdAADUAaPTAABqAaRbAACwAAA4AaUVAAC2AaWTAABqAAAwAarTAaiFAabDAAAqAadbAAEEAafVAAC2AahdAAC0AAAuAakVAAC2AaqDAanbAACwAapdAADSAAAuAAAsAAB0AbEJAbDVAa4DAaxFAABiAazdAADwAa1TAABqAa3bAACwAACcAbAFAa7bAAEUAa9TAABqAa_dAAC0AACcAbCTAABqAACmAAByAbUVAbTTAbMFAbJbAADAAbLdAAC0AABcAbSDAbPbAACwAbRdAADOAABcAAAAAAB0AAByAb7bAbodAbZDAACwAbbFAAC0AbjLAbeJAABcAbiTAbhVAAA4AAAsAAB0AbnTAbmVAAA4AAByAACmAb6VAbrDAACwAbzFAbuTAADAAbyJAbxLAAESAABKAAB0Ab5LAb4TAb3JAAAOAAD8AABQAABKAADEAcPdAcOTAb_FAAC0AcHDAcCVAADOAcGLAcFJAADUAACOAAByAcNLAcMVAcLJAAAOAACOAADMAAC-AADYAcXVAcWLAcVJAcUTAAAOAADYAACOAABKAADEAdmNAdPLAc-JAcnFAceDAAAAAcgbAAESAcmTAcjVAAAOAcldAAC0AABYAABIAcxDAcqdAADUAcwVActTAAAOAcvbAACwAABIAABYAc5VAc0TAAAOAc4bAc3dAABcAABMAABIAc9bAc8dAABcAABYAABeAdObAdNTAdGFAdDVAADAAdFdAAC0AABYAdIDAACwAdMVAdLdAAA4AAEAAAAsAAB0AAEgAdlVAdaTAdZdAdUDAADOAdWFAAC0AdYbAAA4AAFSAAEWAdkJAdjbAdeDAACwAdiFAdhdAAC0AAEWAACmAABIAAB0AAByAABEAgTFAfEDAeTXAeAVAdtTAAAwAd_JAdwNAABiAd4fAdzbAABeAd1LAAAAAd3dAABYAACcAd6LAAAAAd-bAd9dAABmAABKAADYAAB0AeSLAeDJAAAAAeRTAeGNAAAqAeMfAeJbAABIAeLdAABMAAAuAeQbAePdAABmAADEAACOAAB0AAByAfDNAesfAehJAeYLAAAAAegVAebdAAD8AedTAAAwAefbAACOAACcAAByAerTAekVAAAwAeqLAenbAAC-AepdAABKAAAuAAByAAB0Ae4VAevTAAAwAe3JAeyLAAAAAe2bAe1dAABmAAEWAABIAAB0AfCLAe7JAAAAAfBTAfAbAe_dAABmAABYAAEgAAB0AAByAABEAgSTAfrXAfaVAfZJAfKNAABqAfSfAfNLAAAOAfPbAABIAfRdAABYAACoAfULAAAOAfYbAfXdAAA4AABKAAC8AAAGAfqJAfpLAfeNAABqAfkfAfhbAABIAfjdAAEYAABwAfobAfndAABcAADEAAC8AAByAAAGAgRNAf-fAf9JAf2VAfxLAAAOAfzbAACOAf1dAAE6AACoAf8LAf5bAACOAf7dAABKAABwAAByAAAGAgIVAgHJAgCLAAAOAgGbAgFdAAA4AAEWAAEeAAAGAgQLAgPbAgOJAgNdAABcAABYAAAGAAEeAAByAABEAAA8AhfLAheVAg3XAgmTAgZJAAAOAgbNAAC2AghfAgebAABIAggdAABYAAA-AglbAgkdAAA4AADQAACOAg2JAgpNAAC2AgvfAgsbAACiAgudAABYAACeAg1DAg0bAgzdAABcAADQAADYAAA8AAB0AhJTAhINAhBfAg8JAAAOAg-bAADuAhAdAABKAAA-AhDJAAAOAhHbAhGdAAA4AADoAAEgAABEAhTfAhSNAhRJAhObAACOAhQdAABKAACeAAB0AABEAhdNAhcJAhbDAhabAhZdAABcAADoAABIAAA8AAB0AABEAACCAAA6A2iPArrZAlcHAixFAhmLAAA6AhoVAACCAiQXAh_TAh2fAhtNAABEAhvJAAB0AhxDAAA8AhzbAABIAh1dAADoAABcAh4NAABEAh6JAAB0Ah-bAh9dAACeAABKAACOAiBNAABEAiJfAiIJAiFbAAEgAiHdAADoAAA4AAAOAiPJAiObAiNdAAA-AABKAADuAAAOAiiTAiTJAAB0AihNAicfAiXDAAA8AiZbAADYAibdAADQAABcAigbAifdAACeAABYAACiAAC2AiwJAivNAiqfAinbAACOAipdAADQAAA4AiubAitdAAA-AABYAABIAAC2AAAOAkBDAi0TAAA8AjcXAi3NAABEAjLfAjCVAi7LAAByAi9bAAEeAi_JAAAGAjBdAABYAABcAjEJAAAGAjKLAjHbAAEeAjJdAAEWAAA4AAAOAjNJAAAGAjVVAjQLAAByAjUbAjTdAABwAABKAACOAjbLAjabAjZdAACoAAE6AACOAAAOAjuVAjfJAAAGAjhLAAByAjtNAjofAjlbAAC8AjndAADEAABcAjsbAjrdAABwAAEYAABIAABqAjwJAAAGAkANAj5fAj4LAj1bAAC8Aj3dAABKAAA4AAAOAj_LAj-bAj9dAACoAABYAABIAAAOAABqAkzXAkENAABEAkcfAkRVAkILAAByAkQJAkLTAAB0AkNbAAEgAkPdAABYAABmAAAAAkbTAkUJAAB0AkaLAkXbAABIAkZdAAEWAABmAAAAAAAwAkoJAkfTAAB0AknVAkiLAAByAkmbAkldAAAuAABKAAC-AAAwAkyLAkrVAAByAkxdAkwTAkvbAACcAACOAAAwAAD8AAAAAlHVAk2LAAByAlGJAk5TAAB0AlFNAlAfAk9bAACOAk_dAADEAABmAlEbAlDdAAAuAABMAABIAAAqAAAAAlbTAlKJAAB0AlaNAlTfAlSLAlPbAADYAlRdAABKAABmAAAAAlZbAlYLAlXdAACcAABYAAAAAABeAABiAAAwApMfAmtXAlgNAABEAl4LAljVAAByAlvTAlmJAAB0AlobAABIAluDAlrFAACmAltdAAEWAAC0AACwAlxdAAEWAl3DAl2FAl1bAAFSAAA4AAC0AADOAmKJAl7bAAEgAl9TAAB0AmFFAmEDAmBVAAAsAmDdAAEAAAA4AACwAmJVAmIdAABYAAC0AADAAmiFAmZDAmSVAmPbAABeAmRdAABYAABcAmYTAmVbAABIAmXdAABMAABcAAAOAmhdAmcVAABYAmgTAmfbAABIAACwAAAOAADUAmsDAmrbAmmTAABIAmqVAmpdAABYAAC0AAAOAAESAAAAAnxNAnMbAm5dAmyVAADEAm0LAABKAm2JAACOAm4TAADYAAAOAm7TAADYAnLFAnEDAm_LAAC-AnBVAADMAnDJAACOAAAOAnKVAnHLAAByAnJJAACOAADUAADOAAC0AngdAnPVAADEAnfDAnYFAnTLAABKAnVTAABQAnXJAAD8AAAOAneTAnbJAAB0AndLAABKAAESAADAAACwAnwDAnvFAnoLAnlTAACmAnnVAAByAAA4AnuJAnrTAAB0AntVAAAsAAA4AABcAAC0AACwAobLAoEJAn1VAAByAn3TAAB0An_FAn6DAAAAAn-bAn9dAABcAADOAACwAoDbAoCdAABcAAC0AADAAoGVAAByAoSDAoLFAoKTAACmAABqAoRbAoQTAoPdAACcAAC0AABqAAEUAoaFAoZdAoYTAoXbAACcAACwAABqAADwAABiAoxJAoeTAAB0AooFAonVAoiDAAAsAombAoldAAAuAADSAACwAAC2AowDAovbAouVAotdAAAuAAC0AAC2AAEEAAAqApBFAo4DAo3VAo2TAAAwAABqAAC2ApAVAo_dAo-TAo9bAAA4AACwAABqAADUAAC2ApLDApKbApJTApIVApHdAAA4AAC0AAC2AABqAAESAAAAAq6FAqNDApiLApRTAACmApTVAAByApdXApWNAABEApYJAAAAApcbApbdAABmAAE6AACOAphbApgdAABmAABYAABIAp0VAplJAAAsApnTAAAwApvXApqNAABEApubAptdAABmAABKAACOApzbApydAABmAAEYAABIAqEXAp3NAABEAp_TAp6JAAB0Ap-bAp9dAABmAABKAACOAqDbAqCdAABmAABKAADuAqMdAqHbAABmAqLTAqKJAAB0AACiAABIAABYAq5bAqiJAqRTAAB0AqhXAqaVAqVLAAByAqXNAABEAqZdAAAuAABKAqcNAABEAqgLAqfdAABcAADOAAFUAACYAquLAqtNAqmXAABEAqsTAqpVAAByAqrdAACcAABYAACYAACWAq4NAqxXAABEAq3VAq2dAq1TAAA4AACYAACQAACaAACWAACUArqdArTbArILAq_VAAByArBTAACcArHXArENAABEArGJAABcAAEwAACkArSNArLXAABEArRVArOTAAA4ArQJAAAuAAE0AACkAAACArpDArgLArXVAAByArfXAraNAABEAreTArdJAAB0AACOAADAAACkAroNArnJArkXAABEArmTAAB0AABIAACKAAACAACUAABGAyRHAwOfAtlNAsaXAsFTAr6VArzDAAB6Ar1JAABqAr3LAAC2Ar5FAACSAAAAAr8DAAB6Ar-JAABqAsCFAsBdAADQAADaAsEbAABIAAEkAsRVAsILAAC2AsQbAsLFAACSAsNDAAC8AsPJAACOAAAAAACsAsZbAsYdAsVFAADQAsXDAAC8AAAwAADaAACsAs8bAsldAseFAADQAsgDAAC8AsiJAACOAskLAABKAAAAAsnDAAC8As7VAswTAsrFAAEqAstJAACOAsvLAADuAAAAAs6FAszrAAAaAs5pAs2LAAA6As4JAACOAADKAAAoAAC6AADaAtUdAs_FAADQAtTTAtIVAtDDAAFGAtFJAAE6AtHLAABKAAAAAtSDAtRpAtMrAAAaAtOJAAAGAtQLAABKAAFIAAAoAAEkAACsAtkVAtjTAtcLAtZFAAA6AtbDAACyAABmAtiJAtfDAAAGAthFAAA2AABmAABcAACsAADaAvLXAuiTAuLVAt0DAtrLAACyAttFAAAwAtvJAAAGAtxbAABIAtzdAABYAABcAt-JAt3LAAAOAt5FAAA2At7bAABIAt9dAABYAABmAuGLAuBbAABIAuDFAAA6AuFdAABYAABmAuIbAABIAuKdAABYAABcAuhdAuUJAuPDAAAGAuRFAAFMAuTbAABIAAEkAuaDAuXLAAEoAuZbAABIAAFIAucbAABIAugFAufLAAA6AAFIAAEkAADaAu6VAu5bAusLAunDAAC4AupFAAA6AurdAABYAAC6AuyFAuvdAABYAuxJAAEcAADKAu0dAABYAu4DAu3JAAAGAADKAAC6AACsAvKbAvJdAvCDAu_JAAAGAvBLAACoAAAOAvIFAvFJAAA-AvHLAAA6AAAOAAAwAADaAACsAvxLAveJAvPDAAAGAvRFAAA6AvZVAvUTAAAOAvYbAvXdAABcAAC6AACsAvdbAvcdAABcAADaAAEkAvwbAvhFAAA6AvpDAvoTAvlVAACyAvndAACoAADaAABqAvvVAvuTAvtdAAA4AAD6AABqAABiAAEiAwFJAwEdAv1DAAAGAv9FAv8VAv5TAAA2Av7bAAA-AACsAAC2AwDTAwCVAwBbAAA4AAFWAAC2AAAqAADIAwNVAwMTAwLbAwKdAAA4AADIAAEiAABqAAC2AyQXAxbVAw2TAwbNAwUFAACSAwWDAAB6AwYJAABqAwaLAAC2AAAAAwnLAweJAAAOAwgDAACyAwiFAAA6AwmbAwldAAA4AAD8AACOAwxJAwqFAAA2AwsDAAAGAwwbAwvdAAA4AABKAAC-Aw1bAw0dAAA4AABKAACOAxKNAxJbAw6LAAC2AxCJAw9DAAAGAw_FAACSAxBdAABoAAC6AxIdAxFDAACIAxHFAACSAAAAAABgAABkAxabAxZJAxODAAAGAxUFAxRLAAA6AxTdAAA-AABKAxYLAxXdAABcAAC6AAEQAACGAABkAyPdAx6bAxpLAxgFAAA6AxiDAACoAxoTAxlNAAD4AxnJAABcAAD-AAAwAx5NAxyJAxtTAABqAxvDAAAGAxxFAAA-AAAwAx4TAx1DAAB6Ax3FAAFQAAAAAAAOAAB-AyOTAyFJAx-DAAAGAyEFAyBNAABqAyDLAAA6AAB-AADWAyNLAyIFAAA6AyMDAyLNAAB6AACOAADWAACAAABkAAB8AAAYA0vfAz2bAzHdAyeXAyXVAABYAyZTAABIAydFAycDAABmAAA8AACCAywNAyhJAACOAyjLAABKAyrDAymFAABmAyqTAypVAAA4AACCAACEAyvVAyuTAAA4AAA8AABWAy8DAyzFAABmAy7LAy6VAy3JAABcAy5TAAA4AABqAACCAADGAzGJAy_LAABcAzFFAzETAzDVAAA4AAC2AAA8AADGAADqAz1VAzQXAzLTAABIAzPFAzODAABeAAA8AAC0AzmNAzlFAzkpAzdDAzWLAAC-AzYrAAAaAzaTAAAwAzcJAACOAADKAzjTAzgJAACOAziLAADuAADUAAA8AAAoAAC0Az0LAzvDAzuFAzrJAAAAAztTAAAwAABqAAC0AzzJAzyTAAAOAAA8AADqAADIAADaA0mdA0lTA0AXAz7VAABYAz_FAz-DAABMAACwAACCA0WNA0VDA0UpA0NFA0GJAAD8A0IrAAAaA0KVAAAwA0MLAABKAAFIA0TVA0QJAAE6A0SLAABKAAESAACCAAAoAACwA0kJA0fFA0eDA0bLAAAAA0dVAAAwAAC2AACwA0jLA0iVAAAOAACCAADGAAEiAACsA0uDA0tFA0sTA0rVAAAwAADaAACsAAC0AACwA2hXA16FA1XDA1GVA01TAAAwA1FbA0-JA05LAAAAA07NAABiA09dAABmAABKA1AdAABmA1ELA1DNAAC2AACGAABgAABkA1WdA1JbAABmA1VTA1QLA1NNAAAqA1PJAAAAAACOA1UJA1TNAABqAAB-AACAAABkAAB8A15bA1qdA1pTA1iNA1dLAAD4A1fVAAA4A1hJAABqAABWA1oJA1lLAABcA1nVAAA4AAB-AACWAAA8A14VA1zJA1yTA1vLAAAOA1xNAABqAABKAAA8A13LA12NAAC2AACWAACQAAB8AACUA2gdA2PbA2GNA2FVA2ATAAA4A2CJAABoA2ELAAC2AACEAACCA2OLA2JJAABcA2NVA2MTAAA4AACGAACCAAACA2fDA2eTA2ZLA2YVA2VJAAAOA2XNAAC2AACOAACCA2dJA2cNAABqAAACAACKAABkAACUAABGAAAYA-gfA7_LA5yJA3jNA24XA2pTAABqA2rbAACOA2tVAAC2A23ZA20FA2xHAADGA2zDAAAAAACwA22dAABKAAA4AACsA26bAACOA28dAABKA3QFA3HVA3ADAAAAA3GHA3DZAACCA3FTAAAOAACsAACwA3PZA3KDAAAAA3OHA3NTAACEAAA4AACwAADaA3aVA3ZDA3WZA3VHAABWAAC0A3YTAAAOAACsAABmA3iZA3hDA3gHA3fTAAA8AAA4AAC0AABmAADaA4_XA3-TA3nVAAAOA3pdAAEYA39ZA3yHA3tDAAA8A3vFAACEA3xbAABIAABmA38FA37pA32rAAAkA34DAAAAA36bAABIAACwAAA0AAC0AADaA44ZA4ZVA4MHA4DDAABWA4FFAACCA4HrAAAkA4JbAACiA4LdAABYAABmA4ObAACiA4YDA4XpA4SrAAAkA4UFAAAAA4WdAABYAAC0AAA0AACwA4pDA4cFAAAAA4kHA4frAAAkA4hbAAEeA4jdAADsAAA4A4obA4ndAABcAAC0AADAA43FA4yHA4trAAAkA4vbAAFEA4xdAADoAAA4A42bA41dAABcAADOAACwAAAwA4-bA47VAACiA49dAABcAADaAACsA5xZA5cHA5NVA5ETAAAOA5GDAABWA5IFAACCA5MbA5LdAABcAAFCAADmA5XTA5QFAACEA5SDAAA8A5WbA5VdAABcAAEOAAEaA5bbA5adAABcAAEOAADmA5oDA5fFAAAAA5nVA5iTAAAOA5mbA5ldAABcAAC0AADmAACSA5wTA5rVAAAOA5vbA5udAABcAAEOAACwAAB6AABEA6gXA6fbA52TAABIA6eZA6PHA6ANA57FAADGA59DAAEeA5_VAAC2AAAwA6CDAAEeA6ErAAAkA6KFA6HVAACCA6JdAADoAAFAA6OVA6NdAABYAAEKAAAwA6dDA6YFA6TNAAC-A6VVAABeA6XdAABmAAFAA6cVA6bdAABYAAC0AAA2AAAGAAB0AACuA7WNA7VbA68TA6xDA6mFAAC-A6oVAADuA6uZA6rHAAA8A6tdAABKAAC0A6wdAABKAADaA6zdAABKA67FA66HA63ZAAEIA65VAADuAADaAAAGAAEKA7IDA6_dAABKA7HZA7CFAAC-A7GHA7FVAAFKAAFAAAC0AAB0A7UZA7THA7QFA7NVAACCA7PdAABKAAFAA7SdAABKAAEKAAAGAAB0AACuA7-ZA7rHA7qTA7bDAAA8A7jVA7eFAACCA7ibA7hdAAA4AAEKAACuA7pFA7obA7ndAACeAAEOAACuAABiAABqA79DA78TA71FA7wVAAAwA70bA7zdAABmAAEOAACuA77VA76bA75dAAA4AAC0AACuAACSAABqAAAGAABEA-fdA9WVA8DXAABYA83NA8eJA8TFA8IDAAD8A8KTAAE6A8QZA8NHAACCA8PbAACOAACwA8SbAACOAACsA8VbAACOA8dDA8aZA8ZHAADyAAA6A8cTAAE6AACsAADkA8qFA8pbA8iTAAA4A8oZA8lHAACCA8nDAABmAAAGAAB0AACuA82DA8vTA8ubAAA4AACuA81ZA80HA8zbAABwAACuAAA6AAB0AAAAA9VZA9IHA9BTA88FAACCA8-DAAA8A9AbAAA4AADkA9DFAACCA9HDA9GbAABwAADmAAAqA9UFA9PDA9MTAAAwA9ObAABmAADmA9TTA9SbAAA4AACwAAB6AAA6AABEA-eZA93XA9oHA9hTA9cDAAA8A9eFAADoA9gbAABIAADkA9jFAADoA9nDA9mbAAEeAADgAAAwA92FA9vDA9sTAABMA9ubAABmAADgA91JA90TA9zbAABIAACwAACyAAAGAAA6A-dNA-MJA-DFA98bAACOA9-DAAD8A-CHA-BTAAE4AADgAACwA-LHA-GbAACOA-KDA-JTAAA8AADgAADkAAA6A-cTA-VDA-QHAAA8A-UFA-TbAABmAACuAAA6A-bHA-aFA-ZbAACeAACuAAAAAAAGAAAOAAC2AAByAACqBC-NBA9XA_0LA_NJA-mVAAC2A-4FA-pTAABqA-zZA-sDAAAAA-uHAADGA-ybA-xdAABcAADOAACUA-3bA-2dAABcAAB8AABkA_EdA-7bAABcA-9TAABqA_DZA_CDA_BHAADqAADAAAAwAABkA_MZA_LHA_IDAADqA_KTAABqAAAwAABGAAB8A_zbA_idA_RTAAD4A_hZA_aHA_VDAAEuA_XFAADGA_ZVAAC2AAAwA_gDA_dFAABmA_fVAAC2AAA2AAAGAAB0A_kVAAC2A_yTA_xZA_sFA_pDAAAqA_rHAADGAAAGA_wHA_vDAAA8AAEKAABGAAB8AAE8AAB4BA8dBAnbBAMVA_5JAABoBADFA_8DAABmA_-TAAA4BACHBABZAACCAAB0AAAGBAFTAAA4BALZBAKDBAJHAABwAAA6AAAAAAB0BAmZBAdHBAWJBARFAAE2BATDAADqBAVTAABqAAAwBAcTBAZDAAA8BAbFAACeAAAAAAAOBAlFBAgDAABmBAkJBAjTAABqAACyAAAGAAA6AAByBA7JBAqTAABqBA6VBAzDBAyZBAvFAABiBAxHAADqAAA6AABkBA5ZBA4FBA3HAACCAACUAADeAABkAADcAAB4AABuBC9ZBCSLBBzJBBcHBBNVBBETAAAOBBGDAABWBBIFAACCBBMbBBLdAABcAABMAABIBBXTBBQFAACEBBSDAAA8BBWbBBVdAABcAABYAABeBBbbBBadAABcAABYAABIBBoDBBfFAAAABBndBBmVBBjTAAAOBBlbAABcAABIAACkAABGBByTBBxbBBsdAABcBBwFBBvVAAAOAABYAABGAACUAACYBCRTBCQbBCDHBB4DAAA8BB-FBB7VAACCBB9dAACeAABYBCCVBCBdAAA4AAEKAAEMBCLFBCKDBCHVAAAwBCJdAABmAABYAAAGBCPdBCOVAAA4AACkAABGAAB4AAASBC8VBCpHBCeTBCddBCYbAAA4BCaFAACCBCcDAAA8AADeAABuBCoJBChFAACCBCnDBCmdBClbAABwAABIAABuAAEyAAASBC7dBCybBCtTAAA4BCxDBCwFAABmAAA6AACYBC6DBC5JBC4FBC3TAAAwAABIAAA6AAB4AACUAABuAAAWAAAYAAAE"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1029


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1029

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1029


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1029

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1029


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1029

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1029


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1029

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

theorem checked_weights_021 :
    witnesses021.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_021 : witnesses021.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_021 blocker listed)

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018
#print axioms checked_019
#print axioms checked_020
#print axioms checked_021

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1029


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1029

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1029
