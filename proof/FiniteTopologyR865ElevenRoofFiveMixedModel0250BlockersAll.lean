module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0250

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1280, 1984, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [68], [130], [132], [72], [258], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49318, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨85, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540864, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49258, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1539, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨153, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨540778, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨546816, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6250, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24675, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨24656, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨52234, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51770, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55296, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30778, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2614, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨24630, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨3078, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨2565, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨27136, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1705, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨24581, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨2761, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54278, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545798, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26118, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨3274, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨27696, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨54368, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545888, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26208, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3244, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨27651, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨2716, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨30729, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1690, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨4617, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5130, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨30864, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨5228, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨30883, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨4700, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨4771, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨6156, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨29376, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨29891, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨5267, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨4666, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨1622, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨295061, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6293, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨301056, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41104, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47109, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50778, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786598, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6310, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨50793, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41123, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53840, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨45568, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49241, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5177, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨43686, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6233, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨46083, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51721, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29196, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨29801, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨786581, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3125, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨29290, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨53765, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297994, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44122, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295018, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41018, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294924, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41052, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4805, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨44092, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52384, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1637, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨49301, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52371, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2659, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨50838, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51856, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51875, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3155, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨40969, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42604, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨29846, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨43532, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42656, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46128, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43712, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5318, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨24777, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨295104, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41157, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50853, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47158, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47184, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53859, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24732, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨29756, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨27802, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨46166, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47203, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46181, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27817, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨296538, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42506, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44197, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44227, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53814, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42694, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29350, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨52281, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54355, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54325, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26314, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨540684, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26284, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨43626, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AekFALRHAEwfAAFdAAAAACDNAAuXAAJPAAAuAALZAABuAAfJAAWLAAPDAAAEAARTAABiAATBAAAOAAVVAAAaAAAUAAYTAABiAAaBAAAOAAeDAAdVAAA0AABeAABsAAtTAAmDAAjLAAAEAAlVAAA0AABeAAoBAAA2AAsLAArVAAAaAAB0AAACAAAsAAwPAAAuABYZABFbAA0JAAC0AA2BAADMAA-DAA5LAAAEAA7TAACQAA9VAABgAAAMABELABBTAACQABDVAABmAAAUAAACABXTABIJAABqABQLABLDAAAEABNBAABcABPVAABmAABSABSBAABcABWDABVVAABgAABIAAACAAA4ABuJABbbAAC0ABlLABeDAAAEABgBAAAOABkTABjVAAAMAABSAAA4ABnBAAAOABtDABsTABrVAAB4AABeAAA4AABoACCbAB5LAByDAAAEAB0BAADMAB4TAB3VAADOAAB0AAAsAB7BAADMACBDACATAB_VAAD6AABeAAAsAAACAABkADhXACGZAABuACyPACdJACKBAAAWACSLACNDAAAKACPTAABUACRVAABQAAAUACUTAABUACaVACXDAAA0ACZbAACAAAAgACcbAACAAABOACxbACoLAChDAAAKACjBAADMAClTAADSACnVAABQAAAUACqTAADSACwVACtDAAA0ACvBAADMAAACAAAMAAAiADKTAC_VAC2DAAA0AC4bAADSAC6BAAA2AC-JAC9LAAAMAAAgAAAiADBbAADSADDBAAA2ADJDADILADHJAAAwAAAiAABeAAByADWVADVbADODAAA0ADQBAADMADUJADTLAAC4AABsAAAsAABwADgLADfbADaBAADMADeDADdJAACwAAAsAAAUAABwAABeAELbAD0PADlJAACAADzTADoBAADMADuVADrDAAD6ADtLAADUAAACADyLADxDAAAKAADKAAAaAABiAEKZAD3TAACQAEBVAD6BAADMAD8DAABgAEAJAD_LAADWAADCAABiAEDBAADMAEJDAEIJAEHLAACwAAAaAABiAAAUAABWAEvJAEePAEPBAAAWAEXLAESDAAAKAEWTAEVVAAAMAABSAAA4AEdTAEcVAEbDAABaAAAgAAAaAAA4AEuZAEtTAEiBAABcAEoDAElLAAB2AEnVAABgAAAaAEsLAErVAAAMAABSAAAgAAA4AABWAAAiAHUPAFbZAE0NAAAuAE2XAABuAFKJAFBLAE6DAAAKAE8BAAAWAE-TAAAsAFAVAABeAAAUAFDBAAAWAFFTAAAsAFJDAFIVAABgAAAaAADCAFaTAFTLAFODAAAKAFQBAABcAFSVAABeAADKAFZVAFWDAABgAFYBAABcAAACAAAaAABiAFdNAAAuAGpXAF2JAFhTAABUAFjBAAAWAFtDAFmLAAAKAFoVAAA0AFsdAFrbAADqAACQAABKAF1VAFwLAABQAF0dAFzbAADqAACQAADoAAAUAGWdAGDVAF6DAAA0AF8LAABQAGCBAF_TAAA2AGBbAAA8AACQAAACAGNTAGGbAAA4AGMLAGJDAAAKAGLBAAA2AACaAADWAGVLAGQDAAAKAGUBAGTbAAA8AACQAAAUAAAMAGgLAGfTAGaVAABQAGcDAAAKAGeBAAA2AAEIAACOAGoVAGnTAGkBAAA2AGmDAAA0AAACAACOAABKAHTdAG-JAGtbAADqAGvBAAAWAG3DAGyLAAAKAG2TAG1VAABaAAAaAACQAG9LAG8TAG7VAAAMAACaAACQAADyAHSbAHJLAHITAHDVAAEQAHFDAAAKAHHBAAA8AADKAABiAHLBAAA8AHRDAHQTAHPVAABEAAAaAABiAAACAADmAAAoAJWZAInNAHYXAABuAICdAHrLAHcVAABmAHeDAAAEAHkBAHhJAAAOAHjbAAA8AACAAHqTAHnJAABqAHpbAACeAACAAAAUAH3JAHuTAABqAHwbAAAiAH2VAHzDAABgAH1BAAAOAACMAADUAIBbAH6TAACeAIAVAH9DAABgAH_BAAA8AAACAAAMAACAAIUJAIFTAABqAINLAIIBAAAOAIKDAAAEAIMVAABmAAAUAITVAIQBAAAOAISDAABgAADIAAC6AIeLAIdTAIYVAABmAIaBAABcAIcDAAAEAADAAADGAImVAIlTAIiBAABcAIkDAABgAAACAADGAAC6AJVdAIqXAABuAJATAItbAACeAI3VAIwDAABgAIyBAABcAI2JAI1LAAAMAACMAACAAI5BAABcAI_DAI-JAI9LAAB2AAAaAACAAAD-AJUbAJLVAJEDAABgAJGBAAA8AJKJAJJLAADsAADCAABiAJNBAAA8AJTDAJSJAJRLAAAyAAAaAABiAAAUAADYAAAGAKodAKBbAJqNAJbJAAAiAJpTAJeBAAA8AJkDAJhLAAAEAJjVAABEAABeAJoLAJnVAABOAAB0AAACAAAsAKAXAJtTAAA4AJ3VAJwBAAA8AJyDAAA0AJ2JAJ1LAABIAABsAAAsAJ5BAAA8AJ_DAJ-JAJ9LAAAyAABeAAAsAAAUAABWAKnJAKWNAKNLAKGDAAAEAKMTAKJBAAAOAKLVAAAMAACaAACQAKVTAKQBAAAOAKUDAKTVAAB4AABeAACMAACQAKmXAKlTAKaBAAA2AKgDAKdLAAAwAKfVAAA0AABeAKkLAKjVAAAMAACaAACMAACQAABWAACAALQNALPXAK8JAKtTAABiAK1LAKwBAAAOAKyDAAAEAK0VAAAaAAAUAK7VAK4BAAAOAK6DAAA0AABsAABeALGLALFTALABAAA2ALCDAAAEALEVAAAaAAB0AAAsALOVALNTALKBAAA2ALMDAAA0AAACAAAsAABeAAAoAAAGAVDBAPODAMhLALWNAAAEAL4PALZJAAACALpXALcZAACIALeTAAA2ALkbALhdAAA8ALjfAACMAACOALodALnfAAAIAACQAAAiAL3TALsZAABsALydALvfAAAIALxbAAA8AADmAL2fAL1bAACMAAAiAAAoAABiAL6JAAACAMOdAMFXAL-bAAA8AMEfAMBZAAAoAMDTAAA2AAAsAACAAMNZAMMTAMJfAACoAMLbAAA8AACAAABiAABWAMYXAMXfAMSTAAA2AMWZAMVbAACCAAAiAAAsAAAGAMgZAMffAMeTAMdbAACQAAAiAABiAAAGAABWAN1VAMkXAAA0ANOZAMnTAAAUAM7dAMyNAMrPAADaAMtJAAAOAMvbAAA8AMxfAABAAACAAM0fAABAAM6JAM3PAAB0AM5bAAA8AADYAABiANFNAM-PAADaANAJAAAOANEbANDfAACaAADGAAA4ANNJANIPAAB0ANMfANLbAACaAAA4AAAGAABiANQTAAAUANkdANbNANUJAAAOANaPANXfAAAGANZbAAA8AACQAAAsANjPANiJANffAAC-ANhbAAA8AACQAABiAABWAN0fANvPANqJANpbAACAAAA4ANuNANtbAADgAAA4AABiANzNANyJAAAOAAAsAABWAAAoAOdNAN4JAAAOAOMPAOLTAN8ZAAC2AOEfAN_dAAAGAOBXAAA2AODbAADgAABIAOGXAAA2AOKdAOJbAAA8AADWAAAoAAAMAOcTAOPXAAA2AObZAOWbAOTdAAA8AOVfAACQAAC6AOadAOZfAACoAACAAABIAABeAAAMAPNXAO2dAOrZAOifAAAoAOkTAAA2AOqJAOnPAAB8AOpbAAA8AADUAAAMAOtTAAA2AO1PAO0JAOxfAAC-AOzbAAA8AACQAAAMAABeAPCZAO5TAAA2APBJAO8PAAB8APAfAO_bAACCAABOAAAGAAAMAPMPAPFTAAA2APLJAPKfAPJbAACAAABOAABKAAAMAABeAAAaARGNAQfPAPwfAPTJAAAOAPdZAPWdAAAGAPYXAABWAPaTAAC2APcbAADgAAA4APfdAAAGAPnXAPiTAAA2APmLAPlVAAAaAABgAAB2APpbAADgAPvLAPuTAPtVAAC8AABgAAA4AAAqAQIZAPzXAABWAP1TAAC2AQBdAP4JAAAOAP-VAP7LAABeAP9bAAA8AACwAQAbAAA8AAD6AQHVAQEJAAAOAQGLAABeAAAmAAAkAQSXAQLTAAA2AQNJAAAOAQRLAQQVAAAaAABgAAB2AQedAQVbAAA8AQdVAQYJAAAOAQcLAQbTAAC8AACQAACwAABgAAAoAQhJAAAOARFLAQ0VAQlTAAC8AQzZAQoXAAAaAQudAQrbAAA8AQtfAABKAACAAQybAQxfAAD0AADGAAA4AAAsARETAQ3XAAA2ARDZAQ-fAQ7bAACQAQ9dAACoAADuARCbARBdAAA8AAAkAACAAABgAABaAAAKAS-XAR9dARkZARLfAAAoARZPAROJAAB8ARQTAAA2ARWLARTVAABeARVbAAA8AAD6ARYbAAA8AACwARbbAAA8ARjLARiJARfTAAA2ARhVAACkAAD6AACAAAAKARmTAAA2ARyJARtPARqfAAC-ARsbAAA8AACQARxLARwVAACkAABgAAAKAR8LAR7PAR6VAR3bAAA8AR5fAAC6AACQAABgAAAsAAB2AStfASQZASFPASCJAAB8ASEbAACCAAAiASHbAACCASPLASOJASLTAAA2ASNVAACkAAEMAAAiAAAKASkPASbJASaVASVLAACkASXTAAA2ASZbAACAAACmAABgAShLASgVASfbAAD8AAAiAABgASjTAAA2AAB2ASsLASnTAAA2ASrJASqVAACkAABgAAAsAAAKAS9LAS8PAS1JASyVAACkAS0ZAAB8AABgAS3TAAA2AS7VAS6ZAABeAACOAACEAAAGAAASAUEdATtPATMfATDJAAC-ATLTATGZAACoATKLATJVAADiAABgAAAeAABiATiZATXVATQLAABeATSbAAA8ATWJATVTAAAsAAESAACwATfJATelATbTAAAsATdbAAA8AAD6AACqAThbAAA8AACsATkbAAA8ATsLATrVATqJATpTAAAMAACQAADmAABgAAAeAUDZAT4fATxTAACoAT3VAT2JAT1LAAEKAAAKAABiAABGAUCVAT7bAAA8AUBLAUAJAT_TAAAMAADYAACAAAAKAABGAABWAU6fAUpPAUWJAUNZAUKTAAAsAUMbAACAAAA4AUVLAUUVAURTAAAMAUTbAACAAAA4AABgAAAeAUiLAUhTAUcZAUbbAACQAAAiAUgVAUfbAADUAAAiAABgAABiAUoZAUnTAUmbAACQAAAiAABiAAAeAU5ZAU4VAU3LAUyJAUvTAAAMAUxbAADWAAA4AU2TAU1bAACQAAAiAABiAAAKAABGAABWAVCLAVBPAVAZAU_VAABeAAAkAAAoAAAGAAASAalDAYsZAXBPAWAfAVRdAVKNAAAGAVMXAAAoAVOVAABAAVQLAAAIAAAaAVjNAVUXAABWAVWVAADaAVYLAAAEAVeJAVbTAAAsAVdbAACAAAA4AViTAVhbAACQAABIAAAMAV1XAVmLAACIAVuJAVpTAAAsAVrVAAA0AVtbAACAAABOAVwVAAA0AV0TAVzbAACQAAAiAAAMAV7bAV4JAACAAV6TAACQAABiAV_JAV-TAAAsAAA4AAAiAWYNAWDXAABWAWPdAWGVAADaAWObAWJLAAAEAWLJAAAiAWNTAABwAAAMAADMAWXTAWSVAADaAWULAAAEAWWJAAAsAAEGAACcAW2dAWlXAWkbAWdLAACIAWfVAAA0AWhJAABkAWjTAAA4AAAMAADMAWtVAWsbAWpJAADQAWrTAABEAABiAADMAW1LAW0bAWxJAAAyAWzTAAEEAABiAADMAAAaAXAJAW5TAAAsAW_XAW8LAACIAW-VAAA0AACKAACcAACSAX7fAXUdAXFXAAAoAXHVAABAAXTJAXOLAXLNAAAEAXNTAAEAAAA-AXSNAXRTAACOAAA6AAAaAAAWAXsNAXrJAXeXAXZLAAAEAXbTAABiAXdVAAA0AAA6AXgLAAAEAXmTAXjVAAB4AXlbAACQAAD2AXqVAXpbAADwAAA4AAA6AAAWAX6bAX3XAX2JAXxLAADkAXzTAACQAX1VAAA0AAA6AAAWAX5TAACQAAA-AADcAYTNAYSJAX_LAAAEAYJVAYCTAAB4AYEXAAA0AYIdAYHbAAAiAADMAACcAYRTAYMXAABiAYQbAYPdAAAiAAC6AADMAAA6AAAWAYrdAYgXAYfbAYYVAAA0AYeJAYbLAAAyAYdTAAA4AAA6AAAWAADMAYqTAYpbAYkVAABEAYoJAYnLAAAyAAAaAAAWAADMAAA-AAAGAZWXAZVTAYwVAAA0AZCLAYzJAAAwAZBPAY2NAAAEAY8bAY5dAAA4AY7fAACWAACSAZAdAY_fAAAIAADMAAAiAAAWAZUJAZFNAABiAZNdAZMPAZJbAAA4AZLfAADGAADMAABeAZTPAZSbAZRfAACAAABKAACgAABeAACUAABcAaEdAZvNAZmPAZbfAAAGAZlbAZeLAAAEAZgJAAAiAZkTAZjVAABEAACUAABcAADMAZuJAZpLAAAEAZtTAZsVAAB4AABeAABcAAAWAaDPAaCJAZ5fAZ0LAAAIAZ4TAZ3VAADEAAAaAABcAaBbAZ8LAAAyAaATAZ_VAABEAAAaAABcAADMAACYAABWAacNAabfAaSPAaRbAaQTAaLVAAECAaNLAAAEAaPJAACAAACUAABcAABYAaaJAaZTAaWLAAAEAaYVAAB4AABeAABcAAAWAAAoAakPAajfAaibAahJAACAAACYAABYAAAoAABWAdRLAb-VAbXZAaqPAABeAbAfAa_JAa2NAavdAABKAaxXAAAaAazTAAAMAa1bAADWAAA4Aa4bAADWAa-dAa7XAAAoAa9TAAAMAAA-AADcAAAWAbMNAbLJAbEXAAAaAbGTAAAMAbKdAbJbAAAiAADMAACcAAAWAbWdAbVJAbQTAAAMAbUXAbTbAABIAADMAAA-AAAWAAAGAb9TAbqXAbbJAAAMAbdNAAAaAbpPAbkbAbhdAAA4AbjfAADUAACSAbodAbnfAAC6AADMAAAiAAAWAbsJAAAMAb8NAb1dAb0PAbxfAAAGAbzbAABOAADMAAAWAb7fAb6PAb5bAADUAABYAAAWAAAoAACYAABcAdQZAcnXAcmTAcTfAcEdAAAoAcMPAcHNAABWAcJJAAAsAcLbAACQAAAiAcSJAcPNAABiAcRbAACQAADcAAAWAcdPAcWNAABWAcYJAAAsAccdAcbbAAA4AADMAACSAclJAcgNAABiAckdAcjbAAA4AADMAAAGAAAWAAAUAdPTAc8fAczPAcsJAAAsAcyNAcvdAAAGAcxbAACQAABSAADKAc7NAc6JAc3bAACQAc5dAACOAABSAAAWAABGAdGPAdFdAdAJAAAsAdENAdDbAABwAADMAADKAAAkAdONAdNJAdMbAdLdAAAiAAAkAADMAAAWAABGAAAUAABgAejPAd8NAd7JAdofAdfZAdYXAABWAdadAAAGAdcTAAAsAdebAACAAAA4AdhdAAAGAdnTAdkXAABiAdmbAACAAABYAABcAdyZAdrXAABWAdtTAAAsAdxdAdwbAAAiAADMAACcAd6bAd1dAAAiAd5XAd4TAABiAABcAAAoAADMAAACAeiJAeRfAeIZAeBTAAAsAeHXAeEdAAAoAeGbAACAAAAgAADCAeQXAePTAeMdAADGAeObAACAAAAgAABcAAAeAehdAeaZAeVTAAAsAeZXAeYbAABkAADMAADCAegXAefTAeebAAA4AADMAABcAAAeAAASAAACAAAKAx4HAoHBAimDAf7LAeqPAAAKAfSNAetJAAACAe_fAewdAAASAe4ZAezXAAAeAe1TAABcAe3bAADMAAA4Ae-TAe7XAADCAe9bAADMAABkAAAsAfJZAfCXAAAeAfETAABcAfIdAfHbAAAgAACAAADGAfRTAfMXAADCAfQdAfPbAAAgAACAAAAoAAAsAfUJAAACAfofAffZAfYbAADMAfedAfbXAAAoAfdTAABcAABiAAAiAfnXAfmTAfjdAACcAflbAADMAAAiAAAsAABWAfyZAfxdAfsTAABcAfwXAfvbAABYAACAAABiAAAGAf6XAf5dAf4TAf3bAAA4AACAAAAsAAAGAABWAhPVAf-ZAABgAgoXAgBTAAAUAgVfAgMPAgFNAABGAgHJAAAWAgJbAADMAgLdAAAkAAAiAgOdAAAkAgUJAgRNAADKAgTbAADMAABwAAAsAgfPAgYNAABGAgaJAAAWAgebAgddAABSAACOAACQAgnJAgiNAADKAgmdAglbAABSAACQAAAGAAAsAgqTAAAUAg-fAg1PAguJAAAWAg0NAgxdAAAGAgzbAADMAAA4AABiAg9NAg8JAg5dAACSAg7bAADMAAA4AAAsAABWAhOdAhHPAhCJAAAWAhGNAhFbAADcAACQAABiAhNNAhMJAhLbAAAiAACQAAAsAABWAAAoAh3ZAhSTAABcAhmXAhlJAhWNAACYAhedAhZfAAAoAhbPAAAWAhdbAABYAADUAhgPAAAWAhkfAhjbAADMAABOAAAGAAAMAh2JAh1NAhqPAAAWAhwbAhtdAAAiAhvfAADMAAC6Ah0dAhzfAACSAADUAAA4AAAaAAAMAilPAiQfAiFNAh8dAAAGAh-JAAAWAiETAiBXAAA-AiDbAADMAABIAAAMAiHJAAAWAiPXAiOTAiLdAACcAiNbAADMAAAiAAAMAAAaAiSJAAAWAicNAibbAiWdAADcAiaXAiZTAAA-AAAMAAAoAADWAikdAijXAiiTAihbAAA4AADWAAAMAAAaAABKAABeAkgZAj3XAjKdAizNAisPAABWAiufAAAoAiwbAABYAiyJAACYAACAAi1fAAAoAi_PAi4JAAAWAi6TAABcAi-LAi9VAABeAAB4AAAEAjBbAABYAjDTAABcAjJVAjILAjHJAACUAACAAAAEAAECAjgNAjNPAABWAjPJAACYAjZfAjSbAADMAjYLAjVTAABcAjXVAAAaAABEAAAyAjfLAjcTAABcAjeVAAAaAADEAAAIAjqPAjjJAAAWAjpLAjmTAABcAjoVAABeAAB4AAAEAj2fAjtbAADMAj1LAj0JAjxTAABcAjzVAACUAABEAAAiAAAEAAAGAj5TAABcAkfVAkOLAj9JAACUAkNNAkGdAkBPAABeAkDbAACgAkFfAABKAACAAkIPAABeAkMbAkLfAADMAADGAAA4AABiAkeJAkRPAAAWAkdNAkYbAkVdAAAiAkXfAADMAAAIAkcdAkbfAACSAACWAAA4AAAEAAAwAAA0AmMPAlTfAk8NAkldAAAGAkxXAkoTAAA-AkqbAADMAkwVAktJAAAWAkvLAAAaAAAyAABEAkzbAADMAk7VAk2JAAAWAk6LAk5TAAA6AAA4AAAyAAA0Ak-JAAAWAlSLAlJVAlCTAAA6AlIXAlFbAADMAlHdAAC6AAAiAABiAlRTAlQXAlNdAACcAlPbAADMAAAiAAA0AAB4AAAEAl7dAlkNAlXbAADcAlbXAlaTAAA-AACQAldJAAAWAljLAliTAlhVAAA6AAA0AACQAADkAlmJAAAWAl0XAlzLAluTAlrVAAA6AltbAAA4AADwAlyVAlxbAAD2AACQAAB4AAAEAl6LAl5TAl4VAAA6AAA0AABiAAAEAmLXAmKVAl_JAAAWAmFLAmCNAAAaAmETAAA6AACOAmJNAmITAAA-AAEAAAAEAABAAAAoAnOfAm3NAmadAmRJAACSAmZTAmUXAACcAmYLAmXVAACKAAA0AACIAAAsAmsXAmlVAmeLAAAaAmgbAADMAmkJAmjTAABiAAEEAAAyAmnbAADMAmrJAmqTAABiAABEAADQAmubAADMAm2LAm1VAm0JAmzTAAAMAAA4AABkAAA0AACIAnNXAnCdAm7TAACcAnBVAnALAm_JAAEGAAAsAAAEAADaAnMVAnFbAADMAnLLAnKJAnJTAAAMAABwAAAiAAAEAADaAABWAn-dAntNAncXAnXbAnUJAAAiAnWTAAA4AAAsAnbJAnaTAABiAACQAACAAnsLAnlJAnkVAnhTAAAMAnjbAAAiAACQAAA0AnrTAnqVAnpbAABOAACAAAA0AAAsAACIAn9XAn8VAn7LAn2JAnzTAAAMAn1bAABIAACQAn6TAn5bAAA4AACAAAAsAAAEAADaAABWAoGNAoFXAoEVAoDLAAAaAAAIAABAAAAoAAAGAt9DAsGNAqPXApKdAoVfAoOLAAASAoQPAAAGAoSZAAAoAoUVAAAkAABeAonPAoYZAABWAoaVAABGAocLAAAKAoiJAofTAABiAohbAAAiAACQAomTAolbAAA4AADWAAAMAo7JAowLAorZAAAeAotTAABiAovbAAAiAACQAoyTAABiAo4ZAo1VAABgAo3bAAAiAADUAo6bAAAiAACQApFZAo-LAAAeApAVAABgApETApDbAAA4AACAAAAMApJTApIbAAA4AACAAAAsApiPApNZAABWApZfApQVAABGApYbApTLAAAKApVJAACAApXTAADYAAAMAAA8AphTApcVAABGApeJAABiApgLAAAKAAEKAACoAqEfApvZApubApnLAAAeAppVAABgAprJAADmAptTAACQAAAMAAA8Ap7VAp0JApzbAACsAAA8Ap2lAACqAp6TAp5bAAD6AAA8AAAsAqDLAqCbAp_JAACwAqBTAAESAAAsAAA8AABeAqOJAqHTAABiAqNZAqKLAAAeAqMVAABgAADiAACoAAC-ArRdAqifAqTLAAASAqVPAAAGAqdJAqcTAqZVAACEAqbZAACOAABeAAA2AqhVAqgZAABgAAB8AACkArAZAqtPAqmLAAAKAqsTAqpJAAAsAqrVAABgAACkAAA2Aq3JAqyLAqxTAAB2AAA2Aq0VAABgAq2bAAAiAAD8Aq5VAABgAq_LAq-TAq9bAACmAACAAAA2AACkArMPArLbArELAAAKArGJAAAiArKTArJVAAEMAACkAAA2AACCArQJArPbAAAiAACCAAB8ArrZArqTArfJArWLAAB2ArYPAAAsAraVAABgArebArdfAACQAAC6AAA8ArlPAriLAAAKArkVAABgAACkArpfArobAACQAAA8AAC-AAA2AsFfAr4PAr3bArwLAAAKAryJAACAAr2TAr1VAAD6AACkAAA2AAA8AsEJAsDTAr-LAr9bAACwAAA8AsCVAsBbAAD6AAA8AABeAAA2AAB8AAAoAsuPAstJAsKLAAAKAscVAsNTAABaAsbXAsQZAABgAsWfAsTbAACAAsVdAAAkAAA8AsabAsZdAADuAACoAACQAAA2AssTAsfZAAAsAsrXAsmdAsjbAAA4AslfAADGAAD0AsqbAspfAACAAABKAAA8AAAaAAC8AAAOAtefAtHZAs-XAszdAAAoAs9bAs2VAABgAs8JAs5LAACwAs7TAACQAAC8AAAOAAA8AtGTAtFJAtCLAAB2AtEVAABgAAAaAAAOAAA2AtdXAtcTAtRdAtMVAAAkAtQJAtPLAAAmAABeAAAOAtbJAtWVAtVbAAD6AAA8AtaLAtZbAACwAAA8AABeAAAOAAC2AABWAt8JAtzZAtydAtrXAtqbAtlLAAAqAtnTAAA4AtpVAABgAAC8AADgAtxTAtuLAAB2AtwVAABgAAAaAAA2AAAGAt7dAt6XAt5TAt4bAAA4AADgAAC2AABWAAAGAAAOAwrLAvYVAuxNAuCXAAAaAuadAuPZAuGPAABeAuOTAuJJAAAMAuLfAABKAuNbAABOAACAAAA2AuZTAuSJAAAMAuYPAuVfAAAGAuXbAABOAACCAAB8AAA2AumZAulTAuePAABeAugJAAAMAukfAujbAACQAAA8AAC-AAA2AuwfAuvTAuqJAAAMAuuPAutbAADUAAA8AAB8AAA2AAAoAvXJAvEPAu1TAAAMAvDXAu4ZAABeAu-bAu7dAABIAu9fAACAAACoAvCdAvBfAAC6AACQAAA8AAA2AvGTAAAMAvWZAvPfAvOXAvLdAAAoAvNbAADWAAA8AAA2AvVdAvUXAvTbAABIAADgAAA2AAAGAAC2AAAOAwqXAwBZAwATAvtdAvefAAAoAvkPAvhNAABWAvjJAAAsAAAOAvqJAvnNAABiAvpbAAA4AADgAvsbAAA4AACAAv3NAvwPAABWAvyJAABiAv2fAv1bAACQAAA8AAC-Av_JAv6PAAAsAv-fAv9bAACQAAA8AAAGAAAOAAAUAwpTAwWdAwNNAwGJAABiAwMPAwJfAAAGAwLbAAA4AACaAAB0AwVPAwUJAwRbAAA4AwTfAADGAACaAAAOAADaAwgNAwffAwaJAABiAwePAwdbAADYAAA8AAB0AABAAwoPAwnJAwmbAwlfAACAAABAAAA8AAAOAADaAAAUAAA0Ax3NAxWPAxVJAxCdAw5XAwyZAABWAw0fAAAGAw2TAABiAw4bAAAiAACQAw7fAAAGAxBTAw-ZAAAsAxAbAAAiAACCAAA2AxMXAxFZAABWAxHTAABiAxLfAxKbAACAAAA8AACoAxUbAxPfAACAAxTZAxSTAAAsAAA2AAAoAAA8AAACAx2JAxnXAxaTAABiAxmZAxhdAxefAAAoAxgbAAAiAACMAxlfAxkbAADmAAA8AAAIAABsAx1ZAx0TAxvbAxsdAAAiAxufAACQAAAIAxzdAxyfAACOAACMAAA8AAA2AACIAAACAAAEA4afA13PAz2ZAyldAx-NAAAGAyAXAAAoAyUJAyLLAyEVAABeAyGTAAAsAyKBAyJDAAACAAA0AAA2AyNTAAAsAyTBAySDAyRVAAB0AAAaAAAEAAA2AykTAydLAyYVAABeAycBAybDAABsAAA0AAAOAyjBAyiDAyhVAAAUAAAaAAAEAAAOAABiAzNbAyoJAACAAy6NAyrXAABWAytTAACQAy5BAy0DAyxLAACMAyzVAACaAAAMAy4LAy3VAABeAAA0AAAwAAA2AzELAy9TAACQAzDBAzADAACMAzCVAABeAAB4AAAOAzMDAzHTAACQAzLBAzKVAACaAAAMAAAOAAAEAzlNAzQXAABWAzkTAzbVAzaBAzVDAAAUAzXJAAAsAzZLAABeAAAyAAA8AzjBAziDAzfJAAAsAzhLAABsAABIAAA0AAA8AAA4Az1JAzoTAAAsAz0BAzvDAzsLAAACAzuVAAB0AABOAzzLAzyVAABeAABEAAAEAAA8AAAiA0mNAz5dAAAGA0lXA0QTAz9bAADYA0HVA0GBA0BDAAAUA0DJAABiA0FLAAAaAAAyAAA8A0PDA0OBA0LJAABiA0NLAADCAADsAAA8AABgA0kbA0bVA0aBA0VDAAD-A0XJAACAA0ZLAAAaAAB2AABcA0jDA0iBA0fJAACAA0hLAACMAAAMAABcAABgAACeAABuA12XA1NdA08JA0zLA0sVAAC6A0uTAADGA0yBA0xDAAACAABgAABcA01TAADGA07VA06BA05DAADAAAAEAABcAABmA1MTA1FLA1AVAAC6A1EBA1DDAADIAABgAAAOA1LBA1KDA1JVAAAUAABmAAAEAAAOAABqA1lLA1aJA1RbAACAA1ZTA1UVAAAMA1YDA1XBAAACAAA8AABgAACeA1kTA1jbA1eVAADUA1iDA1hBAACMAAAOAABgAAAiAABqA11VA10DA1vBA1qTAAAUA1uJA1tbAACAAACeAABqA1zJA1ybAACAAAA8AAAOAAAEAABmAABuA3xZA3wNA2lXA18dAAAoA2SJA1_bAADmA2JLA2IBA2DDAAACA2FTAABiA2HVAAAaAABEAAA8A2LTAABiA2RVA2QDA2PBAADKAAA8AAAKAAEQA2kbA2jBA2cDA2XLAADyA2ZTAACQA2bVAACaAAAMA2iLA2fTAACQA2hVAAAaAABaAAAKAAAWAADqA3ZJA26dA2xLA2qVAABKA2sTAACOA2wBA2vDAAACAAA0AAA2A2zTAACOA25VA24DA23BAAEIAAA2AAAKAABQA3OVA3FTA2-LAAAMA3EDA3BBAAAUA3DbAACQAAA8AAAKA3NbA3ILAADWA3MDA3LBAACaAAA2AAAKAAA4A3YDA3XLA3SBAAACA3WTA3VbAACQAAA8AAA2AABQAAA0A3vTA3uBA3lDA3eVAAAUA3kLA3hdAADoA3jbAACQAADqAABQA3tLA3sVA3pdAABKA3rbAACQAADqAAA0AAAKAAAWAABUAAAuA4ZNA4YXA4FJA32TAABiA3-LA35VAAAaA39DA38BAAACAABcAABgA4EDA4DBA4CVAADKAABeAABcAAAKA4PLA4OBA4NTA4KDAADCA4MVAAAaAABgAAAsAAAWA4XDA4WBA4VTA4UVAAAUAABeAAAsAAAWAAAKAABuAAAuA9GdA7JNA5sXA5DbA4gJAAAiA4yPA4jZAABWA4lTAAA4A4xBA4sDA4pLAAAgA4rVAABSAAAMA4wLA4vVAAAaAABgAAB2AABcA5CBA47LA42TAAA4A44VAAAaA46DAAAgAABaA5BDA4-TAAA4A5AVAABSAAAMAAAKAAAWA5bPA5GZAABWA5aTA5RVA5QBA5LDAAAUA5NJAABiA5PLAAAaAACwAADMA5ZBA5YDA5VJAABiA5XLAADCAADWAABgAADMAACQA5rJA5eTAABiA5qBA5lVA5iLAAAaA5kDAADKAAAKA5pDA5oLAAACAADUAAD6AADMAACAA7IZA6dPA6GTA57VA5yLAABeA50bAABwA56BA53DAAAUA55JAAAsAACwAADMA59bAABwA6FDA6EBA6BJAAAsA6DLAABsAAC4AADMAAA0A6SVA6RbA6QBA6LDAAByA6NLAABeA6PJAAAiAAAwAAA2AADSA6cDA6bbA6aBA6XJAAAiA6ZLAAAgAAAMAAA2AADSAAA0A6zJA6gbAAAiA6qLA6pTA6kVAAAMA6oDA6nBAAACAADMAAA0AADSA6yDA6xBA6wTA6vVAAAUAABQAADSAADMAAAKA7HBA7ALA6_TA66VA65bAABOAACAA6-DA69bAAAgAACAAAA0AABUA7GDA7FTA7EVAAAUAABQAABUAAAKAAAWAABuA8fXA8ePA73ZA7iJA7PbAABkA7ZLA7YBA7TDAAACA7VTAAAsA7XVAABeAAD6AADMA7hDA7gBA7dTAAAsA7fVAAB0AADOAADMAAAEA72bA7tLA7sBA7nDAABoA7pTAAA4A7rVAABeAAB4AAAOA71DA70BA7xTAAA4A7zVAABSAAAMAAAOAAAEAAC0A8LbA76TAAA4A8KJA8DLA8CBA7_DAAACA8BVAABIAABgAABcA8JDA8IBA8HVAABSAABmAABcAAAEAABqA8dJA8cBA8VDA8QLAAACA8UTA8TVAAAUAABmAACQA8bLA8aTA8ZVAAAMAABgAACQAAAEAADMAAC0AAAuA9FPA9EZA8xJA8kTAAAsA8sDA8rBA8oLAAACA8qVAAB0AAAaAAA2A8wLA8vVAABeAAA0AAAEA87LA86TA85BA82DAABsA84VAABeAAA0AAAOAABiA9DDA9CTA9BBA9AVAAAUAAAaAAAOAABiAAAEAABuAAAuAAAA"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0250


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0250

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0250


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0250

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0250


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0250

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0250


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0250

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0250


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0250

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0250
