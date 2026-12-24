module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0251

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1280, 960, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 552, 560, 1025, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [68], [130], [136], [258], [132], [72]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294924, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540864, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49318, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540838, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨85, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨1539, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨3078, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨153, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2565, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨53765, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545285, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24581, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨41104, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543904, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299525, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4617, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨45568, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27696, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨24656, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨27802, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨1637, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨27136, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨54368, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨300128, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46181, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51856, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5228, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨297616, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5130, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨6156, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨40969, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨546816, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30729, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨545888, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2614, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨29801, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨540778, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24675, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨55296, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49258, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24630, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨295018, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6250, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨26118, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨50838, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49301, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789664, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1622, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨3125, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨3155, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨295104, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨29196, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨26208, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨29290, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨52371, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27651, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨52384, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42604, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43532, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨30864, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨41052, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42506, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41123, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46083, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29891, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨4700, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨30883, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2716, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨1690, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨47203, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54278, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24777, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨4666, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨44227, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24732, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨47109, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53840, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27817, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1705, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨52234, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46128, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51721, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300038, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨46166, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨301056, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47184, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54355, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6293, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨5267, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨2761, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨54325, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2659, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨545798, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29846, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨43626, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43712, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6233, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨49241, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5177, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41018, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29756, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨30778, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨42694, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42656, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41157, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3274, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨26314, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨47158, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786598, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6310, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨50793, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53814, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4771, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨43686, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51875, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3244, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨26284, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨50853, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44197, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50778, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5318, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨51770, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297994, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44122, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29350, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨44092, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29376, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨53859, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4805, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨52281, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Af6FALZHAFAfAAFdAAAAACLXAAuNAAJZAABOAALPAAB6AAfJAAWLAAPDAAAIAARTAABcAATBAAAWAAVVAAA8AAAYAAYTAABcAAaBAAAWAAeDAAdVAAAaAAB0AAD6AAtTAAmDAAjLAAAIAAlVAAAaAAB0AAoBAAAgAAsLAArVAAA8AADKAAAGAABAAAwZAABOABcPABFJAA0TAACgAA8LAA3DAAASAA5VAAEAAA7BAAAcAAAYAA-bAAAoABEVABBDAAAaABDBAAAcAABgAACCABRLABQbABJVAAEAABLDAAASABNBAABQABPTAACOAAAYAAA0ABbbABUTAACOABaVABXDAAAaABZBAABQAAAGAAAUAAA0AB0TABpVABgDAAAaABibAACOABkBAAAgABoJABnLAAAUAABgAAA0ABrbAACOABtBAAAgABzDAByLABxJAABYAAA0AAB0AACaACAVAB_bAB4DAAAaAB6BAABQAB-JAB9LAAEUAAD6AABAAAEWACKLACJbACEBAABQACIDACHJAADgAABAAAAYAAEWAAB0ADpNACOPAAB6AC6ZAChVACSLAABIACUDAABMACaBACXTAAAuACZbAABQAAA6ACgJACdTAACcACfbAACSAAA6AAAGACvTACkBAAAuACmJAACcACsLACpDAAAIACrbAAAwAACIACubAAAwAAAyAC5bACyJAACSAC4LAC1DAAAIAC3BAABQAAAYAAAUAAA6ADSJADHLAC-DAAAIADAbAACSADCBAAAWADGTADFVAAAUAACIAAA6ADJbAACSADRVADMBAAAWADQDADPTAAB2AAA6AACeAAB0ADeLADdbADWDAAAIADYBAABQADcTADbVAACMAADKAABAAACQADoVADnbADiBAABQADmDADlTAACUAABAAAAGAACQAAB0AEXbAEAZADtTAAAwAD3VADwDAABMAD2JADzBAABQAD1LAAC6AADQAABcAD_LAD-JAD7DAADgAD9BAABQAAAYAABcAAA8AEWPAEDJAAAoAENLAEGDAAASAEIBAABQAEMTAELVAADoAAB8AABcAEVVAEQBAABQAEUDAETTAACUAABcAAAGAAA8AAAeAE_TAEsZAEjVAEcDAABMAEeBAAAuAEiJAEhLAAAUAABgAAA0AElBAAAuAErLAEqDAEpJAACqAAA0AACIAAA8AE-PAE9JAE2LAExDAAASAEzBAAAcAE1VAAAUAACIAE8VAE5BAAAcAE7DAACiAABgAAA8AAA0AAAeAAA6AHcPAFpZAFENAAB6AFGXAABOAFYTAFJJAABAAFRLAFMDAAASAFOBAAAuAFQVAAB0AAB8AFTBAAAuAFXDAFWVAABMAAA8AAAGAFoJAFhLAFcDAAASAFeBAAAcAFgVAAB0AAAYAFnVAFkDAABMAFmBAAAcAADQAAA8AABcAFrNAAB6AGrXAGELAFvVAAEAAFxDAAASAF7BAF0TAAAgAF2JAAAcAF6bAF5dAAAmAACyAAAwAGDTAF-JAACgAGCbAGBdAAA6AADGAACYAAAYAGeVAGNTAGIDAAAaAGKBAAAgAGMJAACgAAAGAGdbAGWdAGRBAAAmAGTDAAAaAGVJAACuAAAGAGYDAAAaAGcBAGbJAAAcAACyAAEYAAAwAGqdAGlJAGiTAACgAGkbAACuAAAwAGpTAGobAAA6AAC6AAAUAAA-AHbdAHEJAG5LAGwDAAASAGybAACuAG0BAAAcAG4TAG3VAAAUAACYAAAwAG7bAACuAG9BAAAcAHDDAHCVAHBTAACiAAAwAAA8AACkAHQLAHPbAHIDAAASAHKBAAAmAHOTAHNVAAECAAB8AABcAADEAHaVAHZbAHUBAAAmAHYDAHXTAABsAABcAAAGAADEAAA8AABiAJYZAHfXAABOAIrNAH8JAHrLAHkVAABIAHmDAAAIAHoBAAAWAHqTAACcAAAYAHtTAACcAH3VAHwBAAAWAHyDAABMAH2bAH1dAAA0AAD-AACWAH7dAH6bAAA0AADoAACKAIULAIJTAIAVAABIAIIbAIDdAACAAIFBAAAuAIHDAAAIAACGAAAoAITdAIMDAAAIAIOVAABIAISBAIRbAAAmAAAoAAAYAABGAIgTAIXBAAAuAIfDAIaVAABMAIedAIdbAACAAAAoAACKAAAGAIqVAIjDAABMAIpBAIobAIndAAAmAABGAAAoAAAGAAAUAJXdAJCTAIvBAAAuAI5VAIyDAABMAI0bAACAAI4JAI3LAAAUAACWAAAoAI7bAACAAJBDAJALAI_JAACqAAAoAAA8AACsAJWJAJNVAJGDAABMAJMbAJJBAAAmAJLLAADiAADQAADYAJVLAJUbAJRBAAAmAJTDAABmAAAYAADYAAA8AABcAAAKAKqNAJ9XAJsJAJdTAABcAJlLAJgDAAAIAJiBAAAWAJkVAAA8AAAYAJnBAAAWAJrDAJqVAAAaAAB0AAD6AJ8TAJ1LAJwDAAAIAJyBAAAgAJ0VAAA8AADKAJ7VAJ4BAAAgAJ6DAAAaAAAGAAB0AABAAKpdAKUJAKBbAAA0AKLLAKEDAAAIAKGBAAAWAKKTAKJVAAAUAACYAAAwAKTVAKOBAAAWAKSDAKRTAAB2AAAwAACWAAB0AKoTAKfLAKYDAAAIAKebAKbBAAAmAKdVAACCAADKAAAoAKnVAKmbAKjBAAAmAKlDAABsAAAGAAAoAAB0AABAAABiALYXALXdALCbAKvTAAA6AK5VAKyBAAAmAK0DAAAaAK4JAK3LAAAyAAD6AABAALBLAK8BAAAmALADAK_JAABmAABAAAAYAAB0ALWTALNVALGBAAAgALIDAAAaALMJALLLAAAUAACWAAAoALVLALQBAAAgALUDALTJAABYAAAoAACYAAB0AAAwAAAKAAAeAV9BAQMDANPLAL6VALfXAAAaALnZALiTAAAYALkNAAAIALmJAAAGAABcALpNAAAIALzdALyPALtfAAAOALvJAAAGALxTAAAYAABcAAAeAL5PAL2JAAAGAL4TAAAYAABcAAAeAL8NAAAIAMmPAMRdAMAfAAAOAMIZAMDXAAD0AMFTAAD6AMHJAAAGAABcAMKbAAAmAMMJAAAGAMQXAMPTAAAgAAAwAADEAMTJAAAGAMdXAMWZAAD0AMYTAAAgAMcbAMbfAACWAACyAAA0AMlTAMgZAAD6AMkfAMjbAACWAAA0AABiAABcAM8dAMpJAAAGAMzXAMsTAAAgAMyZAMvfAABiAMxbAAAmAAAoAABAAM7TAM6ZAM3fAAAiAM5bAAAmAAAoAAAeAABcAM-JAAAGANOfANHXANCTAAAgANGZANFbAACwAAA0AABAANNZANMTANLbAAAwAAA0AABcAAAeAAAKAOvVAOGZANndANUfAACmANWTAAAYANYXAAAaANgNANbPAAEKANdJAAAWANfbAAAmAAAoANmJANjPAADKANlbAAAmAADYAABcAN1NANqXAAAaANsTAAAYANuPAAEKANwJAAAWAN0fANzbAACYAAA6AABGAN9fAN4TAAAYAN6XAAAaAN8bAACYAAA6AOFPAOAJAADKAOCTAAAYAOEXAAAaAABcAAAKAOIXAAAaAOKTAAAYAOedAOVNAOOJAAAWAOUPAORfAAAKAOTbAAAmAAAwAABAAOdPAOcJAOZfAABwAObbAAAmAAAwAABcAAAeAOufAOnNAOiJAAAWAOmPAOlbAADqAAA6AABAAOtPAOsJAOrbAAAoAAA6AABcAAAeAABiAPbXAPGZAOzTAAAgAPFJAO2PAADIAO-fAO5dAABiAO7NAAAWAO9bAACwAACCAPANAAAWAPEdAPDbAAAmAADoAAAKAAAUAPITAAAgAPaJAPLNAAAWAPTdAPSPAPPfAABwAPRbAAAmAAAwAAB0APZPAPYfAPXbAAAoAACCAAA-AAB0AAAUAQLNAP0dAPpPAPgfAAAKAPiJAAAWAPoTAPlZAAEaAPnbAAAmAAC6AAAUAPrJAAAWAPzTAPyZAPvfAAAiAPxbAAAmAAAoAAB0AAAUAQAPAP3JAAAWAP_bAP6fAADqAP-ZAP9TAAEaAAAUAABiAAAyAQCJAAAWAQKZAQJTAQIfAQHbAAAwAAAyAACKAAAUAAB0AAA8ASINARdPAQwfAQZZAQSdAAAKAQUXAAAeAQWTAAEaAQYbAADqAAA6AQbdAAAKAQlXAQeTAAAgAQgJAAAWAQkLAQjVAAA8AABMAACqAQnbAADqAQpJAAAWAQvLAQuTAQtVAAA4AABMAAA6AADkARGZAQzXAAAeAQ1TAAEaAQ_dAQ4bAAAmAQ-VAQ7LAAB0AQ9JAAAWAADgAACUARFVARCJAAAWARELAAB0AAEMAAC4ARQXARJTAAAgARPVARMLAAA8AROJAAAWAACqAABMARcdARTbAAAmARbVARWJAAAWARaLARZTAAA4AAAwAADgAABMAABiARfJAAAWARzTARyLARjVAAA4ARlXAAAgARxZARsfARpdAAAiARrbAAAwAAA2ARwdARvbAAAmAAAoAAC4AABMAAASASHVASGLASFZAR-fAR5XAAA8AR7dAAA-AR9bAABEAAA6ASAXAAA8ASEdASDbAAAmAAAoAABGAABAAAASAACiAT8XAS9dASmZASNfAABiASbPASQTAAAgASSJAADIASYLASVVAAB0ASXbAAAmAACUASabAAAmAADgASdTAAAgASlLASgbAAAmASkJASjVAAB4AACUAAAoAAASASoTAAAgAS8VASzLASwPAStbAAAmASvfAACKAAAwASyJAAB4AABAAS7JAS6PAS3fAABwAS5bAAAmAAAwAAASAACqAABMATnLATWPATFJATCVAAB4ATEZAADIAABMATHTAAAgATPVATKZAAB0ATObATNfAAEGAACyAAA0ATVfATUZATTbAACwAAA0AABMAAEIATmfATZTAAAgAThZATcbAACwATgJATfVAAB4AADuAAA0ATlJATkVAAB4AABMAABAAAAKAT7fATyZATrTAAAgATxPATuJAADIATwbAACwAAA0AAASAT0TAAAgAT6PAT5JAT4bAAAoAACEAACqAAASAABkAVCdAUrZAUKfAUBTAAAiAUJJAUEPAABwAUILAUHVAADOAADsAAASAABcAUgPAUXLAUOVAAB0AUUTAURJAABAAUTbAAAmAAEQAUWbAAAmAACUAUdTAUaJAABAAUcbAAAmAADgAUfbAAAmAADWAUqVAUjbAAAmAUpTAUoLAUnJAAAUAAAoAAASAADYAADsAVBPAU2fAUvJAABwAU1LAU0TAUzVAAEEAABMAABcAABqAVALAU5bAAAmAU_VAU-JAU9TAAAUAAAwAADEAABMAABqAAAeAV0fAVhZAVQPAVLTAVIJAABAAVKbAAAwAAA0AVPJAVObAAAoAAA6AABcAVgVAVZTAVYLAVVJAAAUAVXbAAAwAAA0AAASAVfJAVeLAVdbAAC6AAA6AAASAABcAADsAVzLAVyPAVrJAVqVAVnTAAAUAVpbAAAoAAA6AABMAVxTAVwVAVvbAADoAAA0AABMAABcAAAeAABqAV8LAV7PAV6ZAV5VAAB0AAC4AABiAAAKAABkAbvDAZ0PAYBZAW6fAWLdAWEVAACmAWGXAABiAWINAAAKAWKLAAAOAAA8AWfXAWONAAAeAWQLAAD0AWYJAWTTAABAAWVVAAAaAWXbAAAoAACCAWaVAAAaAWeTAWdbAAAwAAA0AAAUAWvNAWiVAAEKAWkLAAAIAWqJAWnTAABAAWpbAAAoAAA6AWuTAWtbAAAwAAAyAAAUAW1bAWyJAAAoAW0TAAAwAABcAW5JAW4TAABAAAA6AAA0AXOLAW9XAAD0AXHdAXANAAAIAXGbAXDJAABmAXFTAAESAABcAABQAXJNAAAIAXNJAXMTAABAAAC8AADcAXiVAXRNAAEKAXbdAXabAXVXAAAaAXXJAADUAXZTAABsAABcAABQAXhJAXeTAABAAXgXAAAaAAC8AADcAXyNAXlXAAAeAXtdAXsbAXpJAAA0AXrTAAEWAAAUAABQAXxJAXwTAABAAAC8AAEcAX8dAX7XAX6bAX3JAACQAX5TAAA6AAAUAABQAAA8AYAJAX_TAABAAAD2AADcAY9fAYUdAYFLAAAOAYHNAAAKAYPJAYOTAYLXAABGAYNVAABuAAA8AAAuAYTVAYSXAAAaAADaAADeAYsXAYrTAYeNAYZLAAAIAYbJAABcAYdVAAAaAADeAYkLAYhJAABYAYjbAAD8AAA0AYmVAAAaAYqJAYpbAAAoAABaAADeAAAuAY4NAY3bAY2TAYxVAADmAYzLAAAIAY1JAAAoAADeAAAuAABUAY8bAY7JAAAoAADaAABUAZZXAZMLAZLTAZCVAAAaAZEJAABYAZGNAAAIAZKdAZJbAAA6AABQAADcAAAuAZOVAAAaAZYTAZTNAZSJAABcAADeAZXdAZWbAAA6AABQAAA-AAAuAZzdAZmNAZlbAZeLAAAIAZgJAAA0AZkTAZjVAABsAADeAAAuAABQAZyJAZrLAZqbAABmAABQAZxTAZwVAZvbAABsAABQAAA8AAAuAADaAABiAagNAafJAZ4LAAAIAaMVAZ7TAAB2AaLZAaEfAZ_XAAAaAaBdAACmAaDbAADAAAA6AaGXAAAaAaKdAaJbAAA0AABQAAC8AAAuAaeTAaPXAABcAaXdAaWZAaTbAAA0AaVfAACyAABQAAB0AadZAacbAabfAAAwAACKAAC0AAB0AAC2AAAcAbOdAa5XAawZAalfAABiAavbAaoVAAAaAauJAarLAABmAatTAAA6AAC2AAAcAABQAa4TAazVAAAaAa3JAa2LAABYAAB0AAAcAAAuAbNZAbMTAbDfAa-VAACmAbCLAbBJAAD4AAAcAAA8AbLbAbGVAABsAbKLAbJJAABmAAAcAAA8AABQAADMAAAeAbmXAblfAbcZAbbbAbaJAbVLAADwAbXVAAAaAbZTAAAwAAC2AAAcAACoAbkTAbjJAbgLAABYAbiVAAAaAAB0AAAcAAAuAAAKAbufAbtZAbsbAbrTAAAwAADMAACoAAAeAAAKAehLAdMVAchPAb0ZAAB0AcKXAcJTAcAfAb5dAACKAb7JAAAUAb9NAAA8Ab_bAADoAAA0AcCNAAA8AcEJAAAUAcIdAcHbAAA6AABQAADcAAAuAcWfAcVTAcObAADoAcUdAcRNAAAKAcTJAAAUAADaAABUAAAuAcgdAcfTAcaJAAAUAceNAcdbAACCAABQAADaAAAuAABiAc3NAc2JAclTAAAUAc1ZAcufAcpXAAA8AcrdAAA-ActbAAC6AAA6AcwXAAA8Ac0dAczbAAA0AABQAAC8AAAuAAAcAdLJAc6TAAAUAdKXAdDdAdCZAc_fAABiAdBbAAAyAABQAAAuAdJfAdIZAdHbAAC6AACoAAAuAAAKAADMAAAcAegZAd3XAd2TAdjfAdaPAdTNAAAeAdVJAABAAdXdAABiAdZbAAAwAAA0AdcdAABiAdiJAdfNAABcAdhbAAAwAACoAAAcAdtPAdmNAAAeAdoJAABAAdsdAdrbAAA6AABQAADcAd1JAdwNAABcAd0dAdzbAAA6AABQAAAKAAAcAAAYAefTAeMfAeDPAd8JAABAAeCNAd_dAAAKAeBbAAAwAACIAAB8AeLNAeKJAeHbAAAwAeJdAACyAACIAAAcAADsAeWPAeVdAeQJAABAAeUNAeTbAAEWAABQAAB8AAC4AeeNAedJAecbAebdAAA0AAC4AABQAAAcAADsAAAYAABMAf5PAfMNAfLJAe4fAevZAeoXAAAeAeqdAAAKAesTAABAAeubAAAoAAA6AexdAAAKAe3TAe0XAABcAe2bAAAoAABUAAAuAfCZAe7XAAAeAe9TAABAAfBdAfAbAAA0AABQAAC8AfKbAfFdAAA0AfJXAfITAABcAAAuAABiAABQAAAGAfkfAfZZAfYJAfRTAABAAfXXAfUdAABiAfWbAAAoAABgAADQAAAGAfjJAfiXAfhTAfedAABGAfgbAAAoAABgAAAuAABqAAAGAf4dAfvZAfuJAfpTAABAAftXAfsbAACQAABQAADQAAAGAf3XAf2VAf1TAf0bAAA6AABQAAAuAABMAABqAABkAAASA0cHAp5BAkIDAhXLAgAPAAASAguNAgXfAgEdAABkAgOZAgHXAABqAgJVAABMAgLTAAAuAgNbAABQAAA6AgQJAAAGAgWTAgTXAADQAgVbAABQAACQAABAAgjZAgaJAAAGAgcXAABqAgeTAAAuAgidAghbAABgAAAoAABGAglJAAAGAgtTAgoXAADQAgsdAgrbAABgAAAoAABiAABAAgwJAAAGAhEfAg7ZAg0bAABQAg6dAg3XAABiAg5TAAAuAABcAAA0AhDXAhCTAg_dAAC8AhBbAABQAAA0AABAAAAeAhOZAhNdAhITAAAuAhMXAhLbAABUAAAoAABcAAAKAhWXAhVdAhUTAhTbAAA6AAAoAABAAAAKAAAeAitVAhaZAABMAiEXAhdTAAAYAhxfAhoPAhhNAADsAhjJAAAcAhlbAABQAhndAAC4AAA0AhqdAAC4AhwJAhtNAAB8AhvbAABQAAEWAABAAh7PAh0NAADsAh2JAAAcAh6bAh5dAACIAACyAAAwAiDJAh-NAAB8AiCdAiBbAACIAAAwAAAKAABAAiGTAAAYAiafAiRPAiKJAAAcAiQNAiNdAAAKAiPbAABQAAA6AABcAiZNAiYJAiVdAADcAiXbAABQAAA6AABAAAAeAikPAijdAieJAAAcAiiNAihbAACoAAAwAABcAABiAisNAirJAiqdAipbAAA0AAAwAABiAABAAAAeAjZPAjENAixJAAAcAjDTAi0XAADMAi8dAi3fAAAKAi5ZAAAuAi7bAACoAAC6Ai-ZAAAuAjCfAjBbAABQAAAyAABiAAAUAjGJAAAcAjYTAjJZAAAuAjRfAjQXAjNdAAC8AjPbAABQAAA0AAA8AjXXAjWdAjVbAAA6AAC6AAA-AAA8AAAUAkHZAjyXAjnfAjedAABiAjgTAAAuAjmJAjjNAADaAjlbAABQAACCAAAUAjpTAAAuAjxbAjsdAABUAjwNAjvJAADaAAAUAAAKAADoAj0TAAAuAj-fAj9NAj8JAj5dAADcAj7bAABQAAA6AAAUAAA8AkGdAkFJAkENAkDbAAA0AADoAAA8AAAUAACKAAB0AmEPAlZNAksdAkVXAkOfAAAKAkQZAAAeAkSbAACoAkUTAADMAAAwAkXfAAAKAkhZAkaTAAAuAkcJAAAcAkgLAkfVAAB0AAAaAABYAkjbAACoAklJAAAcAkrLAkqVAkpTAAC2AAAwAAAaAADwAlCXAkvZAAAeAkxTAADMAk7fAk0bAABQAk6VAk3LAAA8Ak5JAAAcAABmAABsAlBVAk-LAAA8AlAJAAAcAAD4AACmAlMZAlFTAAAuAlLVAlIJAAAcAlKLAAB0AABYAAAaAlYfAlPbAABQAlXVAlSJAAAcAlWLAlVTAAC2AAA6AABmAAAaAABiAlbJAAAcAmDLAlwVAlfTAAC2AlvXAlodAljZAAB0AllbAAC0AlnfAACKAAAwAlqZAAB0AlubAltfAABQAACyAAA0AABcAmCTAlzZAAAuAl7fAl6XAl3dAAC8Al5bAABQAAA0AAAaAmBXAmAdAl_bAAA6AADAAACmAAAaAAB2AAAIAn4ZAm9fAmiXAmJdAABiAmXNAmMJAADaAmULAmPTAAAuAmRVAAA8AmTbAABQAABsAmWbAABQAABmAmZbAABQAmhLAmgJAmdTAAAuAmfVAADeAABsAAA0AAAIAmwLAmvVAmmTAAAuAmsNAmpdAAA-AmrbAABQAAA6AmuJAADeAABcAAAaAmyTAAAuAm8VAm7JAm6NAm3dAADcAm5bAABQAAA6AAAIAABYAAAaAnndAnQXAnFNAnCbAABUAnEJAADaAAAoAnHbAABUAnJTAAAuAnPVAnOLAnNJAADeAAAoAAAIAADmAnSTAAAuAngNAnbLAnaVAnXJAADeAnZbAABaAAAoAAAaAnfJAnebAAA0AAD8AABYAnmLAnlJAnkVAADeAAAaAABcAAAIAn3LAn2NAnvJAnsVAADeAnuXAADaAAAaAnxTAAAuAn1XAn0VAAA8AABuAABGAAAKAAAOApAfAotLAoaVAoLNAoCdAn_JAADcAoBTAAD2AABAAoEXAAA8AoGbAABQAoKJAoJTAAAUAAA6AACQAoZXAoSdAoPJAAEcAoRTAAC8AABAAoUbAABQAoYJAoXTAAAUAAEWAAA0AAAeAosNAojdAoeJAADcAoiTAohXAAC8AAAaAABAAolbAABQAorXAoqJAopTAABcAABsAADUAAAaAAEKAo_XAo2dAo1NAoyJAADcAo0TAAC8AABAAAAIAo-NAo5bAABQAo9JAo8TAABcAAESAABmAAAIAAD0ApwdApdXApONApJbApGJAAA0ApITAAA6AABAApNJApMTAABcAAAwAAAoApcVApbLApWJApTTAAAUApVbAAAyAAAwApaTApZbAAA6AAAoAABAAAAIAAEKApvNApuLApnJApmVApjTAAAUAplbAAA0AAAwAAAaAptTApsVAprbAACCAAAoAAAaAABAAAD0AAAeAp4VAp3XAp2NAp1LAAA8AAAOAAAKAABiAACmAvrDAtwNAr9XAq4dAqHfAqALAABkAqCPAAAKAqEZAABiAqGVAAC4AAB0AqbZAqKLAABqAqMPAAAeAqUJAqPTAABcAqRVAABMAqTbAAA0AADoAqWVAABMAqaTAqZbAAA6AAAoAAAUAqtPAqeVAADsAqmTAqhJAABcAqjLAAASAqlbAAA6AAC6AqoLAAASAqsJAqrbAAA0AAAwAAAUAqzTAqwJAABcAqybAAA6AAAoAq3JAq2bAAA0AAAwAABAArQZAq7PAAAeArHfAq-LAABqArGbArBVAABMArDJAADEArFTAAAwAAAUAAAmArPJArKLAABqArMTAABcArOVAABMAAEEAABwAryfArdPArUVAADsArcbArXTAADYArZLAAASArbJAAAoAAAUAAAmArnLAriTArhbAADWAAAmArmJArlbAADgAAAmAABAArxVArsTArrbAACUAAAmArwJArvbAAEQAAAmAABAAAB0Ar8TAr1JAABcAr7PAr4LAAASAr6VAADsAADOAABwAAAiAs9dAsULAsBfAABkAsLZAsKTAsFPAAASAsHJAACqAsJbAACEAAAoAAAgAsTTAsOPAAASAsSJAsRbAAA0AACwAADIAAAgAsmPAsXfAAAKAslTAseZAsbJAABAAsdVAABMAAB4AskbAshJAAA0AsjVAADuAAB4AACwAAAgAs4JAs3TAswVAsrfAAEIAstZAABMAsvbAAA0AACwAs2ZAszbAAA0As1fAACyAAEGAAB0AAAgAs8VAs7ZAABMAADIAAB4AtVZAtUTAtBVAABMAtLLAtEJAACqAtGPAAASAtKfAtJbAAAwAAAmAABwAtPPAtOJAABAAAB4AtTbAtSfAAAwAACKAAAmAAAgAtvfAtiPAthTAtaLAAASAtgbAtdJAAAoAtfVAACUAAB4AAAmAAAgAtuTAttJAtoLAtnbAADgAAAmAtsVAtrbAACUAAAmAAB0AADIAAAgAABiAucPAubJAuITAt1VAACiAt3LAAASAt5ZAABAAuBfAuAXAt9dAABGAt_bAAAoAAAmAAA8AuHXAuGdAuFbAAA6AABEAAA-AAA8AuKLAAASAuaVAuZXAuOZAABMAuUfAuRdAAC4AuTbAAAoAAAmAuYdAuXbAAA2AAAwAAAiAAAgAAA4AAAWAvKfAu1ZAusXAuhdAABiAurbAukVAABMAuqJAunLAADgAupTAAAwAAA4AAAWAAAmAu0TAuvVAABMAuzLAuyJAACqAAAWAAA8AAAgAvJXAvITAu_dAu6VAAC4Au-JAu9LAAEMAAB0AAAWAvHbAvCVAACUAvGLAvFJAADgAAAWAAB0AAAmAAEaAAAeAviZAvhdAvYXAvXbAvWJAvRLAADkAvTTAAA6AvVVAABMAAA4AAAWAADqAvgTAvfJAvcLAACqAveVAABMAAA8AAAWAAAgAAAKAvqdAvpXAvoTAvnbAAA6AADqAAEaAAAeAAAKAypLAxKVAwfXAvwNAAA8AwIdAv9PAv8JAv1ZAAB0Av3TAAAUAv5fAACKAv7bAAAyAAAwAAAWAwHJAwAbAAAyAwGfAwDZAABiAwFTAAAUAAEaAADqAAAWAwUPAwTJAwMTAAAUAwOZAAB0AwSfAwRbAAAoAAAmAAAiAAAWAwefAwdJAwYTAAAUAwcZAwbbAAC6AAAmAAEaAAAWAAAKAw1ZAw0TAwjJAAAUAwzNAwsdAwnPAAB0AwpfAAA-AwrbAACCAAAoAwuPAAB0AwyfAwxbAAAwAAAmAABwAAAWAAAgAxJTAw4JAAAUAxIPAxBfAxANAw9dAAAKAw_bAADoAAAmAAAWAxHdAxGNAxFbAACCAACwAAAWAABiAADIAAAgAx0ZAxzXAxyTAxfdAxQfAABiAxYNAxTPAAAeAxVJAABcAxXbAAA6AAAoAxeJAxbPAABAAxdbAAA6AADqAAAWAxpNAxiPAAAeAxkJAABcAxofAxnbAAAwAAAmAABwAxxJAxsPAABAAxwfAxvbAAAwAAAmAAAKAAAWAAAYAAAaAyUdAyHNAyAfAx5PAAAKAx_JAx-TAx9XAABcAAAaAAAYAADKAyGTAyFXAyEbAAA6AACYAAAaAAAYAyTXAySTAyRPAyQJAyNfAABGAyPbAAA6AACYAAAWAAEKAAAYAAAaAyofAynTAymXAyfNAyaJAABcAyePAydbAADYAAAmAADKAylPAykJAyjbAAAoAAAmAAAWAAEKAAAaAAAYAACmAz_VAz-NAzVPAzAdAy_JAywfAAAKAy4XAyzZAAAeAy1TAABcAy3bAAA0AAAwAy-TAy7ZAABAAy9bAAA0AACwAAAgAAAGAzUJAzLXAzETAABcAzGZAAAeAzKfAzJbAAAoAAAmAAAiAzTTAzOZAABAAzSfAzRbAAAoAAAmAABiAAAgAAAGAzrdAzqJAzhXAzaTAABcAzgZAzdfAABiAzfbAAA0AACWAAD6AzpZAzoTAzlbAAA0AznfAACyAACWAAAgAAD0AAAGAz9fAz2ZAz1bAz0JAzxXAADEAzzTAAAwAAAgAAAGAAAmAz8XAz7TAz6JAABcAAAGAAD6AAD0AAAOAAAIA0bXA0UZA0TNA0KdA0FPAAAeA0JJA0ITAABcAAAYAAAGA0MPAAAeA0SfA0RJA0QTAABcAAAYAAAGAAAOAAAIA0aTA0ZNA0YJAABcAAAGAAAIAAAYAAAaA62fA4bPA2gZA1PNA0iXAAAeA0kdAAAKA06bA0nTAAAwA0xVA0qLAAB0A0wBA0tDAACYA0vJAAAoAABYAAAgA05BA04DA01JAAAoA03LAACWAAAUAAAaAAAgA1OTA1FVA0-LAAB0A1EBA1BDAAAYA1DJAABAAABmAAAmA1NBA1MDA1JJAABAA1LLAAD6AAAyAAAaAAAmAAA6A19XA1SdAABiA1oJA1VTAABAA1fLA1YVAAB0A1abAAAoA1eBA1dDAAAGAABsAAAmA1nDA1ibAAAoA1mBA1lVAADKAACCAAAmAAAIA18bA1zLA1sVAAB0A1yBA1vDAACWA1xTAAAwAAB2AAAWA17DA16BA13TAAAwA15VAACYAAAUAAAWAAAIAAA0A2PJA2ATAABAA2ILA2DVAAB0A2HBA2GDAAAGAAAaAAAgA2ODA2NBA2MVAADKAAA8AAAgAAAIA2fTA2YLA2XBA2UDAAD6A2WVAAB0AAAaAAAWA2eDA2dBA2cVAAAYAAA8AAAWAAAIAABcA4aXA3PNA2kdAAAKA26TA2nJAABcA2xVA2qLAAA8A2sbAADYA2wBA2vDAAAYAABmAAAmA25DA20bAADYA24BA23LAADQAADiAAAmAABMA3OBA3FVA3EbA2_DAACsA3BLAAA8A3DJAAAoAACqAACAA3NDA3MbA3JJAAAoA3LLAACWAAAUAACAAABMAAAuA3_JA3oLA3dTA3UVAAAUA3cDA3XBAAAGA3ZbAAAoA3bdAABGAAAmAABMA3nBA3gDAAAGA3mVA3jdAACKA3lbAAAoAACAAABMAAAuA30TA3rdAABGA3zDA3yVA3vBAAAYA3xbAAAoAAAmAABIAAAIA3-VA33bAAAoA39dA38BA37DAACGAAAIAAAuAACAAABIA4RLA4QTA4HVA4EdAACKA4GbAADoAAA0A4PBA4ODA4LbAACWA4NdAAD-AAA0AABMAAAWAACcA4ZVA4YDA4XBA4WTAAAYAACcAAAWAAAIAABIAABOA6PZA6ONA5PXA4gdAABiA44JA4tLA4kVAAA8A4mbAADEA4sBA4pDAAAGA4rTAABcAABsAAAmA4vbAADEA43DA42BA4zTAABcA41VAAB8AAECAAAmAAASA5ELA5DbA5CBA49DAACkA4_VAAA8A5BTAAAwAACiAAAcAACuA5ODA5NbA5MBA5JTAAAwA5LVAACYAAAUAAAcAACuAAASA53LA5eVA5TdAAA-A5ZJA5WTAAAUA5YbAAC6AAA6A5dTA5cbAAAwAACuAACgA5wTA5hbAAAwA5pdA5oDA5lBAAEYA5nJAACyAAAcAAAaA5vBA5uDA5tJAAAGAACuAAAaAAAmA52DA51BA50JAAAGAACgAAAgAAAaA6NVA6MDA6DBA58TAAAYA6CJA5_bAACYA6BdAADGAAA6AACgA6LTA6KJA6HbAAAwA6JdAACyAAAmAAAcAAAgAAASAAEAAAB6A61NA60XA6jTA6UJAABcA6cLA6XVAAA8A6bDA6aBAADQAAAcAABMA6iDA6hBA6gVAAAYAAB0AAAcAAASA6zJA6sLA6rBA6oDAAAGA6qVAAA8AABMAAAuA6yDA6xBA6wVAAB8AAB0AAAuAAASAABAAABOAAB6A_ydA9tXA8QNA7jbA68TAAA6A7QZA6_PAAAeA7BJAAA0A7JLA7EVAAA8A7IBA7HDAABgAACiAAAcA7PDA7OBA7NVAACIAAAUAAAcAAASA7aVA7ZBA7ULAAA8A7WDAACIA7YJAAA0AACqAAAuA7iDA7hBA7eJAAA0A7gLAABgAAAUAAAuAABMA77ZA7mPAAAeA76JA7xLA7qVAAA8A7wBA7tDAAAGA7vTAABcAACUAABQA75DA74BA71TAABcA73VAAB8AADoAABQAAASAAAoA8PTA8GVA7_LAAA8A8BJAABcA8FDA8EBAAAYAABQAADgA8ODA8JJAABcA8NBA8MLAADQAAC6AABQAABMAAAwA9sPA9BZA8qJA8fLA8WVAAB0A8YbAACQA8eBA8bDAAAGA8dTAABAAACUAABQA8hbAACQA8pDA8oBA8lTAABAA8nVAADKAACMAABQAAAIA82LA81bA8uVAAB0A80BA8xDAACeA8zTAAA6AAB2AAAWAACSA9ADA8_bA8-BA87TAAA6A89VAACIAAAUAAAWAACSAAAIA9bVA9OTA9FbAAA6A9NJA9ILAAAUA9MDA9LBAAAYAABQAAAIAACSA9aBA9ZJA9ULA9TbAAAyAAAwA9YDA9XbAACIAAAwAAAIAACcAAAuA9rLA9qDA9lBA9gJAAAGA9kTA9jbAAA6AACSAACcA9pTA9obAAA6AABQAAAuAABMAABIAAB6A_LNA_KZA-fPA-ITA99VA90LAAB0A92bAAEWA98BA95DAAAYA97JAABAAADgAABQA9_bAAEWA-HDA-GBA-DJAABAA-FLAAD6AAEUAABQAAAaA-UVA-TbA-SBA-NDAACaA-PLAAB0A-RJAAA0AABYAAAgAACOA-eDA-dbA-cBA-ZJAAA0A-bLAABgAAAUAAAgAACOAAAaA-3JA-sLA-jbAAA0A-rTA-mVAAAUA-qDA-pBAAAGAABQAAAaAACOA-ubAAA0A-2VA-1DA-0BA-zTAAAYAACOAABQAAASAAEAA_JTA_CLA_BbA-8VAACCA_ADA-_BAABgAAAcAAAaAAAoA_IDA_HVA_GBAAAYAAAcAAEAAAASAACgAABOA_xZA_wPA_dJA_QTAABAA_YDA_XBA_ULAAAGA_WVAADKAAA8AAAgA_cLA_bVAAB0AAAaAAAIA_nLA_mTA_lBA_iDAAD6A_kVAAB0AAAaAAAWAABcA_vDA_uTA_tBA_sVAAAYAAA8AAAWAABcAAAIAAB6AABOAAAA"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0251


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0251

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0251


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0251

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0251


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0251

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0251


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0251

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0251


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0251

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0251
