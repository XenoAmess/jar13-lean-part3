module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0249

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1280, 1984, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [68], [130], [136], [132], [72], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1064972, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨85, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49318, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065126, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨50853, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1066661, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1068192, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49241, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557068, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557222, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558757, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1574565, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1576096, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨563200, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572876, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2565, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨50778, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨1071104, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6310, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨153, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨3125, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨6293, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨558682, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5130, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065109, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24581, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1068042, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52234, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42506, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30864, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42604, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24656, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨3078, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨43532, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6156, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨40969, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3244, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨1069622, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24630, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨3274, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨1539, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨52384, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4700, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨4617, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52371, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51856, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41052, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27136, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨45568, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27696, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨27651, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨5228, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5267, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨41104, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26118, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨26208, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨53840, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47184, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1572970, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1574490, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47109, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41018, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49258, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572953, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨1690, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨1705, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4666, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨5177, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨46128, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24777, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨24675, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨26314, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨42656, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1574505, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨47158, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50793, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2614, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨29801, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨54368, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43686, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43712, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3155, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26284, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨29196, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨30883, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨41123, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1622, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨47203, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46083, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24732, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49301, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29290, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨44092, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2716, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨29376, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨29891, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨4771, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨53859, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54355, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2659, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨29756, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨51875, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44227, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨560138, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44122, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1637, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4805, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨5318, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨51770, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52281, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42694, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41157, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30778, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨30729, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53765, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54278, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6233, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨51721, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6250, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨44197, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573030, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46181, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27802, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨29350, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨27817, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨562182, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46166, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53814, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50838, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55296, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54325, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43626, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2761, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨1070086, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29846, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AfgFALdHAEwdAAFfAAAAACFPAAINAABcAA6XAALZAABaAAfVAAOLAABgAAQDAABWAAYBAATJAAA2AAVTAAAsAAXbAABCAAB4AAeJAAbTAADWAAdbAADOAAB4AAAEAAnJAAiBAAA2AAkTAADWAAmbAADOAAB4AAxTAAqbAAB2AAwLAAtDAACaAAvBAAAsAADMAACkAA5LAA0DAACaAA4BAA3bAABCAAB4AABoAAASABgJABNLAA-DAACaABABAAA2ABGZABDTAABOABFVAABEAABoABIbAADOABMTABLVAAASAADMAAB4ABPBAAA2ABXZABSTAABOABWDABVVAAA-AABUAADiABZbAADOABfDABeTABdVAACcAABUAAB4AADKAByLABjDAACaABxTABqZABnBAABuABpVAABEAAC-ABwbABtBAABCABvVAADAAAC-AACKAACMACETAB7ZAB2BAABuAB6DAB5VAAA-AABUAAAEACDbAB-BAABCACCDACBVAACEAABUAAAEAACKAACMADjZACIXAABaAC0NACdbACMTAADCACULACPDAAAGACRBAABCACTVAAB-AABoACWJAABSACcVACZDAAA-ACbBAABCAAAEAAASACzJACoLAChDAAAGACjBAAAIAClTAABsACnVAAB-AABoACqTAABsACyVACtpAAACACvBAAAIACxDAAA-AADGAACsAACCADMTAC3bAADCAC5pAAACADDVAC8BAABuAC-DAAA-ADCJADBLAAASAADGAACCADFBAABuADLDADKLADJJAACgAACCAABUAADoADibADZVADQpAAACADYJADTLAADkADVBAABCADXDAAA-AADiAACMADhLADcBAABCADgDADfJAABkAACMAABoAABUAAC8AENbAD2XADnTAAB2AD1JADqBAABCADwDADtLAABkADvVAABWAABEAD0LADzVAAB6AABoAADcAABOAEMNAD5JAABSAEDLAD8DAAAGAD-BAABCAECTAEBVAACGAACAAABOAELVAEGBAABCAEKDAEJTAACEAABOAAAEAABEAAAwAEvJAEuTAEfXAEYVAETDAABWAEVBAAAsAEXLAAASAADGAEaBAAAsAEeDAEdLAAC0AABEAADMAEtNAEiBAAAIAEoDAElLAAAGAEnVAADIAABEAEsLAErVAAASAADMAADGAAAwAAB4AACCAHYNAFXXAE0PAABcAE2ZAABaAFGJAE5TAACMAE7BAAAIAFBDAE-LAAAGAFAVAABWAABEAFFLAFEVAABUAABoAADcAFWTAFPLAFKDAAAGAFMBAAAsAFOVAABUAACAAFVVAFSDAABWAFUBAAAsAAAEAABEAABOAFZPAABcAGnZAF6VAFlTAFeJAABsAFgDAAA-AFiBAABuAFkLAAB-AAAEAFxfAFwbAFpDAAA-AFrBAABeAFtJAAB0AFvLAAB-AAAEAAB2AF5JAF0LAAB-AF2BAAAIAF4DAAA-AADmAAByAGYLAGDJAF-BAAAIAGADAAAGAGCTAABsAABoAGRfAGGDAAAGAGMBAGJTAABuAGLbAABeAAB2AGQTAGPbAAB4AAB8AABoAGTDAAAGAGXBAGWTAABuAAByAABwAGmfAGhJAGcBAAAIAGeTAABsAGgbAAB0AAB2AGlTAGkbAAB4AAB6AAASAABqAHXfAHAJAG1LAGsDAAAGAGuBAAAIAGwbAAB0AG0TAGzVAAASAAB8AAB2AG_VAG4BAAAIAG6bAAB0AG-DAG9TAADIAAB2AADEAABEAHMLAHLbAHKTAHFVAABQAHHDAAAGAHJBAABeAACAAABOAABMAHWVAHVbAHQBAABeAHUDAHTTAABKAABOAAAEAABMAABEAAEeAJYXAIhPAHcZAABaAH4LAHfVAABgAHhDAACaAHrBAHkJAAA2AHmTAAAsAHqfAHpbAABeAABSAACIAHzfAHyTAHvJAADWAHxbAABYAABSAABoAH3JAH2TAADWAABoAADgAIMJAH7TAADWAIFfAH-bAACCAIEVAIBDAABWAIDBAAA2AACoAACGAILVAIIBAAA2AIKDAABWAADeAAC4AIYfAIXbAIQTAABYAIWVAITDAABWAIVBAABeAAAEAAASAABSAIgVAIfTAIcBAAAsAIeDAABWAAAEAACIAAC4AJXfAIkZAABaAI-TAInbAABYAIxVAIqDAABWAIsBAAAsAIwJAIvLAAASAACoAABSAIzBAAAsAI9DAI2nAAAeAI8pAI7JAI6LAAC0AABEAABSAAAMAADaAJWbAJNVAJCnAAAeAJMJAJFLAADUAJLpAJIBAABeAJKDAABWAADcAAAMAABOAJPBAABeAJVDAJUJAJTLAACUAABEAABOAABoAADYAAAKAKqPAJ9ZAJsTAJdJAABOAJlLAJgDAACaAJiBAABuAJkVAABEAAC-AJrVAJoDAAA-AJqBAABuAAAEAABUAJ8JAJ1LAJwDAACaAJyBAAA2AJ0VAABEAABoAJ7VAJ4BAAA2AJ6DAAA-AADiAABUAACMAKpfAKUbAKBJAACCAKLLAKEDAACaAKGBAABeAKKTAKJVAACsAAC-AACMAKNBAABeAKTDAKSTAKRVAABKAABUAACMAAAEAKoJAKfLAKYDAACaAKaBAAA2AKeTAKdVAAASAAB8AAB2AKhBAAA2AKnDAKmTAKlVAACcAABUAAB2AACoAABSAAEeALcZALbfALEbAK5VAKwDAAA-AKyTAAB4AK0BAABeAK4JAK3LAACkAADiAACMAK7TAAB4ALDLAK-BAABeALCDALBJAACUAACMAABoAABUALQVALPTALIDAAA-ALKBAABuALOJALNLAAASAACoAABSAAB2ALaLALZTALUBAABuALYDALXJAACgAABSAAB8AAB2AABUAAAKAAAwAWDBAQODANXLAMqPAL5VALudALlfAAAOALnXAABWALpTAABoALrNAAAGALtJAAAEAACMALwXAABWALyZAABEAL0TAABoAL4fAL3bAADGAAB2AAEeAMPdAL8fAAAOAL-NAAAGAMAJAAAEAMIXAMDZAAA0AMFTAAAsAMHbAABCAAB4AMOTAMLZAADcAMNbAABCAACKAACMAMdXAMSNAAAGAMUJAAAEAMWZAAA0AMYTAAAsAMcfAMbbAADGAABSAACIAMfNAAAGAMhJAAAEAMpTAMkZAADcAMofAMnbAADGAABSAAEeAACMAMsNAAAGAMuJAAAEANEdAM5XAMybAABCAM2ZAM1fAAEeAACCAM4TAAAsAABOANDZANCTAM9VAABoAM_bAABCANBfAAEAAACCAACMAAAwANOXANHTAAAsANNZANMfANLbAACSAABSAAAKAABOANWZANVTANUfANTbAAB4AABSAAAKAACMAAAwAO3VANaXAABWAOGZANvdANefAAECANmPANhNAADyANjJAACAANlTAABoAACMANobAABCANuJANrNAAAIANtTAABoAAC8AACCAN7NANyTAABoAN0PAADyAN2JAAAIAN6fAN5bAADMAAB2AAByAN9TAABoAOFJAOAPAACAAOEfAODbAADMAAB2AAAKAACMAOgdAOVNAOKJAAAIAOSPAONbAABCAOPfAAAKAORTAABoAAB4AOUTAABoAABOAOXTAABoAOfPAOeJAObfAADQAOdbAABCAAB4AACMAAAwAOsNAOjTAABoAOrfAOmJAAAIAOqPAOpbAAD6AAB2AABOAAEeAO2PAOvTAABoAO1fAO0JAOzbAACCAAB2AACMAAEeAAAwAPdXAO6TAAAsAPMZAPLJAO-PAAA6APANAAAIAPGdAPDfAAEeAPFbAABCAACsAPKfAPJbAACSAACGAAAKAAASAPcJAPbPAPQNAAAIAPWdAPTbAABCAPVfAADQAAB4APabAPZfAACCAAC4AACGAABEAAASAQNNAP2dAPrPAPiJAAAIAPkfAAAKAPqTAPnZAADwAPpbAABCAACkAAASAPtJAAAIAP1ZAP0TAPxbAABCAPzfAAEAAACCAAASAABEAQCPAP5JAAAIAQBbAP-ZAP9TAADwAAASAQAfAAD6AAEeAAB6AQEJAAAIAQMZAQLTAQKbAQJfAAB4AABqAAB6AAASAABEAABUAR8XAQRTAAAsARVZAQqPAQVJAAA6AQXNAAAwAQdfAQadAAEeAQcbAACSAABSAQlVAQgLAABEAQkdAQjbAABCAACUAACWAQpdAQobAABCAABKAAAuAQ-fAQtdAAEeAQ1NAQwJAAAIAQ0LAQzVAABUAACcAACaAQ3bAACSAQ9VAQ8LAQ7JAAA4AABSAACaAACqARKJARBNAAAIARJdARILARFVAAA4ARHbAABCAABKAACaAAAKARUVARTLARONAABUARSdARRbAABCAACCAAAKAACaAACcARpJARoVARZLAAA4ARbNAAAIARnPARidARfbAABCARhfAADQAAB4ARmbARlfAACCAACWAADSAACaAAA-AR7VAR6LAR5PARuNAABUAR0dARxbAABCARzfAABqAAB4AR4bAR3fAAEKAACIAABSAABOAACgAAA-ATuNASvdASYPASBfAAAKASDJAAAIASPZASGTAADwASMVASJLAABEASLbAABCAACUASObAABCAABKASXVASSbAABCASWLASVTAADuAAB4AACUAAA-ASaJAAAIASuLASlVASeTAADuASkZAShbAABCASjfAAC4AACCAABOAStTASsZASpfAAEAASrbAABCAACCAAA-AACcAACaATZVATIZAS9PAS0TAADwAS8bAS3fAAD6AS5JAAAIAS7LAABEAAD0AAB2ATHLATATAADuATCJAAAIATGbATFfAAEOAAByAAB2AACaATKJAAAIATYfATTPATObAAD6ATSLATRTAADuAAB2AAD8ATXLATWTAADuAABOAACaAAEeATtfATiPAThZATeTAADwATgbAAD6AAB2AAA-ATkJAAAIATsLATrZATqTATpbAAB4AAEQAACcAAA-AACaAABIAU8dAUnPAUKJATzfAADQAUBZAT8VAT3LAABEAT5TAABOAT7bAABCAAEiAT-TAABOAUAbAABCAABKAUJVAUILAUFTAAASAUHbAABCAAB4AAEIAAA-AUeLAUVVAUUTAUPfAAAUAURZAABEAUTbAABCAACKAACMAUbfAUaTAUZZAAEAAAA-AACMAUdbAABCAADsAUmTAUlZAUifAAEAAUkbAABCAACUAAEIAACMAU7VAU6ZAU5LAUyJAUtfAAEgAUvTAAASAUxbAABCAAC8AU4TAU1bAABCAU3fAAEAAACCAACMAACaAAAwAABmAVwVAVfZAVQPAVBLAABEAVJJAVETAABOAVIbAVHfAACCAACWAAB2AVPTAVObAVNfAAB4AACWAABSAACMAVefAVdLAVYJAVVTAAASAVXbAACkAAB2AVcTAVbbAAB4AABSAACMAACaAAAKAVvfAVuPAVtLAVoTAVlJAAASAVnbAACsAABSAVsJAVrbAACCAAB2AACMAAEIAAAwAAEeAWCfAWBPAWALAV_ZAV6JAV3TAABOAV5bAACCAAB2AV-TAV9bAAB4AABSAACMAAA-AABUAABmAABIAb5DAZ-PAYNZAXMfAWRdAWKLAAAOAWMNAAAKAWOVAAECAWQXAAEeAABUAWjLAWUXAAA0AWWVAABEAWYNAAAGAWeJAWbTAABOAWdbAACCAAB2AWiTAWhbAAB4AABSAACMAWzNAWmVAADyAWoXAAAwAWuJAWrTAABOAWtbAACCAAB2AWyTAWxbAAB4AAB6AAASAW_JAW2TAABOAW8VAW5XAABWAW7bAACCAAB2AW-bAACCAACGAXHVAXCXAABWAXGTAXFbAAB4AABSAACMAXLTAXKbAAB4AABSAAASAXgNAXPLAAAGAXRVAADyAXTXAAAwAXbdAXabAXXJAABSAXZTAADYAAASAABeAXfJAXeTAABOAAEGAAD2AYCdAXvLAXkXAAA0AXoJAXnbAABkAABeAXqpAAAQAXuTAXtbAAESAABeAACMAX5VAX4bAXzXAABWAX1JAAEoAX3TAACEAACMAABeAYBXAYAbAX9JAABMAX_TAAB2AAASAABeAABUAYMJAYFTAABOAYLXAYILAAA0AYKVAABWAACyAAEGAAAcAZLfAYiLAYRdAAAOAYbXAYaTAYVNAAAGAYXJAAC0AYZbAAC6AABSAABuAYdNAAAGAYhJAYgbAACCAAD-AAEEAY0NAYldAAAKAYzTAYsXAYpJAACMAYrVAABWAACiAYybAYvJAACCAYxVAAD4AACiAAD-AABuAZGJAZFTAY-XAY5dAAByAY7VAABWAY9bAACCAAC2AZEVAZBdAAEcAZDbAACCAAD-AABUAABuAZKVAZJXAABWAAEEAACiAZlXAZkTAZZLAZQNAAAGAZSJAAC0AZYdAZVpAAAQAZXbAAB2AABeAAAcAZbVAABWAZjJAZeNAACMAZibAZhdAAB2AAC4AABeAACiAABuAZ9dAZyNAZxbAZqLAAAGAZsJAABSAZwTAZvVAACEAACiAABuAABeAZ8JAZ7bAZ2LAABkAZ6TAZ5VAACEAABUAABuAABeAAEEAAEeAaqNAapJAaCLAAAGAaWVAaFTAADIAaVZAaOfAaJXAABWAaLdAAECAaNbAAEYAAB2AaQXAABWAaUdAaTbAABSAABeAAEGAABuAaoTAaZXAACMAahdAagZAadbAABSAaffAACIAABeAABEAanZAambAalfAAB4AABqAAEUAABEAACeAAA2AbYdAbDXAa6ZAavfAAEeAa5bAayVAABWAa4JAa1LAABkAa3TAAB2AACeAAA2AABeAbCTAbBJAa-LAAC0AbAVAABWAABEAAA2AABuAbXZAbWTAbNVAbIfAAECAbMJAbLbAACEAABeAAA2AbVJAbULAbRbAABkAbTfAAEaAABeAABUAAA2AAEkAAAwAbwXAbvJAbcVAABWAbmLAblbAbkfAbhZAACwAbjTAAC0AABuAAAKAACmAbuTAbtZAbsfAbrbAAB4AACmAAAKAABEAACeAAA2Ab4ZAb3fAb2bAb1TAAB4AAEkAACmAAAKAAAwAeXVAdOLAcnPAb-ZAABEAcQXAcPTAcCNAABUAcEJAAASAcKdAcHbAAB2AcJfAABqAABeAcObAcNfAACsAAAcAABSAABuAccfAcbTAcUbAACsAcadAcXNAAAKAcZJAAASAAEEAAD-AABuAcmdAclTAciNAchbAACGAABeAckJAAASAAEEAABuAAEeAdNJAc6NAcrTAAASActXAABUAc5ZAc0bAcxdAABSAczfAACkAAEGAc4dAc3fAAC4AABeAAB2AABuAc8TAAASAdMXAdFdAdEZAdBfAAEeAdDbAAB6AABeAABuAdLbAdKZAdJfAACkAAAKAABuAACmAAEkAAA2AeWPAdxNAdwJAdhZAdUXAAAwAdadAdXbAABSAdZfAAAKAABeAdcTAABOAdgbAdffAACCAAEGAAB2AdndAdkfAAAKAdmbAABSAABeAdrXAdqTAACMAABuAdvfAdubAACCAAD-AAEeAAAEAeVJAeGZAd9fAd2TAABOAd8XAd5dAAEeAd7bAACCAACoAADiAeFdAeATAABOAeEXAeDbAABMAABeAADiAACWAeUXAeTTAeObAeLdAAB2AeNfAACCAACWAeSdAeRfAAByAABeAACoAABuAAEIAAAEAACaAffZAe-XAe9TAeqPAedNAAAwAefJAABOAeldAeifAAEeAekbAAB2AABeAepfAeobAAB4AABSAAAcAe0fAetdAAEeAexNAewJAACMAAA2AezbAAB4AACmAe8JAe3NAACMAe7dAe6bAAB2AABeAAAKAAA2AABoAfeTAfPPAfCJAABOAfONAfJdAfGfAAAKAfIbAADYAABeAfNfAfMbAAB4AAB8AABIAAC-AfZdAfYNAfXJAfUfAACIAfWbAABSAABeAAA2AABmAfdfAfcbAAB4AAB8AABIAABoAAA-AzkHAo_BAjKDAgtVAfmZAAA-AgIXAfpTAABoAf5PAfwdAftfAABIAfvbAAB8AAB4AfyNAABmAf0JAAA2Af4fAf3bAABeAABSAACIAgHJAf8NAAC-AgCdAf_fAABIAgBbAAB8AAB4AgGfAgFbAABeAADYAAAKAABOAgKTAABoAgePAgVfAgOJAAA2AgUNAgRdAAAKAgTbAABeAAB2AACMAgddAgaNAgZbAACmAAB4AgcJAAA2AACMAAEeAgsNAgrJAgmdAgjfAAAcAglbAABSAAB4AgqfAgpbAABeAAB2AAEeAABOAAAwAh3LAgwPAACaAhWNAgzJAAAEAhDZAg2XAAEIAg4TAABuAg-bAg7dAACoAg9fAABeAAByAhCdAhBfAACWAACCAAB2AhNfAhGdAACWAhMTAhJXAADiAhLbAABeAABMAABOAhVTAhQXAADiAhUdAhTbAACoAACCAAEeAABOAhYJAAAEAhoZAhjdAhgXAhdfAAEeAhfbAAD-AACCAhiTAABuAACMAhnfAhmbAABeAABSAAAKAh2XAhxdAhwTAhtbAAB2AhvfAAEGAACCAABOAh1bAh0fAABeAAAKAABSAAAwAifPAh6JAAA2AiONAiNTAh-XAAEkAiGdAiBbAACmAiDZAABuAiFfAAAKAACkAiIZAABuAiMfAiLbAABeAAB6AAEeAAASAieTAidXAiSZAABuAiYbAiVdAAB2AiXfAABeAAC4AicdAibfAAEGAACkAABSAABUAAASAjJZAi4XAitfAikdAAEeAimTAABuAiqNAipJAAEEAAASAisbAABeAACGAivTAABuAi3bAiydAAD-Ai2NAi1JAAEEAAASAAAKAACsAi6TAABuAjINAjHJAjCdAi_bAABSAjBfAAAcAACsAjGbAjFfAABeAABqAAB2AAASAABUAABEAlGPAkbNAjudAjXXAjQZAAAwAjSfAAAKAjUbAACmAjWTAAEkAAB4AjZJAAA2AjtVAjkLAjdTAACeAjfZAABEAjhfAAAKAjjbAACmAAB4AjmbAACmAjofAAAKAjsZAjrTAABuAAC0AACwAABWAkEXAjxZAAAwAjzTAAEkAj9VAj2JAAA2Aj4LAABUAj8bAj7fAABeAAEaAABkAkDfAkAJAAA2AkCbAABeAACEAAECAkOZAkHTAABuAkJJAAA2AkNLAkMVAABEAABWAAC0AkafAkRbAABeAkZVAkUJAAA2AkYLAkXTAACeAAB2AABkAABWAAEeAkdJAAA2AlFLAkyVAkhTAACeAkxXAkqdAklZAABEAknbAAEUAkpfAABqAAB4AksZAABEAkwbAkvfAABeAACIAABSAACMAlETAk1ZAABuAk9fAk8XAk5dAAEGAk7bAABeAABSAABWAlDXAlCdAlBbAAB2AAEYAAECAABWAADIAAAGAm4ZAl7fAliXAlLdAAEeAlXNAlOJAAEEAlQbAABeAlWLAlTTAABuAlVVAABUAACEAABkAlZbAABeAlhLAlgJAldTAABuAlfVAACiAACEAABSAAAGAlkTAABuAlwLAlvVAloJAACiAluNAlrbAABeAltdAAC4AAB2AACMAABWAl6NAl5JAl0dAAAcAl4pAl3bAABeAAB2AAAQAAC0AAAGAmlLAmUNAmDJAmAVAACiAmCXAAEEAABWAmFTAABuAmNXAmIVAABUAmMdAmLbAAD-AACCAAEcAmTdAmSVAmRbAAC2AACCAABWAAByAmkdAmXTAABuAmfXAmabAAD-AmeJAmdVAACiAAD4AACCAmjJAmiVAACiAABWAACMAAAKAm3dAmuXAmtNAmqJAAEEAmsbAAD-AACCAAAGAmwTAABuAm2NAm1JAm0bAABSAAC6AAC0AAAGAAAOAn6fAnnNAnGdAm9JAAAcAnFTAnAXAAEGAnELAnDVAACyAABWAAA0AABOAnaLAnRVAnKXAABUAnMbAABeAnQJAnPTAAASAAB2AABMAnTbAABeAnZXAnYJAnXTAACMAACEAAEoAABWAnmXAnjJAnipAnfTAACMAnhbAABeAAESAAAQAnlbAABeAABkAAA0An5LAn4VAn3XAnwdAntJAAD2AnvTAAEGAABOAnybAABeAn2JAn1TAAASAADYAABSAAAwAADyAAAGAo2dAolLAoWNAoLJAoEVAoBTAAASAoDbAABSAAB4AoKXAoHTAACMAoJbAABSAAB4AABWAoVTAoQVAoPbAACGAACCAoUXAoTbAAB2AACCAABWAABOAokVAojXAoeJAobTAAASAodbAAB6AAB4AoiTAohbAAB2AACCAABOAAAwAADyAo1XAo0VAozNAouJAorTAACMAotbAABSAAB4AoyTAoxbAAB2AACCAABOAAAGAABEAAA0Ao-LAo9NAo8VAo7XAABUAAEeAAECAAAKAAAOAu1DAtIXArXNAqKdApXVApGfAABIApIPAABmApKLAABUApMZAAA-ApSJApPTAACMApRbAABSAAB4ApWTApVbAAB2AACCAABOAppZApafAAEeApcPAAAwApeLAAEIApkTAphJAACMApjbAAB2AACCApoJApnbAABSAACsAAASAp5PApsfAAAKApuLAACaAp0JApxTAACMApzbAABSAAB4Ap4TAp3bAAB2AACkAAASAqJLAqCJAp9TAACMAp_bAABSAqBfAACWAAB4AqITAqFbAAB2AqHfAACWAACCAABOAABEAqgPAqNVAABmAqPZAAAwAqRLAACaAqZJAqUTAACMAqYbAqXfAACCAAEAAABCAqffAqeTAqdbAAC8AABCAAASAAEgAq-JAqrLAqkTAACMAqmZAAEIAqqfAqpbAACUAABCAAEAAq1VAqwfAqvbAADsAABCAqyTAACMAq0ZAAA-AAEAAq3TAACMAq9fAq8ZAq7bAACKAABCAABEAAAUArWfArJZArCVAAA-ArELAAEIArITArHbAAB4AABCAAASArPVArOTArNbAABKAABCAABOArVLArUTArTbAAEiAABCAABOAABEAADQAsXdAruVArbfAABIArnPArmJArfLAACaArhZAAA-ArjTAACcArlbAAEQAAB4AAAIArpZAAA-ArtTArsbAAB2AAD6AADwAsAZAr_JAryfAAEeAr4PAr1LAACaAr3TAABOAADuAr-bAr7LAAD8Ar9TAAB2AADuAAD6AAAIAsMPAsDLAACaAsLTAsKJAsHbAAB2AsJfAAByAAEOAAAIAADuAsWTAsPbAAB2AsVfAsUJAsTLAAD0AABEAAAIAAD6AADwAsvPAsuJAsbLAACaAslVAseTAACcAsgZAAA-AskfAsjbAACCAABCAAEAAstTAsoZAABOAssbAsrfAACCAAC4AABCAADuAAAIAtHfAtGJAs7ZAs0VAAA-As6bAs3LAACUAs5TAAB4AADuAABCAtFTAtAVAs_bAABKAABCAtELAtDbAACUAABCAABEAADwAAAIAAAKAu0TAtxZAteJAtNVAAA-AtPLAACgAtRPAABOAtdNAtYdAtVbAABSAtXfAACIAAEKAtcbAtbfAAB4AABqAABCAABUAtgVAAA-AtwLAtvNAtkPAACaAtqdAtnbAADSAtpfAACWAACCAtubAttfAAB4AADQAABCAAAIAAA4AudPAuKfAt_JAt2VAACcAt4LAACaAt-NAt7dAAAKAt9bAACCAABCAABUAuJNAuCdAAAKAuELAACaAuIVAuHbAABKAABCAAA4AAAIAucdAuVNAuUbAuPVAACqAuRLAACaAuTJAABSAAA4AACSAubJAuYLAACaAuaVAACcAABUAAAIAAEeAuzJAuyNAutfAumVAujdAAAuAulbAABKAABCAusLAupdAACWAurbAACUAABCAABEAuxdAuwbAABSAACSAAEeAAAwAAA6AAAsAxtLAwOVAvpXAu6NAABUAvSdAvHPAvGJAu_ZAABEAvBTAAASAvDbAAB6AvFfAABqAAB4AAAIAvRJAvKbAAB6AvOZAvNfAAEeAAD6AvQTAAASAADwAAAIAvePAvdJAvWZAABEAvYTAAASAvcbAvbfAACCAAEAAABCAAAIAvoJAvnfAviTAAASAvmZAvlbAACkAABCAADwAAAKAAAIAwNTAv8ZAvtJAAASAvvPAABEAv7NAv2dAvzbAACGAv1fAAC4AACCAv6bAv5fAAB4AADQAABCAAAIAv-JAAASAwMPAwLNAwGdAwDfAAAKAwFbAACGAACSAwKfAwJbAACsAABCAAEeAAAIAAA6AAAsAxsXAxBZAwodAwdNAwUPAAAwAwcTAwXfAAEeAwZJAACMAwbbAAB2AACCAABoAwnTAwgfAAEeAwmJAwjPAABOAwlbAAB2AAD6AAAIAABoAw0NAwzTAwsPAAAwAwuJAACMAwyfAwxbAAB4AABCAADQAABoAxAJAw5PAw4TAABOAABoAw_bAw-fAw9TAAB4AABoAAAKAABCAAAIAxZdAxONAxNTAxGJAACMAxMPAxJfAAAKAxLbAAB2AADMAACAAABoAxYTAxXPAxWJAxTfAAByAxVbAAB2AADMAAAIAADyAABoAxrfAxkPAxjbAxeJAACCAxiNAxhTAAC8AABoAAAIAABCAxqNAxpJAxoTAACMAABoAACAAADyAAECAABWAybPAyaNAyZJAyEdAx7XAx0ZAAAwAx2TAACMAx4fAAAKAx6bAABSAAB4AyDTAx-ZAABOAyAfAAAKAyCbAABSAACSAAAsAyQXAyHZAAAwAyJTAACMAyPVAyObAyNfAACCAAEAAABCAABoAyYbAyVZAyUTAABOAAAsAyXfAACCAAEeAABCAAAEAAAGAzNVAy4dAyrXAyqNAypJAyiTAACMAyoZAylfAAEeAynbAABSAADGAADcAAAEAAAGAy3NAy2JAy1ZAy0TAyxfAACIAyzbAABSAADGAAAsAAA0AAAEAAAGAzMfAzLNAzKJAzDXAy-TAACMAzCZAzBbAACKAABCAADcAzJZAzITAzHbAAB4AABCAAAsAAA0AAAEAAAGAAAOAzZdAzYXAzXZAzWTAzTfAAEeAzVbAAB2AADGAABoAABEAABWAzjfAziXAzhTAzgNAzfJAACMAAAEAAAGAABoAABWAAAOA6SdA3rNA1sXA0bPAzqZAAAwAzsfAAAKA0EbAz5VAzwLAABUAzyTAAB2Az4BAz1DAAB8Az3JAABSAACgAABuAz7TAAB2A0DDA0CBAz_JAABSA0BLAACoAAASAABuAAA-A0QVA0PTA0ILAABUA0OBA0LDAABoA0NJAACMAACUAABeAAB4A0aDA0ZTA0YBA0VJAACMA0XLAADiAACkAABeAAB4AAA-A1JZA0efAAEeA00bA0hJAABSA0rLA0qBA0lDAACoA0nTAAB2A0pVAABUAACcAAA2A0zDA0yBA0vTAAB2A0xVAAB8AAASAAA2AACaA1IJA0_LA0-BA05DAAAEA07TAACMA09VAABUAABKAABeA1HDA1GBA1DTAACMA1FVAAC-AACsAABeAACaAACCA1bTA1MJAACMA1ULA1PVAABUA1TBA1SDAADiAAA-AAA2A1aDA1ZBA1YVAABoAABEAAA2AACaA1rJA1kLA1fVAABUA1jDA1iBAAAEAABuAAA-A1qDA1pBA1oVAAC-AABEAABuAACaAABOA2kPA1vfAAAKA2jZA2KTA1zbAADYA19VA18BA13DAABoA15JAABOA17LAABEAACUAABeA2JnA2AJAABOA2ILA2DpAAAMA2HBA2GDAADcAABWAABeAADUAAAeA2ibA2ZVA2YBA2PDAADaA2XnA2SpAAAMA2UJAABSA2WLAABEAAC0AAAeAAAsA2hDA2gBA2dJAABSA2fLAACoAAASAAAsAABWAABYAABaA3qZA3PLA28JA2xfA2qVAAC4A2sTAACIA2wBA2vDAAAEAABWAAAsA2zbAABSA27TA22VAAASA26DA25BAAAEAABeAABWAABYA3OTA3FfA3AVAAC4A3EBA3DDAADeAABWAAA2A3NbA3IVAACGA3MDA3LBAACoAAA2AABWAACCAADWA3pVA3oDA3fBA3YfA3VJAADgA3XTAABoAADWA3aTAABoA3eJA3dbAABSAABYAADWA3nJA3mTA3jfAACIA3lbAABSAABeAAAsAAA2AACaAABgAABaA5tXA5sPA4fZA3wfAAEeA4IJA39LA30VAABEA32bAABMA38BA35DAAAEA37TAABOAABKAABeA3_bAABMA4BTAABOA4HVA4GDA4FBAACAAABeAAAGAABQA4ULA4LVAABEA4TBA4SbA4PDAADEA4RTAAB2AADIAAB0AAAIA4eDA4dBA4cbA4ZTAAB2A4bVAAB8AAASAAB0AAAIAAAGA5NVA4wLA4jfAABqA4pJA4mTAAASA4obAAB6AAB4A4vBA4uTA4tbAAB2AAB0AABsAAAIA5GJA45fA44DA41BAABwA43TAAByAABuAAAGA5FDA5ABA49TAABoA4_bAAB8AAB4A5ETA5DbAAB2AABeAABuAAAGA5MBA5LDA5KTAABoAABsAAAGAAAIA5jTA5YfA5RJAAByA5XLA5WBA5VDAADmAAA-AAAIAAB-A5abAAB2A5iDA5hBA5gJA5fLAAAEAAB-AAB0AABeAAA-A5rJA5qDA5pBA5oLAAAEAAB-AABuAAA-AABsAABcA6RPA6QZA6BJA5yTAABOA56LA51VAABEA55DA54BAAAEAAAsAABWA6ADA5_BA5-VAACAAABUAAAsAAAGA6PTA6OBA6JDA6GLAADcA6IVAABoAABUA6NLA6MVAABEAABWAAAGAAAIAACMAABaAABcA--fA8_PA7iZA65bA6YJAACCA6aTAAB4A6qXA6dNAAAwA6pBA6kDA6hLAADGA6jVAADMAAASA6oLA6nVAABEAADIAAAGAAAIA6yVA6xBA6uDAADMA6wLAABEAAC0AAAsA64DA63BA62LAADGAAASAAAsAABWA7RXA68NAAAwA7QJA7HLA7AVAABEA7GBA7DDAAAEA7FTAABOAACEAABCA7PDA7OBA7LTAABOA7NVAACAAACGAABCAAAGAABSA7hTA7UJAABOA7gBA7bDA7YLAADcA7aVAABoAAB6A7fLA7eVAABEAABWAABkAABCAAB2A8-XA8TNA78TA7nbAAC8A7xVA7qLAABUA7wBA7tDAABoA7vJAACMAABkAABCA77pA70JAACMA76LA75BA74DAADiAAA-AABCAADkAAACA8SbA8RpA8IVA8HBA8CDAADoA8ELAABUA8GJAACCAACgAABuA8QBA8PDA8MJAACCA8OLAADGAAASAAA-AABuAAACAADCA8rbA8WJAACCA8iLA8hTA8aVAACsA8gpA8fBA8eDAADGAAA-AAAIAAACAABsA8qDA8pBA8oTA8nVAABoAAB-AABsAAAIAAAGA89TA82LA81JA8wVAAASA80DA8zBAAAEAABCAAA-AABSA88DA87BA86VAABoAAB-AABCAAAGAADCAABaA-9NA-MXA9nJA9WLA9FTAACMA9PZA9IbAACKA9OBA9LDAAAEA9NVAABUAACEAABCA9VBA9SDAAAEA9UVAABUAAA-AABuA9mDA9ZTAACMA9hZA9cbAACKA9gBA9fVAAC-AADAAABCA9lBA9kVAAC-AABEAABuAACaA97LA96BA9zZA9ybA9tDAADKA9vTAAB4A9xVAABUAACcAADOA95TA92DAADiA94VAABUAAA-AABOAAA2A-LDA-KBA-FZA-EbA-BTAAB4A-DVAADMAAASAADOA-JTA-IVAABoAABEAABOAAA2AACaA-8ZA-pVA-iJA-ZTA-SLAAASA-YDA-VBAABoA-XbAAB4AABCAACaA-hbA-cLAACkA-gDA-fBAADMAAAsAACaAAB2A-oBA-nTA-mbAAB4AADOAADWAAA2A-7LA-6DA-zBA-uJAAAEA-yTA-xbAAB4AADOAADWA-5JA-4TA-3bAAB4AABCAAAsAAA2AABWAABgAABaAABcAAAA"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0249


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0249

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0249


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0249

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0249


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0249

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0249


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0249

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0249


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0249

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0249
