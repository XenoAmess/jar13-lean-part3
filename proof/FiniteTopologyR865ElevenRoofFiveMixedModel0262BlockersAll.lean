module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0262

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1536, 1984, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 130, 132, 136, 144, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [68], [130], [136], [132], [258], [72]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540684, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨85, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540864, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49318, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540838, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨816, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨50085, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541605, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542368, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49241, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294924, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295078, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295845, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787365, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788128, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1285, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨50010, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3264, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295770, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨3238, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨1542, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨49301, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3221, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295785, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787305, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2448, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨41104, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25440, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨1632, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨27657, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1360, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨2313, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨26892, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨153, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨24581, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1738, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨296458, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨771, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨2570, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨40969, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41738, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25546, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨44037, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨922, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨24656, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25350, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨44112, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24732, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3084, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨51808, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2720, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1379, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1708, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨51555, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51536, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24675, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1436, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨42252, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43568, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27792, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26160, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨50848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43523, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51795, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2707, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨1619, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨50835, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26115, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49258, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1589, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨2362, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨2396, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨295018, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41018, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41052, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42661, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41888, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24630, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨42432, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨869, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨51461, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50025, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41836, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2668, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨542218, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26266, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨788741, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50576, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26986, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨1334, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨27241, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51718, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27072, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨42586, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2501, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨3161, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨2617, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨27046, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨2467, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41157, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50745, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41123, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1481, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨24777, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨937, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨26281, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨50441, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51510, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788816, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43606, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨854, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨2758, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨41926, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27286, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨786538, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3178, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨50070, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25516, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨44131, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42406, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51765, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297568, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43621, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27811, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨42691, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786581, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50490, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50595, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27196, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨42346, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44086, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27331, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨42556, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27706, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AgIFAMNHAEcPAAFNAABSACDVAA2dAAJfAAAAAALXAAB4AAdTAAOLAACAAAQDAAA6AAWJAATRAACIAAVbAAB0AAB2AAcBAAZRAAAsAAbbAABaAAB2AAAEAApRAAgJAACIAAibAABMAAoLAAlDAAA2AAnBAAAsAACUAACMAA1bAAsJAAB0AA0LAAvnAAACAAxBAABaAAzDAAA2AABgAAASAAB2AA4XAAB4ABYJABDLAA8TAACAAA-DAAA2ABABAABYABCRAACIAABgABPfABGRAACIABIBAABYABKbAABGABODABNTAAA6AABIAACGABRRAACIABXTABUBAABYABWDAAA6AACCAAB6ABwfABvbABkLABdTAACAABfDAAA2ABhRAACKABjBAABkAABgABmRAACKABolAAAeABqBAABkABuDABtTAAA6AAASAAAEAABuAB6LAB5RAB0TAACAAB2BAAAsAB4DAAA2AACWAACEACCTACBRAB-BAAAsACADAAA6AAAEAACEAAB6ADPdACGfAAAAACsJACZLACKDAAA2ACMBAABYACSXACPRAABEACRTAAB8AABgACUbAAB0ACYRACXTAAASAACUAAB2ACbBAABYACjXACeRAABEACiDAChTAABiAABKAAB-ACrTACmbAAB0ACqDACpRAABsAAB2AAEGAABKADORAC7XACwBAABUAC2DACzLAAA2AC1TAABiAABKAC6LAC5TAAB8AACaAAAEADFLAC-DAAA2ADEbADBBAABaADDTAAEEAACaAAByADNTADMbADJBAABaADLDAABwAAAEAAByAABKAABQAD3JADgXADTRAABEADVBAABYADbLADYDAAA2ADaTAAB8AABgADfDADeTAABiAABKAAB-AD2fADjbAABGADtLADmDAAA2ADoBAABYADsRADrTAAASAACeAABMADvBAABYAD1DAD0RADzTAABsAABKAABMAACGAACwAEbRAEGXAD7BAABUAEBDAD-LAAA2AEATAABiAABKAEFLAEETAAB8AACaAAAEAEafAERLAEKDAAA2AEQbAENBAABkAEPTAACyAACaAABuAEZbAEUBAABkAEYDAEXTAABmAABKAAAEAABuAACwAABQAH6XAGBfAEgdAAAAAEiVAAB4AFUNAE3TAEmLAADAAEuRAEpDAABiAErBAABUAEtJAACmAAAEAE2bAExBAABkAEzDAABiAE1JAACsAAAEAABMAFHRAE6JAACmAFELAE9lAAAeAE_BAABUAFBDAAAGAFDbAAB2AACeAFGbAAB2AACQAFPLAFKDAAAGAFOBAFNbAABkAABMAABgAFTJAFSbAACsAABMAAASAFqbAFXRAAB2AFhTAFaBAABkAFcDAABiAFgJAFfLAACMAAB-AABQAFpLAFkBAABkAFoDAFnJAACqAABQAABgAABKAGARAF1TAFuBAABUAFwDAABiAF0JAFzLAAASAACGAABuAF_nAF4BAABUAF-DAF9JAF8LAACkAABKAABuAACeAAAMAABMAGDVAAB4AHNNAGkLAGPJAGIRAACmAGKDAAAGAGMBAAAIAGOTAADAAABgAGbdAGabAGTRAABWAGVDAAAGAGXBAABaAGZTAADAAABgAABGAGjRAGeTAADAAGgBAABUAGiDAAAGAACcAADIAG4JAGnRAACmAGxdAGqbAABuAGwTAGtBAAAIAGvDAABiAADkAACyAG3TAG0BAAAIAG2DAABiAAEYAACSAHEdAHDbAG8RAABWAHCTAG_BAABaAHBDAABiAAAEAAASAABGAHMTAHLRAHIBAABUAHKDAABiAAAEAADIAACSAH5dAHkRAHRbAABWAHTBAABUAHdDAHWnAAACAHYTAABiAHcLAHbJAACkAABGAABKAHjLAHiJAHhTAAASAAESAABGAADkAH4bAH3JAHuLAHpBAABaAHrDAAC0AHtTAAEaAABgAHwnAAACAH2TAHzBAABaAH1DAABiAAB-AABKAABQAAC2AAAKAKGfAH9dAAAAAJTNAIiVAITRAIKTAIDDAAA6AIFLAABKAIHBAAAsAIJJAABQAAAEAISLAINDAAAGAIPBAAAsAIRJAABQAACYAAB8AIhJAIaDAIXLAAAGAIZTAAA6AAB8AIcBAAAIAIgLAIfTAABKAABgAADeAABEAI8LAIvJAImDAAAGAIobAACsAIqBAAAIAIuRAItTAAASAACeAABMAI7bAIylAAAeAI6RAI1TAAC-AI3BAABkAI5DAAAGAACYAABEAACOAJIJAJHTAJAbAACsAJGRAJDDAAD2AJFBAAAIAAEQAABMAAB8AJSTAJRbAJMBAABkAJQDAJPRAABmAABEAAAEAACOAAB8AKFVAJuRAJXbAACKAJhTAJaDAAA6AJcBAAAsAJgJAJfLAAASAACGAABuAJjBAAAsAJtDAJmlAAAeAJsnAJrJAJqLAADMAAB8AABuAAAMAAEgAKEbAJxlAAAeAKDJAJ6LAJ1BAABkAJ3DAACqAJ5TAAEiAABgAKCnAJ9BAABkAKBDAKATAAA6AAB8AADeAAAMAABEAADSAAAwALeVAK3RAKgTAKTNAKMDAAA6AKOJAABQAKQBAAAsAKSLAABKAAAEAKfdAKWDAAA6AKYbAABMAKaBAAAsAKeJAKdLAAASAADkAABGAAAKAKqNAKjJAABQAKpLAKmBAAAsAKoDAAAGAACYAAB8AK2dAKtbAABMAK1LAKwBAAAsAK0DAKzJAADMAABGAACUAAB8AAAKALdJALINALBLAK8DAAAGAK-BAAAIALATAABKAABgALHTALEBAAAIALGDAAA6AADeAAB8ALcdALTTALMDAAA6ALSbALPBAABaALRLAACQAADeAAB2ALbLALabALXBAABaALZDAAC0AABgAAB2AAB8AAAKAABEAMMdAMLNAL2bALjJAABuALtLALmDAAAGALoBAABaALsRALrTAABIAACYAABEAL1TALwBAABaAL0DALzRAABwAABEAAAEAAB8AMKJAMBLAL6DAAAGAL8BAAAIAMARAL_TAAASAACUAAB2AMJTAMEBAAAIAMIDAMHRAAD2AAB2AADkAAB8AABGAAAwAACwAWXBAQODANjLAMSNAAAGAM6PAMVJAAAEAMpRAMgdAMZfAAAOAMbVAAAsAMdXAADeAMfbAABaAAByAMiXAADeAMkVAAAsAMofAMnbAADkAABuAACwAM5VAMydAMtXAAA4AMvfAAAOAMxbAABaAAB2AM0XAAA4AM4fAM3bAADkAABuAACEAABQAM8JAAAEANQdANHVANARAAAsANGXANDfAACwANFbAABaAABGAABEANPRANOXANLbAABaANNfAAC6AABGAAAwAABQANaVANTRAAAsANZXANYfANXbAABqAABuAAAKAABEANiXANhRANgbANffAAB2AAAKAABuAABQAAAwAO1TANmVAAA6AOMXANpRAABgAN5NANsPAAD4ANuJAAAIAN0bANxdAABaANzfAACUAADIAN4dAN3fAADQAABGAABMAODdAOCJAN9PAACYAN_bAABaAOBfAADQAAC2AABQAOLJAOGPAACYAOKbAOJfAACUAAAKAABMAABQAOORAABgAOidAOZNAOSJAAAIAOYPAOVfAAAKAOXbAABaAAB2AABEAOhJAOgPAOdfAAA8AOfbAABaAAB2AAAwAABQAOsNAOrfAOmJAAAIAOqPAOpbAADgAABMAABEAACwAO0PAOzJAOyfAOxbAABGAABMAACwAABQAAAwAPdVAPKXAO5RAAAsAPJJAO8PAAA-AO-NAAAIAPEdAPBfAACwAPDbAABaAACyAPIfAPHbAABqAABIAAAKAAASAPMRAAAsAPcJAPPNAAAIAPbPAPWfAPTbAABGAPVdAAA8AABIAPabAPZdAABaAAB6AAB2AAB8AAASAQNNAP2PAPrdAPiJAAAIAPkfAAAKAPqRAPnXAADWAPpbAABaAACMAAASAPtJAAAIAP1bAPyXAPxRAADWAAASAP0fAADgAACwAACQAQCdAP5JAAAIAQBXAQARAP9bAABaAP_fAAC6AABGAAASAAB8AQEJAAAIAQMXAQLRAQKbAQJfAAB2AACSAACQAAASAAB8AABKASENARXPAQyXAQTVAAAwAQVRAADWAQjdAQYfAAAKAQaJAAAIAQgTAQdLAAB8AQfbAABaAACqAQibAABaAABmAQxbAQmfAADgAQoJAAAIAQwLAQrTAAB8AQvlAQunAAAaAADCAABeAAEWAABMARAdAQ1fAAAKAQ3bAABaAQ_TAQ-RAQ7LAAC4AQ9JAAAIAACqAAB2AABiARKVARDRAAAsARFJAAAIARJLARITAABKAABiAACkARWfARNJAAAIARVTARQbAADgARULARTRAAC4AABMAAEkAABiAACwARZJAAAIASDLARuTARdRAAC4ARtXARmfARhVAABKARjbAAEOARldAAB6AABMARoVAABKARsbARrdAABaAADIAABGAABEASCRARxVAAAsASBXAR8bAR1dAABaAR3fAAB2AR7lAR6nAADGAADCAABeASAdAR_fAAC6AABGAADEAABiAABsAAA2AT0VAS5dASiXASJfAACwASXPASMJAAA-ASORAAAsASULASRTAAB8ASTbAABaAABmASWbAABaAACqASZbAABaAShLAScRAAAsASgJASfTAACiAABmAABGAAA2ASkRAAAsASwLASvTASoJAACiASuPASrbAABaAStfAACSAAB2AABEAABiAS4JAS3PAS0fAAA8AS2bAABaAAB2AAA2AACkATdPATIXAS9JAAA-ATBfATAbAABqAABuATHLATERAAAsATGTAAB8AAAuAACgATULATTTATMJAACiATORAAAsATSbATRfAACuAACEAABuAABiATcfATXRAAAsATbJATabAABGAADKAACkAACgATzfATqXAThRAAAsATjbAABqATpTAToLATnJAACiAABuAAA2AABoATsRAAAsATyLATxJATwTAACiAABiAABEAAA2AAAKAVuPAVHLAUYTAUJRAT6XAAB8AUCfAT9dAAAUAT_JAAASAUBbAACyAABuAUIdAUFJAAASAUHbAABaAAByAACwAUXJAUMXAAB8AUSdAUPfAAA8AURbAABaAAB2AUWfAUVbAABGAABMAACwAABQAUufAUhdAUcJAAA8AUgRAUfXAAC6AABiAABQAUtXAUoJAUlRAABEAUnbAABGAABMAUsRAUrbAAB2AABuAABQAABiAVGXAU7JAUyRAABEAU6bAU1dAABaAU5lAU4nAAEUAADCAABeAABmAVFRAVEbAU_dAABaAVDlAVCnAADGAADCAABeAADUAABQAABiAVZfAVYXAVRJAVMRAABEAVOdAAA8AVQbAABGAABMAVXRAVUdAAC6AVWbAAB2AABuAABQAAEAAVtXAVkJAVjlAVeRAABEAVibAVhdAABaAACgAAEcAACoAVsRAVrbAVqlAVpdAABaAACgAACoAACqAABQAAEAAWWXAWVTAWCdAWBLAV6RAV1fAAC6AV3JAAASAV5bAABaAABGAWAJAV9bAABaAV_fAAEKAAC2AABQAAA2AWUfAWNRAWMnAWLLAWIJAAASAWKbAAB2AABuAAA2AAAMAWTJAWSLAWRbAACMAABMAAA2AABQAAAKAABcAAAwAcHDAaQPAYhXAXUfAWldAWeLAAAOAWgNAAAKAWiVAACwAWkTAADQAABKAW5VAWoLAAA4AWqNAAAwAWyJAWtRAABEAWvTAAA6AWxbAABGAABIAW0TAAA6AW4RAW3bAAB2AABuAAASAXJNAW8TAAD4AW-LAAAGAXEJAXBRAABEAXDbAABGAABMAXIRAXHbAAB2AACQAAASAXPbAXMRAAB2AXOJAABGAABQAXTRAXSJAABEAABuAABMAXsNAXXVAAAwAXjdAXibAXbLAAAGAXdJAABuAXfRAADSAXhTAAD4AAASAABkAXrRAXmTAAD4AXoJAABEAXqLAAAGAADiAADuAX8LAXvVAAA4AX3dAX2bAXzJAAC0AX1RAADcAABQAABkAX7JAX6RAABEAADuAAAcAYOTAX_VAAA6AYHJAYCRAABEAYGbAYFdAAD8AADuAABkAYNdAYMRAYLbAABwAABkAABQAAAcAYYRAYRJAABEAYXdAYWVAYVbAABMAABkAABKAAAcAYgdAYfVAYeJAYdbAACOAABkAAASAABKAAC8AZffAY2LAYldAAAOAYvVAYuRAYpNAAAGAYrJAADMAYtbAAEIAABuAABUAY1bAYyNAAAGAY0JAABGAADYAABOAZINAY5dAAAKAZHRAZAVAY9JAABQAY_TAAA6AADaAZGbAZDJAABGAZFTAAD6AADaAABOAABUAZaJAZZRAZSVAZNdAADIAZPTAAA6AZRbAABGAADOAZYTAZVdAAECAZXbAABGAABOAABKAABUAZeTAZdVAAA6AADYAADaAZ3VAZ2RAZjTAAA6AZtLAZmNAAAGAZoJAADMAZsdAZrbAABMAABkAAAcAZxNAZwJAABQAADaAZ1bAZ0dAABMAAB6AABkAABUAaPdAaENAaDbAZ8LAAAGAZ-JAABuAaCRAaBTAABwAADaAABUAABkAaOJAaNbAaILAAC0AaMTAaLRAABwAABUAABKAABkAADYAACwAa6NAa5JAaULAAAGAamTAaXRAAD2AalXAaaVAAA6AagbAaddAABuAaffAAD0AADuAakdAajfAADQAABkAABMAABUAa4RAapVAABQAaxdAawXAatbAABuAavfAACEAABkAAB8Aa3XAa2bAa1fAAB2AACSAADsAAB8AADqAABYAbmdAbTVAbKXAa_fAACwAbJbAbCRAABMAbETAAA6AbILAbHJAAC0AABYAADqAABkAbSRAbNTAAA6AbRJAbQLAADMAAB8AABYAABUAblXAbkRAbjJAbcLAbZbAAC0AbbfAADwAABkAbiTAbfbAABwAbhfAADQAABkAABKAABYAADmAAAwAb-VAb9JAbqTAAA6Ab0LAbzbAbyfAbvXAAEeAbxRAADMAABUAAAKAADoAb8RAb7XAb6fAb5bAAB2AADoAAAKAAB8AADqAABYAcGXAcFfAcEbAcDRAAB2AADmAADoAAAKAAAwAezLAdgTAc1PAcMXAAB8AceVAcdRAcQNAABKAcWdAcTbAABMAcVfAACSAABkAcYJAAASAccbAcbfAACyAAAcAABuAABUAcqfAcpRAcibAACyAcodAclNAAAKAcnJAAASAADYAABOAABUAc0dAczRAcwNAcvbAABIAABkAcyJAAASAADYAABUAACwAdLNAdKJAc5RAAASAdJXAdCfAc9VAABKAc_bAACMAdBdAAB6AABMAdEVAABKAdIbAdHdAABuAADuAABkAABUAABYAdfJAdORAAASAdeVAdXdAdWXAdTfAACwAdVbAACQAABkAABUAddbAdcXAdbfAACMAAAKAABUAADoAADmAABYAeyXAeJVAeIRAd1fAdmdAACwAduPAdpNAAAwAdrJAABEAdtbAAB2AABuAdyNAdxJAABQAABYAd0bAAB2AADoAd_PAd4NAAAwAd6JAABEAd-dAd9bAABMAABkAAAcAeHJAeCNAABQAeGdAeFbAABMAABkAAAKAABYAABgAexRAeePAeNJAABEAedNAeUdAeRfAAAKAeTbAADSAABkAecbAeXfAAB2AeblAeanAAAaAADCAABeAACeAACaAewNAevJAeqbAejdAABuAelfAAB2AeplAeonAADyAADCAABeAeudAetfAACEAABkAACeAABYAABcAABgAABiAgHPAfaNAfZJAfGXAe5RAABEAe7VAAAwAfBdAe-fAAAKAfAbAABuAABkAfFbAfEfAABGAADuAABMAfQfAfJdAAAKAfPRAfMVAABQAfObAABGAABOAABUAfYbAfTdAABuAfXVAfWRAABQAABUAACwAABkAAAEAgGJAfvfAfmXAffRAABEAflVAfidAACwAfkbAABGAACGAAB-AfuVAftRAfqbAABGAfsdAADIAACGAABUAAEAAf7XAfyRAABEAf6TAf5VAf4dAf3bAACOAABkAACgAAB-AABgAgFTAgEVAgDRAgCbAgBdAABMAACgAABkAABUAAEAAABiAAAEAAA2A0EHAp7BAkMDAhhLAgOPAAA2Ag8NAgRJAAAEAgpfAgeXAgVTAABiAgXVAAEAAgZRAABUAgbbAABkAgddAACgAABMAgoRAghTAABgAgjVAAB-AgldAACgAgnbAABkAACOAABEAgzXAgsVAAEAAguRAABUAgybAgxdAACGAADIAABGAg7RAg2VAAB-Ag6dAg5bAACGAABGAACwAABEAg-JAAAEAhSXAhJfAhCbAABkAhIdAhFVAACwAhHRAABUAABQAABuAhRdAhMRAABUAhQVAhPbAABOAABGAABQAAAKAhgRAhfVAhadAhXbAABMAhZfAADuAABGAhefAhdbAABkAABuAAAKAAAwAABEAi1TAhkXAABiAiOVAhnRAABgAh7PAhqNAABcAhsJAABYAhybAhvdAACeAhxfAABkAACEAh6dAh5fAh2lAABeAh4nAADCAADyAAB2AABuAiNJAh-NAACaAiIdAiBbAACeAiHfAiElAABeAiGnAADCAAAaAAB2AiMfAiLbAABkAADSAAAKAABEAiQRAABgAikfAibPAiUJAABYAiaNAiXdAAAKAiZbAABkAABMAABQAijNAiiJAifdAAAcAihbAABkAABMAABEAAAwAi0dAitPAiqNAipbAADoAAB2AisJAABYAABQAizNAiyJAixbAABuAAB2AABEAAAwAACwAjhPAjMNAi5JAABYAjLRAi8VAADmAjEdAi_bAADoAjBXAABUAjDfAAAKAACMAjGXAABUAjKfAjJbAABkAACQAACwAAASAjOJAABYAjgRAjRXAABUAjZfAjYVAjVbAABkAjXdAADuAABuAABKAjfVAjebAjddAABMAAB6AACMAABKAAASAkLXAj6VAjvfAjmdAACwAjoRAABUAjsNAjrJAADYAAASAjubAABkAABIAjxRAABUAj5bAj0dAABOAj4NAj3JAADYAAASAAAKAACyAj8RAABUAkKNAkFdAkEJAkBbAABuAkDfAAAcAACyAAASAkJbAkIfAABkAACSAABMAABKAAB8AmEPAlbNAkwdAkZVAkSXAAAwAkUfAAAKAkWbAADoAkYRAADmAAB2AkbJAABYAkvTAkmLAkfRAADqAkhXAAB8AkjfAAAKAklbAADoAAB2AkobAADoAkqfAAAKAkuXAktRAABUAADMAAEeAAA6AlEVAkzXAAAwAk1RAADmAk3JAABYAk_LAk6TAABKAk-bAk9fAABkAADQAABwAlDbAlCfAABkAADwAAC0AlOXAlHRAABUAlNTAlKJAABYAlMLAAB8AADMAAA6AlafAlRbAABkAlZRAlYTAlVLAADqAlXJAABYAAC0AAA6AABMAACwAldJAABYAmDLAlyTAlhRAADqAlxVAlqdAllXAAB8AlnbAADsAlpfAACSAAB2AlsXAAB8AlwbAlvfAABkAACEAABuAABQAmCRAl1XAABUAmBVAl8bAl5dAABMAl7fAABkAADQAmAdAl_fAADuAAD0AABuAAA6AAD2AAAGAn0XAm3fAmgVAmJdAACwAmVNAmMJAADYAmObAABkAmULAmRTAABKAmTRAABUAABwAAC0AmXbAABkAmfLAmeJAmbRAABUAmdTAADaAABwAABuAAAGAmiRAABUAm2TAmtLAmqNAmnbAABkAmpdAAB6AABMAmsJAADaAABQAm1NAm0JAmxdAAAcAmzbAABkAABMAADMAAAGAAA6AnhLAnQNAm_JAm8TAADaAm-VAADYAAA6AnBRAABUAnJVAnETAABKAnIdAnHbAABOAABGAAECAnPdAnOTAnNbAADOAABGAAA6AADIAngdAnTRAABUAnbVAnWbAABOAnaJAnZTAADaAAD6AABGAnfJAneTAADaAAA6AABQAAAKAnzdAnqVAnlbAABOAnpNAnoJAADYAABGAAAGAnsRAABUAnyNAnxJAnwbAABuAAEIAADMAAAGAAAOApCfAorNAocLAoLTAoCRAn7dAAC8An9VAABKAn_JAAASAoBbAABkAACOAoKJAoFdAAAcAoHVAABKAoJbAABkAABMAABEAobVAoUJAoPdAAAcAoRRAABQAoTbAABkAABwAoaRAoXbAABkAoZdAADuAAD8AABEAAA6AoqVAojdAogJAAAcAoiRAADuAABEAolbAABkAopJAooRAABQAADcAAC0AAA4ApBVAo2dAovRAADuAo1TAo0JAozLAADiAAAGAABEAAD4Ao4bAABkApALAo_JAo-RAo9TAAASAAD4AADSAABuAAAGAAAwApydApfVApQNApLbApIRAABMApKJAABuAABEApPRApOJAABQAABGAAB2ApeTApdLApYJApVRAAASApXbAACQAAB2ApcRApbbAABMAABGAABEAAAGAAD4ApxLApwNAppJApoTAplRAAASApnbAABuAAB2AAA6ApvRApuTAptbAABIAABGAAA6AABEAAAwAAA4Ap6LAp5NAp4VAp3TAABKAADQAACwAAAKAAAOAwFDAuQNAshVAqoPAqBXAAAwAqDTAABcAqXdAqGfAAAKAqORAqJJAABQAqLLAAA2AqNbAABMAACMAqQnAAAMAqSLAAA2AqWJAqVbAABuAAB2AAASAqZLAAA2AqhRAqcJAABQAqgbAqffAAC2AAEKAABaAqnfAqmJAqlbAABGAABaAAASAAC6ArQLAq_fAqsXAAEAAq2JAqvRAABQAqxbAACqAqzlAACoAq1dAACgAABaAq4lAACoAq-RAq7bAAEcAq9dAACgAABaAABEArBXAAEAArJJArERAABQArIdArHbAABuAAB2AAC6ArPRArOdArNbAABMAABGAAA8AABEAsATArrfArUXAABiArgJArXRAABQArZbAADUArfdArclAABeArenAADCAADGAABaArqRArjbAABmArpdArmlAABeAronAADCAAEUAABaAABEAr5dAruXAABiAr0JArxRAABQArzbAABuAAB2Ar4RAr3bAABMAABGAABEAr_JAr8RAABQAr-XAABiAAC6AAA8AsQRAsDJAABQAsPXAsKdAsHfAACwAsJbAABMAABGAsOfAsNbAAB2AABaAAA8AAB8AsgXAsZfAsUdAACwAsYJAsXbAAByAABaAAASAsfdAseJAsdbAABuAACyAAASAAAUAAB8AtddAs6PAslfAAAKAsvXAsuRAspLAAA2AsrJAABEAstTAABiAACiAAAsAs5RAs4bAszTAABoAs1LAAA2As3JAABuAACiAABqAAAsAtQXAtFLAs-fAACgAtERAtBJAACkAtDbAADKAABGAAAsAtHTAABiAtPJAtORAtLbAABuAtNfAACEAACuAAAsAACiAtcJAtZfAtULAACgAtYRAtXTAAAuAAB8AAAsAtbbAABuAABqAAA-At1XAt0RAtpLAtiJAACkAtkPAAA2AtofAtnbAAB2AABaAAA8AtrTAABiAtzJAtuPAABEAtybAtxfAAB2AACSAABaAACiAAAsAuPfAuCPAuBbAt6LAAA2AuARAt9JAABGAt_TAABmAACiAAAsAABaAuOJAuNRAuILAuHbAACqAABaAuMTAuLbAABmAABaAAB8AAAsAAA-AACwAu-PAu9JAuULAAA2AuqTAuXRAABsAupVAuaXAABiAugbAuddAADEAuffAABGAAC6AuodAunfAuklAABeAumnAADCAADGAAB2AABaAAAsAu8RAutXAABEAu1fAu0VAuxbAABGAuzdAADIAABaAABKAu7VAu6bAu5dAABMAAB6AAEOAABKAAC4AAAIAvkXAvXdAvOVAvDfAACwAvNJAvGTAABiAvMbAvJLAAEkAvLRAABMAAC4AADgAAAIAvWRAvVJAvSLAACkAvUTAABiAABKAAAIAAAsAvjfAvibAvbTAABiAvdRAAB2AvhLAvgJAACqAAAIAAC4AABaAAAKAwEVAwDRAv2dAvpbAABMAv1fAv0JAvtLAAEWAvzTAvwlAABeAvynAADCAAAaAAB8AAAIAADgAwCfAwBJAv8TAv7bAABmAABaAwALAv_bAACqAABaAAB8AAAIAAAKAADWAAAwAyxLAxgTAw5VAwKNAABKAwiPAwXdAwWJAwPXAAB8AwRRAAASAwTbAACQAwVfAACSAAB2AAAIAwhJAwaXAAB8AwcRAAASAwgbAwffAABGAAC6AABaAAAIAwudAwtJAwmbAACQAwqXAwpfAACwAADgAwsRAAASAADWAAAIAw4JAw3fAwyRAAASAw2XAw1bAACMAABaAADWAAAKAAAIAxNXAxMRAw9JAAASAxLNAxAPAAB8AxGfAxDbAAB2AxFdAAB6AABaAxKbAxJdAABIAAA8AABGAAAIAAAsAxfRAxQJAAASAxePAxdNAxYdAxVfAAAKAxXbAABIAABqAxcfAxbbAACyAABaAACwAAAIAAA-AAAsAywVAyLXAyKRAx3dAxuNAxnPAAAwAxpJAABQAxrfAACwAxtbAABMAABGAxwfAACwAx2JAxzPAABEAx1bAABMAADgAAAIAyBNAx6JAABQAx8PAAAwAyAfAx_bAAB2AABaAAA8AyJJAyEPAABEAyIfAyHbAAB2AABaAAAKAAAIAABgAyvRAygNAyXdAyQJAABQAyWPAyTbAABMAyVfAAAKAACUAACYAyZJAABQAyfPAyebAydfAAC2AADQAABaAACYAyuPAytJAyobAyldAABMAynfAABGAADQAysdAyrfAADIAACUAABaAAAIAAD4AABgAAA6A0DNAzcPAzbJAzIdAy_VAy4XAAAwAy6RAABQAy8bAABuAy-fAAAKAAB2AzHRAzCXAABEAzEfAAAKAzGbAABuAABqAAAsAzSVAzLRAABQAzNXAAAwAzRbAzQfAABGAAC6AABaAzaRAzVXAABEAzZfAzYbAABGAABaAACwAAAsAAAEA0CJAzvRAzgVAABQAzodAznXAzkfAACEAzmbAABuAADkAAA4AzuXAztfAzsbAAB2AABaAAAOAAA4Az5dAz4XAz3VAz0fAACwAz2bAABuAADkAAAsAADeA0BfA0AVAz_XAz-bAAByAABaAADeAAAsAAAOAAAEAAAGA72PA4ZXA2OfA03VA0KdAACwA0MNAAAwA0ibA0PJAABGA0ZLA0STAAB8A0YBA0VDAADkA0XRAAB2AAD2AAAIA0hDA0gBA0dRAAB2A0fTAACUAAASAAAIAAAGA02JA0tLA0mTAAB8A0sBA0pDAAAEA0rRAABEAABwAABaA01DA00BA0xRAABEA0zTAACYAABIAABaAAAGAABuA1fRA06JAABEA1QNA09dAAAKA1HTA1ALAAB8A1CbAAB2A1GBA1FDAABgAAC0AABaA1PDA1KbAAB2A1OBA1NLAADeAACQAABaAAA6A1YLA1TTAAB8A1XBA1WDAADeAAA6AAAIA1eDA1dBA1cTAABgAABKAAAIAAAGA13TA1uNA1jdAAAKA1tbA1mLAAB8A1sBA1pDAACUA1rJAABGAADMAAAsAABMA12JA1xLAAB8A11BA10DAACYAAAGAAAsAABQA2FNA16dAAAKA2EDA2DbA2CBA1_JAABGA2BLAADkAAASAAAsAABMAAA6A2NDA2MJA2LBA2KLAAAEAABKAAAsAABQAAA6A4YdA3DNA2SVAAAwA2qRA2VbAADSA2plA2YJAABEA2iLA2bnAAAMA2hBA2eDAADeA2gTAAB8AAA6AABkA2oBA2nDA2mTAABgAAEiAACqAABkAAAeA3CbA25TA24BA2vDAAEgA23lA2ynAAAMA20JAABuA22LAAB8AADMAAAeAAAsA3BDA3ABA29JAABuA2_LAACGAAASAAAsAAA6AACKA31VA3cLA3RJA3ITAAB8A3KbAACOA3QBA3NDAAAEA3PRAABEAABmAABkA3TTAAB8A3bbA3WRAABMA3aDA3ZBAAEQAAAIAAD2AACsA3qJA3fbAACOA3plA3iRAABEA3oTA3nBA3mDAACYAAAGAABkAAC-AAAeA30DA3zbA3yBA3vRAABMA3xTAACeAAASAAAIAACsAAAGA4FRA34JAABEA4ADA3_BA38LAADeA3-TAABgAABKAAAIA4ELA4DTAAB8AAA6AAAGA4PTA4ILAAB8A4ODA4NBA4MJAACYAABQAAAsAAAGA4XDA4WLA4VBA4UJAAAEAABQAAAsAABKAAA6AAAAA6TfA6SVA5JNA4edAAAKA40RA4hbAAC2A4jJAABQA4tLA4snA4nTAABKA4rBA4qDAAB-AABiAABaAAACA4zBA4yDA4xTAABgAAEaAAC0AABaA5IbA5HBA4-DA45LAADkA47JAABGA49TAAESAAASA5GnA5FTA5CLAABKA5EJAABGAACkAABiAAACAABUAABWA5zLA5gJA5VdA5OTAACSA5QRAADIA5UBA5TDAAAEAABiAABUA5XbAABGA5fRA5aTAAASA5eBA5dDAAAEAABiAABaAABWA5yRA5pdA5kTAACSA5oBA5nDAAEYAABiAAAIA5xbA5sTAACyA5wBA5vDAADkAABiAAAIAABuAACmA6JJA5-dA53RAADIA59TA58BA57DAACcAAAGAABUAADAA6AbAABGA6IRA6HDA6GBA6FTAABgAADAAABaAAAGAABWA6RRA6QDA6PBA6OTAABgAADAAAAIAAAGAACmAAB4A71dA70VA7DNA6ubA6ZRAABMA6lTA6cnAAAMA6kBA6fDAACeA6hJAABuA6jLAABKAACkAABUA6tBA6sDA6pJAABuA6rLAACGAAASAABiAABUA7CRA65TA6yLAABKA64BA61DAABgA63JAABQAACqAABkA7BBA7ADA69JAABQA6_LAAB-AACMAABiAABkAAB2A7hTA7SRA7LLA7IJAAASA7KbAABMAACsA7RDA7OBAABgA7QbAABMAABkAAAGA7gJA7XLA7WbAACQAAB2A7flA7eBA7dDA7cbAACeAAB2AAAGAABUAAAeAACmA7zLA7sRA7lbAABMA7rBA7qDA7pJAAAEAACsAABiAABkA7yDA7xBA7wJAAAEAACmAABUAABiAADAAAB4AAAABAONA-RVA9GdA8fJA78RAABQA8SXA7_fAACwA8JLA8CbAABuA8IBA8FDAAAEA8HTAABKAABmAABkA8RDA8MbAABuA8QBA8PTAACaAACyAABkAAA2A8eBA8ZDA8WLAAAEA8YTAACaAAB8A8dLA8cTAABKAABiAAA2AABUA83XA8ifAACwA82bA8tLA8sBA8nDAACGA8pRAABMA8rTAABKAABsAABYA81DA80BA8xRAABMA8zTAACeAAASAABYAAA2AABGA9FRA9EBA8_LA88DAAB-A8-TAABKAABiA9DDA9CTAABgAAB8AAA2AABYAABEA-QfA9rJA9KRAABQA9eXA9VLA9OTAABKA9QbAAByA9UBA9TDAAAEAABwAABaA9dDA9YbAAByA9cBA9bTAACaAAEEAABaAAA2A9qBA9lDA9iLAAAEA9kTAACaAAB8A9pLA9oTAABKAABiAAA2AABUA9_LA9-BA93XA9wTAABKA92bA9zDAAEGA91RAAB2AABsAAB0A99RA96DAAB-A98TAABKAABiAABEAABYA-PDA-OBA-JXA-IbA-FRAAB2A-HTAACUAAASAAB0A-NRA-MTAABgAAB8AABEAABYAAA2AAAAA_fdA_eXA-_JA-ofA-fLA-YTAAB6A-aRAACEA-eBA-dDAAAEAAA6AAAsA-hRAACEA-nTA-mBA-lDAACWAAA2AAAsAACAA-qbAABuA-2LA-1RA-0lA-zBA-wDAAAEA-yTAAASAAA6AABkAAAeAACKA--TA-9DA-8RA-7BAABgAABkAACKAAA2AACAA_VLA_KfA_JRA_ETAAB6A_IBA_HDAACCAAA6AABYAACIA_URA_TBA_SbA_PDAACGA_RTAABIAAA6AABGAABYAACIA_dTA_cDA_bBA_aRAABgAACIAABYAAA2AACAAAB4BANfBAMXA_7TA_wRA_lbAAB2A_vJA_oLAAASA_unA_tBA_sDAABgAAA2AABaAAACAAB0A_6JA_5bA_0LAACMA_4DA_3BAACUAAAsAAA2AABMAACIBALLBAKDBAFJBAABAAAEBAERBADbAAB2AABaAAAsBAJRBAIbAAB2AAB0AACIAAA6AACAAAB4AAAAAABS"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0262


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0262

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0262


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0262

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0262


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0262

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0262


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0262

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0262


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0262

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0262
