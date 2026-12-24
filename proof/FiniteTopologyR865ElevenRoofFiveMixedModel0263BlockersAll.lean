module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0263

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1536, 960, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 130, 132, 136, 144, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [68], [130], [132], [72], [258], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49318, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨816, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨85, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295104, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49258, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨771, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨153, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨295018, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1632, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3178, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44131, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44112, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50698, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50490, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41018, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2448, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297296, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1285, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨1481, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨43568, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50441, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540684, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50576, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2668, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨2570, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨50595, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2396, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨50835, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨854, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41738, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27792, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨41052, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨26160, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨2720, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨26115, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨40969, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2707, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨2313, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨2362, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨24581, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨24656, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1360, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨41104, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3221, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1589, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨3264, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨1542, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨1619, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨49241, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3238, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨937, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨50025, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51808, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1334, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨2617, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨51536, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27811, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨24675, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1379, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨922, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41836, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41888, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24630, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨3084, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨51510, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51718, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25350, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27286, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨42432, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42252, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543056, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1708, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨24732, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨296608, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42661, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44037, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50010, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1436, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨540864, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2758, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨27331, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨41157, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297568, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨43621, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297478, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43523, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295078, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41123, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51795, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25516, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨25440, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26892, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨51461, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27072, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨540838, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27046, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨2467, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨2501, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨42586, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1738, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨3161, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨50070, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨869, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨50085, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42691, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26266, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨27706, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27657, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨27241, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨43606, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27196, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨42556, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24777, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨44086, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51765, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25546, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨42406, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41926, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50745, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42346, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49301, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26281, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨540778, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26986, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨51555, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AeyNALPPAE4fAAFdAAAGACJVAAwFAAJXAAByAALHAAAuAAfBAAWDAAPLAAAEAARRAAA0AATJAAAOAAVTAAB0AAAMAAYRAAA0AAaJAAAOAAeLAAdTAAAaAABEAABkAAvRAAoDAAjLAAAEAAlJAABqAAnTAAB0AACEAAqJAABqAAuLAAtTAAAaAABEAAACAABiAAyXAAByABeHABJbAA-DAA3LAAAKAA5TAADgAA7JAABsAA9RAACiAAAMABARAACiABCBAABeABITABFLAAAaABHJAABsAAACAAAUABdBABUDABNLAAAKABPJAAAWABRRAAA2ABTTAADgAAAMABWRAAA2ABcTABZLAAAaABbJAAAWAACWAACeAABmAB0RABhbAACiABrTABkLAAAaABqBABnDAAAUABpJAABqAACWAABmABtJAABqABzLAByBABxDAACMAABEAABmAAD2ACIbAB_TAB-BAB5DAADqAB7LAAAaAB9JAABsAABkAABiACHBACGDACDJAABsACFLAADIAAAMAABEAABiAADQADlFAC4bACNHAAAuACjXACYTACRDAAC4ACTLAABaACVJAABsACXBAAC8AAACACaRAAAyACcBAAC8ACiDACfLAAAEAChJAABsAAAMAAAUAClBAAC8ACvDACoLAAAEACqJAABsACuRACtTAAEEAACEAABiACxJAABsAC3LAC2RAC1TAACUAABEAABiAAACAC6HAAAuADQXADPRADGTAC_DAAC4ADBJAAAsADDLAABaADFBAADcAAACADIJAAAsADOLADLDAAAEADNBAADcAABcAABYAABWADkBADbDADULAAAEADWJAAAOADaRADZTAAAUAABYAABWADdJAAAOADjLADiRADhTAADmAABEAABWAADuAADwAEPbAD4HADpBAABeAD3RADsJAABsADyLADvTAACUADxDAAAKAAB0AD2DAD1TAABQAABwAAACAAA0AEOXAD7RAAAyAEFTAD-LAABaAEEBAEBDAADEAEDJAABsAACCAAA0AENBAEMDAEJJAABsAELLAADIAAAMAAB0AAA0AACYAE3RAEkXAETJAAAsAEdLAEWTAABaAEcDAEZHAAAKAEbBAADaAABmAAB0AEjBAEiDAEhTAAAUAABYAACWAABmAE2HAE1BAEuDAEpLAAAKAErJAAAWAEtTAAAUAABYAEwJAAAWAE0LAEzTAAB8AAB0AACWAABmAACYAABWAHaXAFfHAE8FAAAuAE-VAAByAFORAFBBAABiAFDJAAAsAFJDAFGLAAAKAFITAABEAABwAFNLAFMTAABaAAB0AAACAFeBAFXDAFSLAAAKAFUJAAAWAFWTAABEAAAMAFZJAAAWAFdLAFcTAABaAAB0AACCAAA0AGxdAFiVAAByAGKFAF3bAFmRAADUAFuDAFpLAAAEAFrJAABoAFtTAAC4AAAMAFwBAABmAFyJAABoAF2LAF1TAABaAAAUAAACAGJBAF6RAADcAGCDAF9LAAAEAF_JAAAOAGBTAAC4AAAMAGEJAAAOAGILAGHTAABaAABQAAAqAABeAGeRAGNJAAAsAGPbAADUAGXLAGWBAGTDAADaAGVTAABaAAB0AABeAGdBAGcDAGbTAAAUAAD4AAAqAABeAGwbAGvBAGoDAGjJAABoAGlLAACKAGnTAAC6AAAMAGqJAABoAGuLAGtTAABaAAB0AACCAAA0AACkAHZFAG0VAAByAHGBAG3RAADcAG_DAG6JAAAOAG8LAAAEAG-TAAC4AAAMAHFTAHCJAAAOAHELAABaAAAmAAAkAHQDAHPRAHKTAAC4AHMJAAAsAHOLAAAEAAEGAAA6AHYTAHXRAHUJAAAsAHWLAABaAAACAAA6AAAkAAAAAJWHAHdFAAAuAIlVAH8RAHpTAHiBAAA2AHkDAADgAHmJAABqAHoLAAAaAAACAHrBAAA2AH1dAHubAABWAH0DAHxLAAAKAHzJAABqAAA4AADEAH7DAH4JAABqAH6LAAAKAAD-AACcAISTAIJdAIIbAIBDAADgAIDBAAD6AIFJAABoAIHLAAAaAAACAAAyAIRBAIMDAADgAIOJAAAWAIQLAAAaAACaAADSAIeDAIVLAAAKAIdJAIYBAAAWAIcdAIbbAABoAAAyAADSAAAMAIkdAIjBAIibAAD6AAAyAAAUAACcAJVdAI-BAIzDAIqLAAAKAIsbAAD6AIuJAAAWAIyRAIxTAAAUAAA4AAAyAI1bAAD6AI3JAAAWAI9LAI8TAI7RAAB8AAAyAAB0AAD8AJKDAJJbAJCLAAAKAJEJAABoAJIRAJHTAAEAAABwAAA0AACwAJUTAJTbAJOJAABoAJSLAJRRAADOAAA0AAACAACwAAB0AAAoAKmdAKBbAJqFAJbBAABmAJpRAJeJAABoAJkDAJhLAAAEAJjTAACeAACEAJoLAJnTAADOAABEAAACAABiAKAVAJtRAABWAJ3TAJ2BAJxDAABcAJzJAABoAJ1LAAAaAABkAABiAJ_DAJ-BAJ7JAABoAJ9LAACKAAAMAABiAABEAACYAKlBAKkRAKTFAKMDAKHLAAAEAKJJAAAOAKLTAAAUAAA4AKOJAAAOAKSLAKRTAADmAABEAAAqAKjVAKcDAKXJAABqAKZLAACMAKbTAAAUAAA4AKiTAKfJAABqAKhLAAAaAAAqAABEAACYAAAyAABeALOVALNFAK6BAKrRAAA0AKzDAKuJAAAOAKwLAAAEAKyTAAB0AAAMAK5TAK2JAAAOAK4LAAAaAABkAABEALEDALDRAK-JAABqALALAAAEALCTAAB0AACEAABiALMTALLRALIJAABqALKLAAAaAAACAABiAABEAAAAAAAoAU_JAPILAMlDALUFAAAEAL8HALXBAAACALpdALafAAASALiVALdXAAAeALfRAABqALhbAABoAAAyALoRALlXAABkALnbAABoAACwAAA0ALzVALsXAAAeALuRAABqALyfALxbAAAqAABmAADSAL3XAL2RAABkAAA0AL7fAL6bAAAqAABmAAAoAL-BAAACAMSdAMJVAMCRAABqAMIXAMFfAAAoAMHbAABoAABeAABiAMRRAMQXAMNfAACGAMPbAABoAABeAACYAAA0AMcVAMVRAABqAMbXAMafAMZbAAAiAABmAAAAAABiAMkXAMjRAMifAMhbAAAyAABmAAAAAAA0AACYAN1TAMoRAAAMAMqVAAAaANOXAM7FAMuHAABCAM0fAMxbAAA4AMzdAACAAABWAM2BAAAOAM6bAM5dAABoAAA6AABeANFdAM-fAACAANEBANBHAACEANDbAABoAACkAAA0ANNBANIHAACEANMfANLbAAA4AABWAAAAAAA0ANidANZFANSBAAAOANYHANVfAAAAANXbAABoAAAyAABiANhHANgBANdfAAB4ANfbAABoAAAyAAA0AACYANsFANrfANmBAAAOANqHANpbAABUAABWAABiAAAoAN0HANzfANyBANxbAABeAABWAAA0AAAoAACYAOdFAN4BAAAOAOKHAOJRAN8XAABKAN-VAABqAOEdAOBfAAAAAODbAABoAADEAOIfAOHbAABUAABcAAAoAAAUAOcRAObXAOUfAOPVAABqAORdAACGAOTbAAAyAABcAOWVAABqAOadAOZbAABoAABeAAAkAABEAAAUAPHVAO2XAOrdAOiRAABqAOkfAAAoAOqBAOnHAADiAOpbAABoAABQAAAUAOtRAABqAO1bAOwfAAAiAO0HAOzBAADiAAAUAAAAAACeAO4RAABqAPGHAPBfAPABAO9bAABeAO_dAAB4AACeAAAUAPFbAPEdAABoAACcAAAyAABEAAB0ARCFAQXHAPqXAPVfAPOdAAAAAPQVAACYAPSRAABKAPUbAABUAABWAPXVAACYAPZRAABKAPjdAPcbAABoAPiTAPfBAAAOAPhDAABEAADIAACUAPpTAPmBAAAOAPoDAABEAABGAABIAQAfAPtdAAAAAPvBAAAOAP3VAPyRAABqAP2DAP1TAAB0AABaAADaAP5bAABUAP_DAP-RAP9TAABOAABaAABWAACIAQKVAQDRAABqAQFBAAAOAQJDAQITAAB0AABaAADaAQWdAQNbAABoAQVTAQQBAAAOAQUDAQTRAABOAAAyAADIAABaAAAoAQZBAAAOAQtRAQsDAQdTAABOAQfVAABqAQrXAQmfAQjdAACGAQlbAAAyAAEMAQqdAQpbAABoAABeAABIAABaAAAKARBTARADAQ_XAQ4fAQzVAAB0AQ1bAAD0AQ3dAACcAABWAQ6VAAB0AQ-bAQ9dAABoAAA6AABeAABiAAAKAAB8ASwVARvdARYXARHfAAAoARJRAABqARLbAABoARTDARSTARPHAABEARRBAAB2AABeAACUARXHARWBAADiAADIAAAKARaRAABqARuTARlDAReBAAB2ARkHARhbAABoARjfAAAkAAAyAABiARtBARsHARpfAAB4ARrbAABoAAAyAAAKAADaAABaASbDASIHAR9XAR0BAADiAR8bAR3fAAAiAR5RAABqAR7TAABEAADoAABmASHTASABAAB2ASCRAABqASGbASFfAADeAADSAABmAABaASKRAABqASUBASNTAAB2ASTbASSXASRfAAAiAAAAAABaAADMASafASZXASYbAAAiAABmAABiAAAAASvfASmXASlHASgRAABqASiBAADiASkbAAAiAABmAAAKASuHASpRAABqAStBASsbAABeAADYAADaAAAKAAAIAUAdATpXATMRAS1fAACGATFDAS-TAS5HAABEAS7BAAAUAS9bAABoAABeATEHATBBAABiATDbAABoAACuAACoATLHATIBAABiATKbAABoAADIAAAKATgTATXDATWBATRfAADKATTHAABEATVbAABoAACkAAA0ATZbAABoATffATeHATdBAAB4AAA0AAAKAAECAToHATnBATkfAAB4ATmbAABoAACUAAA0AACoAT_HAT0fATtBAAB4ATzDATyRATxTAACyAABaAAA0AAB6AT-DAT3bAABoAT9TAT8BAT7RAAAUAAAyAACwAABaAAB6AACYAU2fAUfHAUOXAUJRAUGBAABiAUIbAAAyAABmAUNBAUMbAABeAABWAAA0AUeDAUXBAUWTAUTRAAAUAUVbAABeAABWAABaAUdRAUcTAUbbAABQAABmAABaAAA0AAB6AU1XAUqRAUpDAUoTAUlBAAAUAUnbAAAyAABmAACoAAAKAU0TAUznAUyBAUxDAUwbAADEAABWAAAKAAA0AAA8AACoAACYAU-DAU9HAU8XAU7TAABEAABIAAAoAAAAAAAIAaxLAY4HAXJXAWIfAVNdAVGDAAASAVIFAAAAAVKVAAAoAVMTAACAAAB0AVfVAVQDAAAeAVSFAACYAVUTAAAaAVaBAVXRAABiAVZbAABeAACeAVeRAVdbAAAyAABmAAAUAVvTAViFAABCAVqBAVlDAABEAVnRAABiAVpbAABeAABWAVuRAVtbAAAyAABmAAA0AV9DAVyFAAAEAV4BAV1RAABiAV3bAABeAABWAV8RAV7bAAAyAABmAAA0AWDBAWARAABiAWCbAABeAABWAWHRAWGbAAAyAABcAAAUAWgFAWLVAACYAWXdAWWbAWPDAAAEAWRBAABmAWTRAADQAWVTAABCAAAUAABsAWfRAWaTAABCAWcBAABiAWeDAAAEAABMAAA-AW-dAWtVAWsbAWlDAAAeAWnBAADwAWpRAABWAWrTAAAaAAAUAABsAW1DAW0bAWxBAACKAWzRAAEQAAA0AABsAW9TAW8bAW5BAADyAW7RAADOAAA0AABsAAB0AXIBAXBRAABiAXHVAXEDAAAeAXGTAAAaAADkAAA-AAEKAYHfAXeDAXNdAAASAXXVAXWRAXRFAAAEAXTBAACMAXVbAAEIAABmAAAsAXdbAXaFAAAEAXcBAABeAABuAABSAXwFAXhdAAAAAXvRAXoVAXlBAAA0AXnTAAAaAABgAXubAXrBAABeAXtTAACSAABgAABSAAAsAYCBAYBRAX6VAX1dAAA6AX3TAAAaAX5bAABeAACgAYATAX9dAAB-AX_bAABeAABSAAB0AAAsAYGVAYFTAAAaAABgAABuAYfVAYeRAYLTAAAaAYVDAYOFAAAEAYQBAACMAYUdAYTbAABWAABsAAEKAYZFAYYBAAA0AABgAYdbAYcdAABWAACcAABsAAAsAY3dAYsFAYrbAYkDAAAEAYmBAABmAYqRAYpTAADOAABgAAAsAABsAY2BAY1bAYwDAACKAY0TAYzRAADOAAAsAAB0AABsAABuAAAoAZiFAZhBAY8DAAAEAZQTAY_RAADmAZPXAZIfAZDVAAAaAZFbAADAAZHdAACAAABWAZKVAAAaAZObAZNdAABmAAA-AABsAAAsAZgRAZTVAAA0AZfXAZabAZXdAABmAZZfAAAyAAAkAZedAZdfAADSAABsAADsAABEAACOAAAWAaQdAZ7VAZyXAZnfAAAoAZxbAZwBAZrDAACKAZtRAABWAZvTAAAaAACOAAAWAABsAZ6RAZ1TAAAaAZ5BAZ4DAACMAABEAAAWAAAsAaPXAaORAaFfAaATAACAAaEBAaDDAAESAAB0AAAWAaNbAaMBAaJDAACKAaLTAADOAAB0AAAWAABsAAC0AACYAaoVAanfAaeXAadbAacBAaXDAAAgAaZTAAAaAabRAAAyAACOAAAWAACqAamRAalBAaiDAACMAakTAAAaAABEAAAWAAAsAAAAAawXAavfAaubAatRAAAyAAC0AACqAAAAAACYAddDAcKTAbjXAa2HAABEAbOfAbDFAbCBAa7VAAB0Aa9RAAAUAa_bAADEAbBdAACcAABWAAAWAbNBAbGbAADEAbMdAbJVAAAoAbLRAAAUAAC0AACqAAAWAbiBAbZFAbSVAAB0AbURAAAUAbYbAbXdAABmAAA-AABsAbhdAbcRAAAUAbgVAbfbAABcAABsAAC0AAAAAAAWAcJRAb2VAbnBAAAUAbpFAAB0Ab1HAbwbAbtdAABWAbvfAABQAAEKAb0dAbzfAAAkAABsAABmAAAWAb4BAAAUAcIFAcBdAcAHAb9fAAAAAb_bAACeAABsAAAWAcHbAcGfAcFHAABQAAAWAAAoAABSAABuAAAsAdcXAczVAcyRAcffAcQdAAAoAcYHAcTFAACYAcVBAABiAcXbAAAyAABmAccFAcbBAAA0AAAWAcebAAAyAACqAcpHAciFAACYAckBAABiAcodAcnbAABWAABsAAEKAcxBAcsFAAA0AcwdAcvbAABWAABsAAAAAAAWAAAMAdbRAdIfAc_HAc4BAABiAc-FAc7dAAAAAc9bAAAyAABYAABwAdHFAdGBAdDbAAAyAdFdAADSAABYAAAWAACoAdSHAdRdAdOFAdNbAADQAABsAdQBAABiAABwAABIAdaFAdZBAdYbAdXdAABmAABIAABsAAAWAACoAAAMAABaAexHAeEFAeDBAdwXAdjVAACYAdpdAdmfAAAAAdobAABmAABsAdrRAABiAdvfAdubAABeAABWAAA-Ad6fAdzdAAAAAd5RAd2VAAA0Ad4bAABeAABSAAAsAeCbAd9dAABmAeBVAeARAAA0AAAsAAAoAABsAAACAecfAeRXAeQBAeJRAABiAePVAeMdAAAoAeObAABeAACWAACCAAACAebBAeaVAeZRAeWdAAA6AeYbAABeAACWAAAsAAB6AAACAewdAenXAemBAehRAABiAelVAekbAADwAABsAACCAAACAevVAeuTAetRAesbAABWAABsAAAsAABaAAB6AAAIAAAKAyWPAonJAi2LAgLDAe4HAAAKAfmFAfPfAe8dAAAIAfGXAe_VAAB6AfBTAABaAfDRAAAsAfFbAABsAABWAfIBAAACAfORAfLVAACCAfNbAABsAADwAABiAfbXAfSBAAACAfUVAAB6AfWRAAAsAfadAfZbAACWAABeAAA6AfdBAAACAflRAfgVAACCAfkdAfjbAACWAABeAAAoAABiAfoBAAACAf8XAfzfAfsbAABsAfydAfvVAAAoAfxRAAAsAAA0AABmAf7dAf2RAAAsAf6VAf5bAABSAABeAAA0AAAAAgKVAgFdAgERAgBfAAA-AgDbAABWAABeAABiAgJfAgIbAABsAABmAAAAAACYAhfTAgOXAABaAg4VAgRRAAAMAglfAgcHAgVFAACoAgXBAAAWAgZbAABsAgbdAABIAABmAgedAABIAgiFAghBAABwAABiAgkbAABsAADQAgvHAgoFAACoAgqBAAAWAgubAgtdAABYAADSAAAyAg3BAgyFAABwAg2dAg1bAABYAAAyAAAAAABiAg6RAAAMAhOfAhFHAg-BAAAWAhEFAhBdAAAAAhDbAABsAABWAAA0AhNFAhMBAhJdAAEKAhLbAABsAABWAABiAACYAhedAhXHAhUFAhTbAACqAAAyAhWBAAAWAAA0AhdFAhcBAhbbAABmAAAyAABiAACYAAAoAiHXAhiRAAAsAh2VAh1BAhmFAABuAhudAhpbAABSAhrfAAAoAhtHAAAWAABQAhwHAAAWAh0fAhzbAABsAACeAAAAAAAUAiGBAiFFAh6HAAAWAiAbAh9dAABmAh_fAABsAAAkAiEdAiDfAAEKAABQAABWAAB0AAAUAi1HAiefAiLBAAAWAiVFAiOdAAAAAiURAiRVAAC0AiTbAABsAABcAAAUAidVAicRAiZbAABsAibdAAA-AABmAAAUAAB0AiqFAihBAAAWAipbAikdAACqAioVAinRAAC0AAAUAAAoAADEAisBAAAWAi0VAizRAiybAixdAABWAACcAADEAAAUAAB0AABEAkwHAkHFAjadAjDVAi8XAACYAi-fAAAAAjAbAACqAjCRAAC0AAAyAjFfAAAAAjPXAjIRAAAsAjKBAAAWAjODAjNTAABEAAAaAACMAjRbAACqAjTBAAAWAjZDAjYTAjXRAACOAAAyAAAaAAAgAjwVAjdXAACYAjfRAAC0AjpfAjibAABsAjkBAAAWAjoDAjnTAAB0AADOAACKAjvTAjsBAAAWAjuDAAB0AAESAACAAj6XAjzRAAAsAj5TAj2BAAAWAj4DAABEAACMAAAaAkGfAj9bAABsAj_BAAAWAkFDAkERAkDTAACOAAAaAABWAACKAAAoAkJBAAAWAkvDAkcTAkNRAACOAkbVAkQXAABEAkWbAkTdAADsAkVfAABsAADSAkadAkZfAAAkAAAyAABmAAA0AkuRAkfXAAAsAknfAkmVAkjbAABsAkldAAA-AABmAAAaAktVAksbAkrdAABWAACAAADAAAAaAADmAAAEAmgXAljfAlMVAk1dAAAoAlBFAk4BAABuAk6bAABsAlADAk9TAAB0Ak_RAAAsAADOAACKAlDbAABsAlLDAlKBAlHRAAAsAlJTAABgAADOAABmAAAEAlORAAAsAliTAlZDAlWFAlTbAABsAlVdAACcAABWAlYBAABgAAA0AlhFAlgBAlddAAEKAlfbAABsAABWAACMAAAEAAAaAmNDAl8FAlrBAloVAABuAlqTAABgAAAaAltRAAAsAl1VAlwTAAB0Al0dAlzbAABSAABeAAB-Al7dAl6TAl5bAACgAABeAAAaAAA6AmMdAl_RAAAsAmHVAmCbAABSAmGBAmFTAABgAACSAABeAmLBAmKTAABgAAAaAAA0AAAAAmfdAmWVAmRbAABSAmVFAmUBAABuAABeAAAEAmYRAAAsAmeFAmdBAmcbAABmAAEIAACMAAAEAAASAnifAnLFAmudAmlBAAEKAmtRAmoVAAA-AmsDAmrTAADkAAAaAAAeAABiAnAVAm5DAmyTAAB0Am0bAABsAm4BAm3RAAA0AADOAADyAm7bAABsAm_BAm-RAAA0AAEQAACKAnCbAABsAnKDAnJBAnIRAnHTAAAUAAAaAABWAADwAAAeAnhVAnWdAnPRAAA-AnVTAnUBAnTDAABMAAAEAABiAABCAnYbAABsAngDAnfBAneRAndTAAAUAABCAADQAABmAAAEAACYAoedAoNVAn-TAnxDAnsBAnpRAAAUAnrbAABcAAAyAnwRAnvbAABWAABeAABiAn9FAn4BAn1RAAA0An3bAABmAAAyAn8RAn7bAABWAABeAABiAAAEAoMFAoFBAoCRAAA0AoEbAABmAAAyAoLDAoKRAoJbAABWAABeAABiAABEAABCAodDAocFAobTAoWBAoTRAAAUAoVbAABmAAAyAoaRAoZbAACeAABeAABiAAAaAACYAAAeAomDAolFAokVAojTAAB0AACAAAAoAAAAAAASAufLAsmFAq5VApqdAo1fAouDAAAIAowHAAAAAoyXAAAoAo0TAABIAABEApNHAo4XAACYApERAo7TAACoAo9nAAA8Ao_BAAA0ApBDAAAKApDbAABWAADEApGDAAAKApITAACoApMBApLbAABmAAAyAAAUApfXApQDAAB6ApYBApTRAAA0ApVTAABaApXbAABmAABQApaTAABaApeRApdbAABWAABeAAAUAplRApiBAAA0ApkbAABWAABeAppBApobAABmAAAyAABiAqCXAptHAACYAp5fApwDAAB6Ap4bApzTAABaAp1BAACwAp3RAAAyAAAUAABoAqBBAp8DAAB6Ap-RAAA0AqATAABaAACyAAB4AqgRAqNTAqGHAACoAqIBAAA0AqMfAqLbAACUAABoAAB4AqXDAqWbAqRfAAECAqTHAAAKAqVBAAA0AAB4AABoAqZBAAA0AqffAqeHAqdbAACkAABoAABEAADKAq4fAqpDAqkHAAAKAqoBAqnbAADIAABoAABiAqxTAqsHAACoAqwBAqvbAACuAABoAABiAq3HAq2BAq1bAABeAABoAAAUAABEAACGAr7dArQDAq9fAAAIArHXArAHAAAKArGRArDBAADaArFbAADYAABeAABqArJHAAAKArPRArOBArNbAABmAAAiAADiAABqArkHArjRAraBArVfAAAAArXXAABiArZbAABmAAAiAriTArdbAADMArfXAABaArhfAAAAAAAiAAB2AABqArwXArnTAABaArvBAruRArrbAABmArtfAADSAADeAABqAAB2Ar6BArzbAABmAr5fAr4RAr3TAADoAABEAABqAAAiAADiAsTXAsSRAr_TAABaAsJDAsCBAADaAsEHAAAKAsIfAsHbAAAyAABoAAB4AsRBAsMHAABiAsQbAsPfAAAyAAAkAABoAAB2AABqAslfAskRAsjbAscDAsZHAAAKAsbBAADIAADiAseTAACUAsiHAshBAABeAAB2AABEAABoAABqAAAoAtSHAtRBAs-RAsrTAAB8AstDAAAKAsvXAABiAs3fAs2VAszbAABeAs1dAAA6AABoAAB0As9VAs8bAs7dAABWAACcAAD0AAB0AtADAAAKAtQTAtPVAtEXAABaAtKfAtHdAABIAtJbAABeAABoAtOdAtNbAAEMAAAyAACGAABqAABOAAAOAuAXAtrfAtiVAtXdAAAoAthbAtaTAABaAtgBAtdDAADIAtfRAAAyAABOAAAOAABoAtqRAtpBAtmDAADaAtoTAABaAAB0AAAOAABqAt_dAt-BAt3VAt2bAtxDAACIAtzRAABWAt1TAABaAABOAABUAt9RAt6DAADaAt8TAABaAAB0AABqAAAOAAAAAuWfAuVVAuURAuLdAuGTAABIAuKBAuJDAABGAABEAAAOAuTbAuOTAACUAuSBAuRDAADIAABEAAAOAABoAABKAACYAuedAudVAucRAubbAABWAABUAABKAACYAAAAAxDDAv0TAvNFAukVAAB0Au2XAu1RAuoHAABEAuufAurbAAAyAutdAACcAABoAuwBAAAUAu0bAuzdAACeAAB4AABeAABqAvCdAvBRAu6bAACeAvAfAu9HAAAAAu_BAAAUAADiAAAiAABqAvMRAvLfAvGBAAAUAvKHAvJbAABQAABoAADiAAAoAABqAvzBAviHAvRRAAAUAvTXAABEAvbfAvaVAvXdAAAkAvZbAABeAABoAABqAvhVAvgdAvfbAABcAAAyAACGAABqAvkRAAAUAvyXAvxVAvsdAvpfAAAoAvrbAABcAABUAvwfAvvbAADEAABoAAAAAABqAABKAAAOAxCRAxBVAweXAwLdAwCFAv7HAACYAv9fAAAoAv_BAAA0AwBbAABWAABeAwEfAAAoAwKBAwHHAABiAwJbAABWAABUAAAOAwVFAwOHAACYAwQBAAA0AwUfAwTbAAAyAABoAAB4AwdBAwYHAABiAwcfAwbbAAAyAABoAAAAAAAOAwyFAwpdAwiBAAA0AwoHAwlfAAAAAwnbAABWAAA4AACEAwxfAwsBAAA0AwwHAwvbAACkAABoAACEAACAAxAHAw7fAw6BAw3bAABeAw5dAAA6AABoAAAOAw_bAw-dAABWAACAAAA4AABCAAAaAAAMAyVFAxuHAxtBAxadAxRVAxKXAACYAxMRAAA0AxOfAAAAAxQbAABmAAAyAxZRAxUXAABiAxWfAAAAAxYbAABmAAAiAABqAxkVAxdRAAA0AxfXAACYAxjfAxibAABeAABoAACGAxsRAxnXAABiAxrfAxqbAABeAABoAAAoAABqAAACAyUBAyDdAx6VAx3XAx0fAAAoAx2bAABmAAAqAx5RAAA0AABkAyCXAyBRAx-fAADSAyAbAABmAAAqAABqAAAeAyTfAyMVAyHRAAA0AyLXAyKbAACwAABoAABkAySXAyRRAyQbAAAyAABoAABqAAAeAAASAAACAAAEA4ufA2NXA0SHAzDdAycVAAAoAyeFAAAAAyyBAypDAyiTAABEAykRAABiAyoJAynLAAACAAAaAABqAyrRAABiAyxJAywLAyvTAACEAAB0AAAEAABqAzCRAy7DAy2TAABEAy6JAy5LAABkAAAaAAAOAzBJAzALAy_TAAAMAAB0AAAEAAAOAAA0AzpbAzGBAABeAzIRAAAyAzaFAzLVAACYAzTDAzOTAABEAzSJAzRLAAAqAAAaAABqAzZJAzYLAzXTAAA4AAAUAACMAABqAziDAzhJAzeLAAAqAzgTAABEAADmAAAOAzoLAznJAzmTAAA4AAAUAAAOAAAEA0BFAzsVAACYA0ARAz3TAzwDAABEAzyBAABiAz2JAz1LAAAMAACKAABoAz5BAABiAz_DAz-JAz9LAABkAAAaAABoAABcAABWA0RBA0ERAABiA0QJA0LDA0ILAAACA0KTAABEAADOA0PLA0OTAACEAACeAAAEAABoAABmA2MFA1FVA0WdAAAoA0uBA0jDA0aTAAB0A0cbAACwA0iJA0fLAAACA0hRAAA0AADOAABoA0lbAACwA0tLA0sJA0pRAAA0A0rTAABwAAEAAABoAAAKA06DA05bA04JA0zLAAD8A01TAAB0A03RAAAyAAB8AAAWAAD6A1ELA1DbA1CJA0_RAAAyA1BTAAA4AAAUAAAWAAD6AAAKA1vRA1aTA1PDA1KdAACcA1MBAAAUA1ObAAAyAAD6A1ZLA1SJAAAMA1YBA1VdAADSA1XbAAAyAABoAAAWAAAKA1kdA1dBAADSA1jDA1iJA1hLAACaAAAaAAAWAADgA1mbAAAyA1uDA1tBA1sJA1rLAAACAAAaAABoAAD6AADgA2DTA2CBA15dA10DAACcA14JA13LAAD-AAAKAABqA2BbA18DAADEA2ALA1_JAAA4AABqAAAKAABWAAA2A2LBA2KDA2JJA2ILAAACAAAaAABqAADgAAA2AAAuA4JHA24dA2RFAAAAA23VA2mBA2dDA2WTAAAkA2YRAAA6A2cJA2bLAAACAABaAAAsA2fRAAA6A2lTA2kJA2jLAAEGAAAEAAAsAAC4A22RA2vDA2qTAAAkA2uJA2tLAAAmAABaAAAOA21JA20LA2zTAAAMAAC4AAAEAAAOAADcAAByA4IVA3hFA3ORA29bAACkA2_BAAA0A3HDA3GJA3DLAACCA3FTAAB0AABaAABoA3NJA3MLA3LTAAAMAAC6AACKAABoA3gJA3fbA3YLA3TBAABeA3VDAAAqA3XTAAD4AAAUA3aBAABeA3eDA3dTAAB0AABaAADaAADUAAAsA31bA3kBAABeA30RA3tDA3sJA3pLAAAqA3rTAABQAABaAAAOA3zLA3yJA3xTAAAMAAC4AAAOAAAEAADcA4HRA4ADA3_BA3-JA37LAAACA39TAAAUAABaAABoAABmA4GLA4FJA4ETAAAMAAC4AABoAAAEAADUAAByA4tFA4sVA4dRA4OBAAA0A4WDA4VJA4SLAACCA4UTAAB0AABaAAAWA4cLA4bJA4aTAAAMAABEAAAWAAAKA4rBA4qJA4lDA4iLAAACA4kTAAB0AABaA4pLA4oTAABwAABEAAAKAAAsAABiAAByAAAuA9idA7fVA6EFA5bbA40RAABWA5IXA43HAACYA45BAABmA5BDA5AJA49LAACWA4_TAAB0AAB8AAAWA5HLA5GJA5FTAABYAAAUAAAWAAAKA5aJA5RLA5MBAABmA5ODAACWA5QTAABYAAAUA5ZTA5UDAAB0A5YHA5XBAABmAADaAAAKAABaAAAsA5zHA5eXAACYA5yRA5pTA5iBAAA0A5kDAAB0A5oJA5nLAAAMAADIAABsA5xLA5sBAAA0A5wDA5vJAACCAABsAADEAABaAAAyA6DBA52RAAA0A6CJA59LA56DAAACA58TAABwAABQA6BTA6ADAAB0AAAKAACUAABsAABeA6ybA6xHA6cXA6JBAADwA6TDA6SJA6NLAADuA6PRAABWA6RTAABEAADmAAAOA6bLA6aJA6XRAABWA6ZTAABYAAAUAAAOAAAEA6eRAABWA6oTA6nJA6iLAABYA6mDA6lBAABcAADcAAAEAAAsA6wDA6vJA6uLA6tBAAACAADcAABaAAAsAAC4AAAuA7eHA7JXA7IBA6_DA6-JA65LAAACA67RAABiA69TAABEAACUAABsA7HLA7GJA7DRAABiA7FTAACEAAEEAABsAAAEAAC8A7VTA7URA7TBA7ODAAAUA7SLA7RJAAAMAABsAAAEAAC8AAAyA7dDA7cLA7bJA7aBAAACAAC8AABsAABaAAC4AAAuA85FA84XA8NHA74RA7lbAADQA7vTA7oBAABiA7qDAABEA7uJA7tLAAAMAADIAABsA7xBAABiA73DA72LA71JAABkAABsAAAaAADqA8MbA8DTA8CJA79LAAD2A7_BAABmA8BDAABEAACMAABqA8LLA8GBAABmA8KDA8JJAACWAABqAAAUAAAaAACiA8jbA8QBAABmA8aDA8ZRA8UTAACeA8YLA8XJAACWAAAWAAAaAAA2A8iLA8hJA8gRA8fTAAAMAADgAAA2AAAWAAAKA8vDA8uRA8tBA8oTAAAUA8sLA8rJAAACAABsAAAaAABeAACiA83LA82TA81JA80RAAAMAACiAABsAADgAAAKAAByA9hXA9gHA9NBA8-RAABiA9GDA9FJA9CLAAACA9ETAABEAAAaAABqA9MLA9LJA9KTAACEAAB0AABqAAAEA9XDA9WRA9VJA9SLAABkA9UTAABEAAAaAAAOAAA0A9fLA9eRA9dJA9cTAAAMAAB0AAAOAAA0AAAEAAAuAAByAAAG"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0263


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0263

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0263


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0263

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0263


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0263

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0263


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0263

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0263


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0263

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0263
