module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0311

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [832, 1408, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 68, 72, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 552, 560, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [72], [65], [130], [132], [136], [260], [258], [257]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540684, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295018, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540778, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786538, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨540864, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨921, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨853, ⟨[(0,6), (3,6), (1,7), (3,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1449, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨50537, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296297, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨542057, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787817, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨1381, ⟨[(0,6), (3,6), (2,7), (3,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨4361, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨2403, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨45312, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294924, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2309, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨546816, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545029, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545888, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545360, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨553216, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨250464, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40969, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791648, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52234, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52384, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786598, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨791558, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1622, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨5318, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨201414, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨330800, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨396288, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨4549, ⟨[(0,6), (3,6), (3,7), (4,7), (0,8), (4,8)], [65]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196694, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨330240, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨27651, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨41157, ⟨[(0,6), (3,6), (3,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26880, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1283, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨24581, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨42250, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨29120, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨201872, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨655370, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198144, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨41786, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589882, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨631552, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590601, ⟨[(0,6), (4,6), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨360506, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51770, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨608768, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨425994, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2614, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨592396, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3078, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨29891, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨43276, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4515, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨197379, ⟨[(0,6), (2,6), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨592956, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658444, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201107, ⟨[(0,6), (2,6), (1,7), (4,7), (0,8), (4,8), (1,10), (2,10)], [65]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨632112, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨697600, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨24675, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨225987, ⟨[(0,6), (2,6), (3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨591161, ⟨[(0,6), (4,6), (1,7), (2,7), (0,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656649, ⟨[(0,6), (4,6), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221267, ⟨[(0,6), (2,6), (1,7), (3,7), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨609328, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨674816, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨41123, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨242179, ⟨[(0,6), (2,6), (1,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237715, ⟨[(0,6), (2,6), (1,7), (4,7), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201226, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨196762, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨25952, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨199174, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨301056, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327760, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨792576, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606288, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨202902, ⟨[(2,6), (3,6), (1,7), (4,7), (3,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨329312, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨607840, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨393312, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨47109, ⟨[(0,6), (3,6), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24777, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨671840, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨6156, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨46083, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25424, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨353024, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨328453, ⟨[(0,6), (3,6), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2505, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨5130, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨199760, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨25500, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨327836, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨393388, ⟨[(3,6), (4,6), (2,7), (4,7), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨543376, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27289, ⟨[(0,6), (4,6), (1,7), (4,7), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352409, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨548873, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542985, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330137, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨417961, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨395689, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨51856, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360592, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589968, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655520, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30729, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨395824, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨196656, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨296598, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42643, ⟨[(0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨303109, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨199264, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨54278, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589916, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨431104, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25862, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨592217, ⟨[(0,6), (4,6), (1,7), (3,7), (0,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨633168, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨553987, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657769, ⟨[(0,6), (4,6), (2,7), (3,7), (0,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨698720, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨43456, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41872, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2716, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨26195, ⟨[(0,6), (2,6), (1,7), (3,7), (1,8), (2,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨655468, ⟨[(3,6), (4,6), (2,7), (3,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4700, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨4666, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨365056, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417795, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨422154, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨356666, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨352307, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨356873, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393222, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨327734, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨332300, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨298144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29034, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨44197, ⟨[(0,6), (3,6), (2,7), (4,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397914, ⟨[(2,6), (4,6), (1,7), (3,7), (1,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨856576, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨43669, ⟨[(0,6), (3,6), (1,7), (4,7), (1,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332394, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨49258, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328547, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨25398, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨545123, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6250, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨43370, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨28940, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨633443, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨630835, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨592490, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨306179, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨305408, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨201376, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨44227, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨395523, ⟨[(0,6), (2,6), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨592576, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696323, ⟨[(0,6), (2,6), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨657859, ⟨[(0,6), (2,6), (3,7), (4,7), (0,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655558, ⟨[(2,6), (3,6), (3,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365616, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨250374, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53814, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199370, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨393418, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨592986, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591370, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3274, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨632150, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [68]⟩⟩,
  .edge ⟨630869, ⟨[(0,6), (3,6), (1,7), (3,7), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨41820, ⟨[(3,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42348, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨632421, ⟨[(0,6), (3,6), (2,7), (3,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨42400, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46181, ⟨[(0,6), (3,6), (2,7), (3,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5228, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨54368, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594432, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591520, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50838, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨699397, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨660016, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨660480, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362144, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27817, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨353584, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨789664, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨353961, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨419072, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨353795, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨361994, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353690, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨1690, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨201324, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨297994, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543754, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330906, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨789514, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788058, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50778, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671750, ⟨[(3,5), (4,5), (2,6), (3,6), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨607750, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (2,8), (1,10), (4,10)], [68]⟩⟩,
  .edge ⟨632323, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49318, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788118, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329222, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨199340, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨422921, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨394832, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨29801, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨332480, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨398528, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨201820, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨398348, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨6310, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨656988, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328649, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨394697, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨394501, ⟨[(0,6), (3,6), (0,8), (2,8), (2,10), (3,10)], [65]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198995, ⟨[(0,6), (2,6), (1,7), (3,7), (0,8), (3,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨26028, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨329388, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨3244, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨394908, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨299600, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590789, ⟨[(0,6), (3,6), (3,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696421, ⟨[(0,6), (3,6), (2,7), (3,7), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656837, ⟨[(0,6), (3,6), (3,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202842, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨199836, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [72]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BHoHATHFAGYnAAFlAAAEAAHdAAACACbXABKNAALPAAASAArVAAOLAAAoAAQjAACcAAkhAATTAACOAAVDAACQAAfBAAYRAAA2AAefAAbJAAEWAAdZAADWAABWAAECAAhJAAEWAAjZAADWAABWAAmZAADWAAqTAApJAAAqAAEKAAFsABHLAAuDAAAkAAwjAAEuAAyZAADWABChAA7RAA2BAAA2AA6bAA5fAACUAAEYAAE2ABBbAA-JAAEWABATAACOAABWAAGyABGTABFJAAAqAAB0AAB4ABJZAADWAAByABgVABNjAACcABfLABQPAAH2ABYhABTTAACOABVJAACaABXZAADWAABWABaZAADWABeTABdJAAAYAADCAAHeAADOABiZAADWAB2PABpTABmhAACOABoJAAEqAADCABxLABsjAAEEABwhABvJAAEAAAHaAAB4AB1hAB0JAAEAAAAYAADKACafACZjACGTAB7DAAB2ACBRAB-BAAA2ACAbAACUAACSACFbACEBAABEAABqAABwACQbACPLACKBAABEACOJACNhAAEKAAHeAABWAAByACYRACXJACWLACVhAAEKAAHeAAByAABWAABwAAHgAABOAEpNADejACfLAAEuADLVACiDAAB2ACkZAAGmAC8RACxTACoBAACqACqJAAHoACwfACtbAACiACvhAAB4AAE8AADAAC7fAC0BAACqAC6hAC3JAAEWAC5PAAASAABWAABiAADAADKfAC_PAAASADFTADEBADDbAABEAABoAACWADJBADIbAABEAABoAACWAADAADNPAAASADdfADWhADRJAAEWADVTADUZAAGcAAByAAAYADcJADbTADaZAAEwAAByAABiAABaAABKAEoVAD1LADiDAAAkADsRADlBAAAmADnZAAGYADrfADqbAAGQAAE2AADAAD0bADvZAAGYADzfADyBAABEAAFwAADAAABoAEjTAEMJAD5PAAASAD7DAABSAEDRAD-BAAAWAECfAEBbAAGOAAE2AAECAELbAEGZAAEwAEKBAEJfAABEAADAAACWAABoAEihAEPDAAGGAEZRAESBAACAAEYbAEVfAAB-AEXPAAASAAECAAE2AEhbAEgBAEdfAABEAEfPAAASAAECAAFwAABoAAEKAEnhAEmJAAEWAAEIAABiAABcAGFVAFgTAFBZAEuDAADiAEwjAAGmAFALAEzPAAByAE5RAE2hAAGcAE4JAAAYAADCAE_bAE8JAAAYAE-hAAGcAADCAABoAADOAFfPAFILAFFhAAGeAFHJAAAYAADCAFejAFLDAAB2AFVRAFOBAACqAFQhAAB4AFUbAFTfAACiAADAAACkAFdbAFYhAAB4AFcBAFbfAABEAADAAAAuAABoAADOAAAwAF-ZAFjjAAGmAF9LAFwRAFnPAAByAFvfAFqBAAAsAFsDAADiAFubAAAyAAE2AABOAF8bAFzDAADiAF7hAF2PAAByAF6fAF5BAABEAAFwAABOAABiAABoAADOAGEPAGDhAGCJAAEAAAAqAABiAAAwAGXLAGWjAGJPAAEEAGVZAGQTAGNhAAGcAGPJAAGkAADCAGUJAGThAAEKAABiAAAqAAAwAABcAAAoAMAZAH1PAGcNAAASAGeXAADWAHMlAGxVAGifAAA0AGkjAAHkAGmLAAByAGshAGpTAAFEAGrJAADoAAAqAGwJAGvTAABWAAESAAEKAHLLAG0jAADqAG8hAG3fAAA0AG5JAADoAG7TAAFEAAAqAHKdAG_fAAAAAHFRAHETAHDJAABWAADkAAB4AHJTAHIJAABWAADkAAB4AACwAAAoAHiVAHPLAAByAHZTAHSDAADiAHYjAHVJAABWAHXhAAB4AADCAADOAHhhAHgjAHdDAADiAHfJAAB0AAAqAADOAABiAH0LAHrTAHmJAABWAHqjAHphAAFsAADCAABcAHzhAHyjAHvDAAAMAHxJAAEKAAAqAABcAABiAAAoAIjfAH4lAAA0AIiNAH7XAADWAIRVAH-LAAGYAIADAADiAIITAIDJAAEwAIHjAIGhAAB4AAEAAAEEAIKdAAAAAIQhAIPjAIOJAAHiAADsAAEEAABiAIhLAIUdAAAAAIgjAIbTAIYJAAEwAIahAAG8AAEAAIfhAIeJAAEKAADsAABiAABcAAGuAAAQAKjNAJwLAInDAAAkAIpVAAGYAIrXAADWAJDTAIyjAIvhAAG8AIxJAAEwAAEAAJClAI7BAI2RAAAsAI6bAI5dAABsAACwAACiAJBbAI-JAAEwAJAhAAFEAAEAAAF0AABcAJhhAJUjAJHJAAEKAJTdAJObAJLBAABsAJNRAAFgAABqAJSBAJRRAAAsAAEoAAEOAADsAJcbAJbdAJYBAABsAJaRAAFgAABqAACwAJgBAJfRAAAsAACiAAF0AJrbAJqdAJplAJmBAABsAJoRAAFgAABqAABiAACIAJvBAJuRAAAsAAB-AAHOAKUVAKTjAJ0DAADiAJ-JAJ3TAAEwAJ5XAADWAJ7hAAHiAJ9lAAHkAABiAKAlAAHkAKShAKDXAADWAKFTAAB4AKRdAKMRAKJBAAAsAKLbAAFgAACyAKQbAKPBAABsAACCAAEoAADsAAD-AAEEAKWXAADWAKilAKdTAKahAAFEAKcJAAEwAAEAAKhJAKghAADCAAGeAAAYAAFGAKlXAADWAL_dAL-lALVbAK-hAKrTAAFEAKtRAAFgAKvBAABsAK3DAKyVAADiAK2LAK1JAAFCAAAqAAAoAK9LAK8jAK7JAAEKAAAqAAF2AAAuALIjALBVAAHkALDDAAFAALFBAABsALHRAAFgAABqALULALTJALSTALNDAAEyALPBAABsALRRAAFgAAF2AAFyAAEAAAEEAL9RALqhALZTAAFEALhVALcjAAHkALeDAADiALgBAAAsAAF0ALpLALoJALlDAAFCALnBAAAsAAFuAAAqAAAoALyVALtjAAHkALvDAADiALxBAAAsAAF0AL8TAL7LAL6JAL3DAAEyAL5BAAAsAAFuAAEAAAAoAAFyAAEmAAAQAAAOAP-PAPDlAMEfAAA0ANcjAMHLAADqAMJNAAASAM3VAMMXAABcAMkTAMPDAAFAAMbRAMadAMTBAAHuAMVJAAH4AMXbAAGyAMZhAAB4AAFkAAA4AMjdAMeJAAH4AMibAMhBAABsAAAuAAAyAAA4AM2dAMvRAMoDAAFAAMqBAAHuAMuhAMtJAADoAAAqAAGcAM1bAMyBAABsAM0DAAFAAAAuAAAyAAA4ANbdANaXANLTANERAM9BAAA2AM_hAABiANBbAABoANDDAAFAAADYANGDAAFAANKbANJBAABsAABqAAAyANTbANOBAABsANQDAAFAANSRAABoAABqANZRANWBAAA2ANYDAAFAAADYAAAyAAAoAAA8APCVAOPLANgXAAH2AN6TANjhAAH0ANtRANmBAAAaANoDAAAMANsdANrbAAHyAAF0AAA4AN5bANwDAAAMAN4dANzBAABsAN1JAAAYAN3NAAASAAHwAAA4AAAyAOOdAOFbAN-NAAASAOARAAHyAOEhAODJAADoAAAqAAGcAONhAOIDAAAMAOKNAAASAOMJAADoAAAqAAGcAAA4AOphAOSJAADoAOoTAOVXAABiAOndAOgbAOZBAABsAObDAAHUAOdNAAASAOfRAADcAAAuAOmRAOjBAADeAOlDAAHUAAF0AAAyAAA4AAGkAPBTAPAJAOtNAAASAOvXAAEqAO_dAO4RAOzBAAAUAO1DAAG6AO3bAADmAAF0AO-bAO7BAABsAO9DAAG6AAAuAAAyAAA4AAEKAAGcAAGmAP9XAPGNAAASAPoVAPJLAAH2APZTAPMJAAEqAPUdAPPDAACQAPThAPSjAAB4AADOAADCAPYhAPXjAAB4AADOAADCAPnhAPidAPdfAAAAAPhJAPgjAAIEAADOAAH6APmjAPlJAAIEAAA-AADOAAFOAP8LAPxTAPsJAAEqAPwjAPvhAAHWAADCAAGmAP7hAP6jAP1JAAEKAP5dAP4fAAAAAAH6AAA-AAGmAAFOAABGAADEASAlAQBfAAA0AQ1NAQWLAQNJAQGhAADCAQMTAQJVAAAYAQLjAADOAAGmAAGcAQVTAQSVAQRhAADKAAEAAQUjAADOAAGmAABWAQ0VAQzjAQgTAQbDAAFAAQdJAAHaAQfhAAB4AAEAAQiXAABcAQydAQtRAQmDAAFAAQoBAAHuAQsJAQrbAAGyAACyAABWAQxJAQwhAADCAAGcAABWAAA4AAEEAAByAR_dAR-XARZVAQ6jAABcARKhAQ9TAABiARFbARADAACQARELARDJAABaAABWAAEEARJJARILAABaAAEEAABWARYTARNDAACQARTBARSJARRLAAAYAAEEAAEAARXJARWLAAAYAAEEAAEAAAGcAR9jARsTARdDAAFAARjRARgBAAA2ARibAABoAADYARrLARqBARnJAAEIARpbAABsAAAyAABqAAByAR2bARvBAABsAR1LAR0JARzhAAEKAAGcAABWAAByAR8RAR5DAAFAAR7BAAA2AADYAAAyAAGmAAAwAAAOATGNATFXASyLASFVAAAoASNTASIJAAAqASMjASLhAAESAAEAAAGmASxhASQDAAAkASibASZBASUfAABEASYjASXJAAEKAABWAAEYAShRAScfAACUASgjASfJAAEKAABWAAEYAABqASqfASldAAAAASpBASoRAAA2AABAAAEgASwjASvBASuRAAA2AAAyAADYAAEYAAFOATEVAS7TAS2JAAAqAS6hAS5jAAB4AAEEAAEAATDhATCjAS_DAACQATBJAADkAABWAAEEAAFOAAByAADEAAAQAm7DAbOVAW1XAUQnATNlAAHEATPdAAHAAT1NATSPAAGIATahATVTAAGGATXJAAGEATZZAADiAABWATcZAADiATwfATjRATgBAABqATibAABuAABsATrTATmJAAAqATojAAB2ATqLAAAoAAEKATvBATubAABEAADcAADeAT0TATzJAAAqAAD-AAE0AT3jAAB2AUPLAT6PAAAMAUATAT9hAAGGAT_JAAAYAADCAUCZAADiAUOfAUJRAUIJAUHhAAB8AAHeAABWAUNBAUMbAABEAABwAABeAABOAADOAV2PAUTNAAGIAVFlAUWfAAG-AUeJAUZhAAHCAUbZAADiAUdTAAG6AAGcAUgZAADiAU6dAUvbAUkBAABkAUmRAABoAUuTAUphAABiAUrLAAAMAUtjAABcAAEKAAAWAU5RAUyBAABqAU4hAU1jAABcAU3LAAAMAAH-AAGMAAAyAVARAU9jAABcAU_LAAAMAADUAVETAVDhAABiAADGAAA-AVHZAADiAVhTAVKJAAG6AVMLAAAMAVcdAVVbAVQBAABkAVUhAVTjAAB4AADOAADCAVXfAABIAVbBAVaRAABqAAAyAAEQAVghAVfjAAB4AADOAADCAV1hAVkLAAAMAVwdAVnfAABIAVvJAVsbAVrjAAC6AADOAVujAAC6AADOAAH6AV0jAVzJAAC6AAA-AADOAAFOAWMNAV5LAAAoAWLjAV8lAABcAWEhAV_ZAADiAWBJAADkAWDTAAB4AABWAWGZAADiAWKTAWJJAAAqAAEAAAFOAAEEAW0lAWPfAAG-AWzdAWiBAWTbAABkAWVRAABqAWfTAWYhAABiAWeJAWbLAAAYAWdZAADiAAAyAAEAAWhZAADiAAAyAWybAWlRAABoAWvTAWohAABiAWuJAWrLAAAYAWtZAADiAABeAAEAAWxZAADiAABeAABmAAAOAAAQAW3ZAADiAY3nAXQPAW7LAAAMAW9jAAB2AXDTAXAJAAG6AXChAAGGAAEKAXLlAXGNAAAQAXKJAXJhAAEAAAESAAAqAXPhAXOJAAEAAAEIAABiAY2NAXpLAXUlAAAKAXWdAAAIAXofAXdRAXaBAABqAXcbAABuAABsAXjTAXiBAXhbAABEAABoAAA2AXnBAXmbAABEAABoAAA2AADAAYPTAXshAAGGAYAfAXvjAAB2AX_JAX4BAXzbAABEAX1RAABqAX3dAAHIAABoAX-RAX7bAABuAX9dAAHIAABsAAA2AAEKAYOlAYHBAYEjAAB2AYGJAAHGAAEKAYNbAYKJAAHGAYMjAAB2AAEKAADQAADAAYlfAYSjAAB2AYkhAYjJAYcBAYXbAABEAYZRAABqAYbdAADGAABoAYiRAYfbAABuAYhdAADGAABsAAA2AABWAAFsAY1lAY0JAYtBAYqjAAB2AYshAADCAAFsAYzbAYwhAADCAYyjAAB2AAFsAADQAABWAADAAAAwAaBTAZkPAZjlAY8LAAAMAZidAY_JAAG6AZPjAZIBAZDbAAE2AZFRAABqAZHfAACKAAAyAZKfAACKAZObAZNRAAGyAAA2AADQAZTfAZShAAG2AAEKAZbBAZWRAABqAZabAZZhAAG0AAEKAAAyAZhbAZgRAZfhAADcAAEKAAA2AADQAAA4AADEAaANAZ_lAZ2LAZpfAAAGAZvRAZshAADKAZuJAAAYAAEAAZ1bAZyJAAAYAZ0hAADKAAEAAAAyAZ-jAZ9dAZ6hAAB4AZ8JAAHaAAEAAAA4AAEEAADEAAAwAbNlAaqPAapdAaGLAAAMAaYjAaJNAAGCAaRRAaMbAAGyAaQJAaPhAAC6AAGcAAAqAaXBAaUbAAE2AaWfAACKAAAyAAA2AaoJAanhAacfAAD-AaibAafBAADwAahRAAG4AAA2AamBAalRAABqAAAyAADQAAGcAAGkAAA4AbMNAbLdAa6LAavfAAAGAa1bAayBAACkAa0RAAC8AAA2Aa5JAa4hAADCAAGcAABWAbKjAbBbAa-BAAE2AbARAAGyAAA2AbDfAACKAbJJAbIRAbHBAABqAADQAAAyAABWAAEEAAA4AAAwAADEAg2LAdbjAcMNAbTlAADOAbVnAAB2Ab7ZAbYXAAFcAbaPAAAMAb2hAbdTAAC4AbnbAbkdAbhBAACkAbjRAAFIAAA2AbmJAAEKAADsAbxBAbqRAAAsAbsJAAEKAbwdAbvfAAFUAAEoAABoAb1fAb0dAAFUAABsAAEQAb6TAb5JAAEyAAEAAABiAcLXAcEhAb_PAAAMAcBJAAEKAcDTAAESAABWAcKTAcHPAAAMAcJJAAAqAAEAAAFOAADEAcOPAAAMAcQnAAB2Ac-ZAcphAcUTAAC4AcodAcnlAcebAcZRAAE4AcbBAAE2AcdJAAEKAAAWAcgfAACKAcmBAcjRAAAsAclJAAEKAAEoAABmAAAQAAAOAc9JAcsTAAEyAc8lAcvfAACKAc7dAc2RAczBAAAsAc1bAAE4AABmAc6BAc5bAAE2AAB-AAH8AAAOAAAQAAEAAdalAdZdAdYXAdHJAdETAAEIAdGhAAEKAAGcAdPRAdKbAABoAdOhAdNTAABiAABWAAEAAdXTAdWBAdTbAAE2AdVfAACKAAAyAABeAABWAAAwAAAOAAAQAeXNAeEnAdfdAAAIAdhlAAAKAeDXAdsRAdlBAAAuAdnZAAFcAdrfAdqbAAFeAABsAAEYAd4hAdvZAAFcAd3bAdyJAAB8Ad0PAAAMAd2TAAFmAABWAAGyAeCTAd7ZAAFcAeBbAd-PAAAMAeAJAAAqAAB0AAGyAAB4AABcAeWZAeHXAAFcAeVdAeKfAAFUAeQRAeNBAAAsAePbAAFIAAGiAeUbAeTBAACkAAA2AACiAACwAAGmAeZPAAAMAgBZAe-nAepTAeehAAGcAemXAehdAAA4AejlAADEAelJAAEyAADCAeoJAAEyAADkAe5XAesdAAA4AeulAADEAe4JAezBAeyhAAB8AAB4Ae3bAe2hAAB8AAB4AABsAAHaAe9JAe8hAAB8AAB4AAAqAgAlAf_dAfmRAfRbAfKhAfFTAADcAfHXAABoAfJJAAE6AAAqAfMXAABoAfQJAfPTAAEyAAB4AADkAfbTAfUJAAEyAfahAfXfAAE0AfZBAAAsAABmAAEAAflhAfeBAAAsAfkfAfhJAACEAfjXAADAAAAqAABmAAB4Af-BAf5hAfwfAfrTAAE0AftJAACEAfvXAADAAAAqAf4bAfzTAAE-Af1JAAE8Af3XAAEGAAAqAACiAf9TAf8JAAEyAAEAAAB4AAIAAAAOAAAQAg1nAg0lAgtJAgGhAAB8AgaBAgNbAgKdAADyAgMfAABEAABOAgRRAgQTAACCAAB4AgZXAgYdAgXTAgWfAACGAAAyAAB4AABwAAAwAgsRAgjbAgiXAgffAAFqAghdAABoAABOAAAwAgrfAgqTAgpXAgodAACGAABsAAAwAAB4AABmAABeAgzXAgyTAgxhAABiAAB0AABWAAAwAAHgAAGmAkYjAijNAiCPAg7lAAGCAhrXAg-nAAB2AhkTAhBJAAAqAhDZAAAwAhRRAhGBAADgAhMbAhJfAAEmAhLhAAGAAAF6AhQfAhPdAABOAABsAAEQAhfbAhYBAhVfAABEAhXhAAGAAAF6AhedAhbfAABOAhdhAAGAAAF6AAA6AhjdAhifAABOAAAyAABAAhmZAAAwAhqhAhpJAAC6AAAYAAFOAhtnAAB2AiBZAh8hAh1BAhyJAAC6Ah0TAAC4AAAYAh3JAAC6Ah7RAh6TAAC4AAAYAAA2AiATAh_JAABWAABaAABiAADEAiiZAiFnAAB2AiThAiMlAiJTAAC4AiLJAADCAAAYAiSXAiPJAAICAiRTAAC4AAAYAAGuAiblAiWfAACKAiaJAiZTAAFMAAGeAAEAAihXAigTAifJAAAqAAEAAAGeAAGuAAByAilnAAB2Aj_ZAjChAitPAiqTAAC4AisJAAC6AAAYAjBXAjAlAixfAACKAi_dAi4RAi1BAAAsAi3bAABoAABmAi6TAABiAi-BAi9bAAEGAAGUAAAmAAAOAAAQAAAoAjsTAjbPAjGJAABWAjaXAjZlAjKfAACKAjSBAjNRAAAsAjRbAjQdAAEGAADGAACgAjYbAjXRAjWdAABoAADGAAAmAAGMAADCAAAoAjrlAjefAACKAjqdAjlbAjiBAAE2AjkRAAE4AAAmAjpRAjoBAAAsAABmAAGUAAAOAAAQAj-XAj9lAjwfAACKAj8dAj3RAj0BAAAsAj2bAABoAAGSAj7bAj6BAAEGAAAmAAB-AADMAADKAAAoAkXPAkWdAkVlAkMBAkFbAAE2AkLXAkIRAAFwAkKfAACKAAAyAAAoAkOfAACKAkUbAkTRAkSXAABoAAAoAAAmAAGWAABGAAA8AAByAlyNAlBPAkuXAkdZAAAwAktnAkkhAkhJAAEAAkjTAAFyAAAYAkmdAAAOAkolAAAQAksTAkrJAAAqAAEKAAB4AAGmAlAlAkxnAAAQAk_dAk-ZAk5TAk2hAAHeAk4JAABWAAEKAk9hAk8JAADCAAAYAAB4AAGmAACwAABcAlxnAlwZAlVlAlGXAADEAlQTAlJhAAFOAlPJAlMdAAA-AlOfAAH6AABKAAEKAlUJAlThAADCAAB4AAAYAlvXAlYdAAA4AlgRAlffAlcBAAAsAlebAAAyAABsAAECAlubAlnTAlkJAAAqAlmhAAGcAAEKAlthAlsBAlrfAABEAAECAAHuAAB4AAGyAABcAAByAAEEAm6lAmVnAmUXAl3ZAADEAmTPAl-hAl7TAABiAl9JAAEAAAAYAmSTAmDdAmCJAADsAAEKAmLbAmKfAmHRAAFqAmJBAABEAAAmAAGaAmRBAmQRAmPJAAAUAAEKAAC8AABsAAB4AAByAAAoAm5dAm4PAm3XAmoTAmnZAmcfAADAAmiBAmfbAAEGAmhRAAAsAACiAmmbAmlRAABoAAAmAAH-AAGmAm2ZAmrfAADAAmxBAmuRAAAsAmwbAAEGAACiAm1bAm0RAABoAAAmAAH-AAGmAAAoAAEEAADUAADOA4ZBAxuVAtRLApajAnxnAnWNAnDdAADUAnFlAADOAnHRAACqAnJXAAAoAnLZAAGmAnVfAnSTAnPhAAB4AnRbAABEAABoAnUbAABEAABoAADAAnYPAAEEAnaZAAGmAnwXAnddAACwAnpTAnghAAB4AnofAnjRAACqAnlJAAAYAnnbAABEAABwAABOAnvJAnshAAEKAnulAABcAAHeAABWAAAwAoflAoKPAn1NAADOAn3XAABcAn5ZAAByAoJdAn8bAAD4AoETAn_JAAAYAoBfAAECAoDRAAAaAAAyAoGfAAECAoIRAAAaAAAyAAA4AoMNAADOAoOXAABcAoedAodZAoSbAAHYAoYhAoVJAAEKAoXTAAB4AAAqAocJAobTAAAYAAFyAAEAAAAwAAAOApFZAoiPAAByApENAozhAomXAAAoAoudAopfAAGaAorRAAAsAotbAAHcAAFqAowJAAEKAoyTAAB4AADsAo1XAAAoAo_dAo4fAAGaAo-JAo7RAAAsAo9TAAAYAABiAAD-ApDTApCJAAAYAAEAAABiAAAQApZXApINAAAoApYPApPTApMJAAAYApOhAAB4AADCApXhApSJAAEKApWdApVfAABKAAH6AAA-AAFOAAAQAADEArCPAp7NAp0dApfnAAAOAphXAAAoApjZAAByApzlApmRAAAaApshAppbAADSAprfAABOAAAyApyTApvbAADSApxfAABOAAAyAAC-AADEAp6lAp3XAAAoAp5nAAAQAAHKAAFAAqdJAp-TAAAYAqQhAqPlAqCXAABaAqERAAAaAqGfAAD-AqMdAqJbAADwAqLZAAByAAAyAqOnAAEAAAHKAAFAAqcXAqTZAAByAqXfAqWlAAFGAAFAAqbnAqalAAGuAAE0AAGcAAC-ArBhAquTAqhnAAGeAqtlAqkfAAGoAqsdAqnbAAGwAqpRAAAaAqrZAAByAAAyAAHKAAFAArAXAq5dAqybAAGqAq0ZAAByAq2fAABKAq4RAAAaAAAyAq7ZAAByAq_nAq-lAAGuAAFAAAA-AAAqAABgAsONAr5dArWnArHZAAA8ArJRAAAgArPhArMJAADGArOTAADMAABWArRXAAAoArVTArUJAAAYAADIAAC-ArsZArZbAAHcArbfAAGaArrlArkhArfJAADCArhTAADKArjRAAAsAAEoArqJArnTAAAYArpRAAAsAAB-AAEAAAFAAr4lArzhArwJAADCAryTAADKAABWAr3TAr2JAAAYAAEAAAGcAAFAAsNlAsMnAr9ZAABGAsDhAsAJAADCAsCTAADKAABWAsFXAAAoAsLTAsIRAAAiAsKJAAAYAADIAAC-AAHKAAFAAtQnAszZAsohAsTTAAGcAsZXAsWdAAA4AsYlAADEAAFAAsbRAAAsAshbAsefAABEAsgdAADyAABOAsnfAsmJAsllAAF6AAFAAAAqAAEmAsuXAsrdAAA4AstlAADEAAFAAsyJAsxTAAAYAAC-AABgAtLhAtKXAs7dAs4JAACuAs6TAACIAABWAtBJAs-RAACoAtAlAABaAAFAAtJTAtERAACAAtIbAtHfAABEAABOAABwAABWAAAwAtPTAtOJAAAYAABgAABYAAF4AvtjAuCnAtVZAAGmAtzXAtYdAACwAtyNAtbRAACqAtnJAtehAADkAtglAABcAtiTAAAqAtmfAtlbAABEAADcAAE0AttTAtqhAAB4AtslAABcAAFCAtxfAtwbAABEAAFYAAF-AAAkAuBPAuANAt3lAAAQAt5dAAAOAt7RAACqAt_bAt-fAABEAADAAABoAAAkAAHmAu0lAudZAucNAuHPAAHgAuJfAAEYAubdAuMbAAHYAuUJAuPTAAHaAuRhAADCAuTRAAAsAAB-AuYTAuXhAAB4AAEAAuaRAAAsAAEoAAHQAAAkAufXAABcAuzPAuyNAuxdAuqTAulRAAHsAunbAADSAupfAABOAAAyAusbAADSAuufAABOAuwRAAHsAAAyAAA4AAAkAAHmAvsPAvLZAvKNAu5XAAAwAvFTAu8JAABWAu-RAAAsAvCbAvBhAAB4AAFCAvEhAAB4AAFCAvJhAvIJAAB0AACMAABiAAAkAvrXAvqNAvZTAvQJAAAqAvSRAADgAvWbAvVhAAB4AAFCAvYhAAB4AAFCAvphAvcRAADgAvkbAvfdAADSAvhJAADkAvjfAABEAAF-AvodAvnfAABOAAAyAABAAAFOAAAkAADEAABMAxtNAw6PAwldAvynAAAOAwGXAv1bAADSAv3ZAAAwAv_TAv6JAAAqAv-hAv9lAABiAAFAAAEKAwFhAwEJAwDlAADCAAFAAAGkAAGcAwklAwfTAwUhAwLbAADSAwNZAAHeAwPJAADCAwRRAAHqAwTfAABOAAAyAweJAwXRAAAUAwZfAABOAwbZAABWAwdbAADSAAAyAAEKAwjhAwiJAADCAACMAAC-AAFAAw1XAw0lAwpZAAAwAwxhAwsJAADCAwuTAABiAwwnAAAQAAGkAwznAAAQAAHKAAFAAw5lAw4nAAAQAAHKAAFAAxsnAxPZAxOlAw_XAADEAxJTAxChAAFOAxIJAxFdAAA-AxHfAAH6AAHQAAEKAxNJAxMhAADCAAC-AACMAAFAAxlhAxkXAxZdAxURAAD0AxWJAADGAxYTAACIAABWAxjfAxeJAxdlAADCAAFAAxiTAxhlAABiAAFAAABWAAHQAAHmAxrTAxqJAxpXAAAqAAHmAAEKAAFsAAEEAAAkA4YXA05ZAyqnAxzdAAA4Ax1lAADEAyPTAx4RAAAsAyGNAx7PAAAwAyFbAx-fAABEAyELAyBJAAAqAyDhAAGcAAD-AAHQAAEaAyOLAyNjAyKJAAGkAyMhAAGcAADCAAFAAAAkAyhNAySRAAAsAygbAyVPAAAwAyXfAABEAyfJAyeLAydhAycjAAEKAAFAAAHUAAHQAAEMAAEaAypJAyoLAynhAymjAAEKAAFAAAHUAAAkAABSAzsPAytNAAAwAzFTAywJAABWAy-lAyzhAABiAy9dAy2bAAEGAy8LAy5RAAAsAy7fAADAAAGKAAAkAADGAzEjAzDhAzCLAAFsAAAkAADCAAFAAzfhAzeJAzZlAzKRAAAsAzMfAADAAzUdAzPbAADwAzTLAzSjAAEKAACiAAAkAzYLAzXjAAEKAAHKAAAkAzdjAzcLAAEKAAAkAAFAAABSAzrlAzqdAzjbAAEGAzpJAzmRAAAsAzofAADAAAB-AABSAAHMAAHUA0klA0LNAz2TAzxfAADAAzzhAABiAz1JAAAqAAEAAz4fAADAA0EdAz7RAAAsAz9bAAEGA0DLA0ChA0BJAADCAAEoAAB-AAGUA0KLA0JhA0IJAADCAAGgAAHMAAHQA0jdA0ObAAEGA0iLA0XhA0STAABiA0WJA0VjAAEKAAF4AABSA0hJA0gjA0bRAAAsA0dTAAEIA0ffAADAAAB-AAF4AAEAAAAkAAAOA04NA0vTA0ujA0tLA0qhAAESA0sJAAAqAAEAAABMAAFAA03hA02LA01JA00jAAEKAAFAAAHSAABMAAHUAAAQA2xnA14PA1HNA0-dAAAOA1AlAAAQA1CRAADgA1GfA1FbAABEAAEaAAEUA1jTA1SdA1LJAADsA1NhAACIA1RLA1QjAAEEAABgAAAkA1iLA1VjAAEEA1hlA1YhAABiA1gfA1bbAABEA1fJA1eRAAAUAAEaAABgAAEUAAFAAAAkA13JA1mhAAEAA12lA1vdA1qbAADyA1uLA1tjAAEEAAB4AAAkA11fA10LA1zjAAECAAB4AAAkAAEUAAHUAABSA2wNA2bTA2GdA19hAACIA2FLA2AjAADUA2CbAADyA2EJAAAqAAB0AAByA2afA2PhA2KRAACAA2MlAABiA2ObAABEAAEaA2ZLA2WjA2TRAAEiA2VbAABEAAEaA2YJAAAqAAB0AAByAAEUA2vJA2mhA2fdAADGA2lfA2iRAAEcA2kbAABEAAEaAAEUA2ujA2tLA2qdAADUA2slAADOAAHUAAByAAB4AABWAABUA4XlA4KPA3rdA3MNA23bAADSA3DTA26JAAAqA3CjA29LAADOA2_RAADgA3BfAABOAAAyAAGmA3LjA3GLAADOA3KhA3JJAADCAAAYAAGcAAGmA3gTA3VJA3QbAADuA3SRAAAUA3UfAAD8AAAyA3fjA3eLA3ZbAAD4A3bRAAD6A3dfAAECAAAyAAAkAAGmA3qjA3pLA3kbAAD4A3ohA3nJAAEKAABSAAGcAAAkAAGmA37NA3uRAADgA36jA35bA32TA3zLAADOA31fAABEAAEUA34fAABEAAEUAABAAAGmA4JLA4IjA4DJA4ARAAD6A4CfAAECAAEUA4HTA4GfAAECAAEUAAA-AAGmAAAkA4WNA4RTA4QjA4PLAADOAAByAAGmA4VhA4UJAADCAABWAAGcAABUAABQAACQBBfVA9mLA6tjA5GlA4fXAABcA4hNAADOA4vPA4kZAAByA4mnAAEEA4udA4pfAAECA4tRA4sbAAGyAADQAAA2AAA4A5FZA46TA4zhAAB4A41nAAGmA45dA44JAAAYAAEAAAAOA5EJA49fAAEYA5DdA5CRA5BbAAGyAABmAAA2AABOAAAqAAAwA5ynA5JZAAGmA5dXA5MNAAAoA5OPAAEEA5YTA5RdAACwA5XbA5UhAAB4A5WJAAAYAADCAABsA5cJA5bhAAEKAAHeAABWA5xfA5gPAAEEA5wNA5pTA5kdAADUA5oRA5nbAACiAABsAAA2A5vRA5sbAACiA5udAADUAABsAAA2AAAwAADAA6YhA6DXA52NAAAoA6CPA55JAAEKA57TAAB4A59ZAAByA6BdA6AfAABKAAH6AAA-AAAQA6XZA6GPAAByA6WNA6JTAAB4A6RbA6QRA6NdAAC8A6PJAAEKAADsAAA2A6VfA6UdAAGaAABsAAEQAAAQAADEA6kTA6bJAAAYA6jNA6eXAAAoA6iZA6hPAAByAAEAAADEAADCA6sZA6pNA6oXAAAoAABiA6rPAAByAAAQAAFOA9llA7cXA6xNAAAoA7NPA7ChA61nAAGuA63fAAFGA7BdA66JAABaA7AbA69RAABoA6_TAABiAAAWAAF0AAHKA7EnAAGuA7GfAAFGA7MJA7JTAAAYA7LZAAByAAGcAABgA7bnA7QZAADEA7WhA7TJAABaA7VTAABiAABWA7aTA7ZJAAAYAABgAABYAAF4A8qNA8RdA74hA7pnA7iZAAA8A7kPAAAOA7mJAADCA7oTAADKAABWA7zfA7sTAADKA7uPAABOA7wJAADCA7yZAAGaAABWA73bA72RAAC8AAA2AAF0A8EZA77nAAA8A79fAAGaA8DTA8AJAAAYA8CPAAByAAEAAAC-A8QTA8NPA8MRA8JbAAC8A8LfAABOAADQAAA2A8PJAAAYAADIAAC-A8pnA8ehA8VTAADKA8XPAAAQA8ZJAADCA8dbA8cZAABGAABWAABsA8gZAABGA8oTA8nbA8kPAAAQA8mJAAAYAADIAABsAAC-AAHKA9MPA9HhA86TA8vZAAByA8xnAAGeA85dA80fAAGoA84bA83RAADcAAA2AADQAAA4A9GJA89fAAD-A8_nAAEAA9FbA9EdA9DRAAGsAAA2AAHKAAF0AAAqA9LTA9KJAAAYAABgAAC-A9knA9jZA9UTA9RhAAFOA9TJAAAYAABgA9iJA9hRA9cbA9ZfAAAyA9bdAABAAABOA9gfA9fhAAF6AAC-AABmAAA2AAAqAAAwAAF4AAFABAMjBALNA-yXA9rlAABcA-DdA9unAACwA-CPA91TA9yJAAAqA90hAAB4AAFCA9_hA94JAADkA9-RA97bAABoA99fAABOAAEQAACCA-BZAAAwAAFOAABMA-dhA-SPA-HJAADkA-JTAAB4A-RbA-MZAAAwA-QRA-PfAAEmAAF-AACCAABsA-cbA-VTAAB4A-XJAADkA-bZA-anAAGmAABMAABWAABsA-xbA-mZA-hPAAAwA-lJA-knAAGmAABMAAFCA-qTA-pJAAAqAAFCA-wnA-vfA-uRAACiAADeAAE0AAFOAABsA_qZA_PlA_CTA-3hAAB4A-5PAAHgA-7fAAEYA_BbA_AdA-_RAAGyAAA2AAHQAACyA_EPAAHgA_OJA_HfAAEYA_NdA_MRA_LbAAGyAACyAAA2AAHQAACMA_fTA_SnAAGmA_ePA_VJAABWA_bbA_aRA_ZhAAB4AAFCAAA2A_dhAAB4AAFCAABMA_pRA_inAAGmA_oPA_nhA_mJAAB0AACMAABiAABMAAA2BAKPA__lA_8dA_vnAAAOA_3TA_2RA_zbAAGyA_1fAABOAADQAAA2A_7JA_6hAADCAAGcAACMA_-nAAAQAAA4BAJfBACdAABOBAInBAHRBAGbAACiAABsAAA2AAA4AADAAAHmAAAkBBeNBBdlBA6PBARnAAAQBArTBAYZBAVJAABWBAXhAAHeAAEKBAqdBAbfAABOBApbBAiJBAfRAADaBAhXAAAqAAA2BAohBAlRAADcBAnXAABiAAA2AAEKAAF0AAHKBA5dBA0hBAvJAADCBAzXBAyZAAAwAAGkAACMBA4XBA3ZAAAwAAGcAAC-AAHKBBOZBBNnBA-XAADEBBITBBBhAAFOBBHJBBEdAAA-BBGfAAH6AAHQAAEKBBMJBBLhAADCAAC-AACMAAEEBBWJBBVXBBShAADCBBUTAAAqAAFsAAHmBBcTBBbhBBaXAABiAAHmAAEKAABWAAFAAAAkBHnXBFUNBDXlBCaZBB7TBBmnAADEBBofAADABBqPAAAwBB0LBBtjAADOBBzbBBwJAAAqBByhAABiAAEAAAF0BB6bBB3JAAAqBB5hAABiAAEAAACyBB9nAADEBB_fAADABCTbBCCPAAAwBCOLBCLhBCGJAADCBCKdBCJRAABoAABqAAGgBCNjAADOAAB4BCShBCRJAADCAAAYAAGeBCZhBCWPAAAwBCYJAADCAAEOAAHOBC6dBCrPBCenAAAOBCgfAABOBCqbBClTBCkRAABoAABqBCpjBCoRAABoAABqAAGmAADYBC5LBCujAADOBC0hBCxTAABiBCzJAADCAABWBC4TBC3JAAAqAAB0AAB4AAByBDWbBDBTBDARBC_fAAFqAAEUAABqBDNnBDEPAAAQBDMLBDHjAADOBDLhBDKJAADCAABWAAB4AAByBDVhBDQJAADCBDULBDTjAADOAAGmAAAYAAGcAABsBEFdBDqnBDbPAAAOBDjTBDeZAAA4BDijBDhLAADUAAByAAFABDphBDmJAADGBDoZAAA4AABWAAHUBEEZBDtPAAAwBD3TBD2jBD1LBDyhAAESBD0JAAAqAAEAAABMAAFABEDhBECLBEBRBD8bAABoBEAJBD_jAAEKAAFAAAHSAABqAABMAAHUAABQBFTbBEwTBEdZBEKPAAAwBEcjBEVLBEOhAAESBEQJAAAqBEURBETfAAAyAAD-AABqBEXJAAAqBEbhBEanAAGcAABMAAFCAAFABEvjBEoLBEnnBEihAAESBEmfBElRAAEkAABqAAEUAABQBEuPBEtRBEsfAAEmAAEUAABqAAByAAFABFShBFDZBE0PAAAwBFCjBE9JBE4LAAEKBE8RBE7fAAAyAAHQAABqBFBfBFARAAAyAABqAAEMAAFABFRjBFMPBFLnBFIJAAEABFKLAAEEAAAYAABQBFQJBFPLAAEKAAByAABWAAFAAAHUAABsBGeZBGDlBFYnAADEBFwdBFvRBFcfAADABFebAABoBFuLBFnhBFiTAABiBFmJBFljAAEKAAF0AABSBFtJBFsTBFrPAABWAABmAAHOAAGMAAAkAABqBGCLBF5TBF4PBF1hAABiBF3JAABWAADGAAAOBGBJBGAjBF9fAADABF_hAAEKAAHMAAHKAABSAAAkBGVTBGUjBGTLBGMnBGJhAAGcBGLJAAGkAADCBGSPBGPJAABWBGRhAAFsAADCAAAQAAAkAAFABGdhBGcJBGbjBGaLAAEKAAAkAAFAAABSAAHUBHmPBHlLBG6jBGjnAAEEBGtdBGslBGnfAAECBGrbBGqRAABoAABqAADYAABQBG5bBG0TBGzlBGyfAAECAAEUAABQBG4hBG3JAAEKAAA-AAGcAABsBHklBHTdBHITBG_hAABiBHHJBHCfAAD8BHGbBHFRAABoAABqAADYAABgBHShBHRRBHMbAABoBHQJBHPfAAD-AADYAABSAABqAAB4BHjnBHibBHbhBHYJAAEABHaTAABiAABSBHhTBHgRBHffAAFqAAEUAABqAAB4AABsAAGmAAFAAAAkAABUAACQB8KFBoXDBW6BBN1VBHuXAACQBKCNBI5ZBHyPAABUBH0LAAAkBIgjBH3lAAFABIJdBH6nAAGmBH8bAABsBIEhBH_TAAB4BIBRAABqBIDfAAEUAAFqBIIJBIHTAABSAABiAAEABIVTBIMhAAB4BIORAABqBIUbBIRJAABSBITfAADYAAD-AABoBIfhBIYJAABgBIefBIbbAADYBIdRAABqAABoAAD8AABiBI4nBIvdBIkbAABsBIqTBInhAAGcBIpJAAA-AAEKBIslAABQBIufAAEUAAECBIxlAABQBI3fBI0bAADYBI2RAABqAABoAAECAAEEBJVlBJETBI9hAAHUBI_JAABSBJBjAAFABJDLAAAkAAEKBJGjAAFABJILAAAkBJQnBJLPAAAQBJPJBJOhAADCAAFsAABWBJUhBJTJAADCAAGkAAGcBKBnBJqdBJZLAAAkBJjTBJcJAABSBJejAAHKBJifBJhhAAHMAAEKAADABJlPAAAOBJphBJoJAADGAABWAABiBJsRAABqBKAfBJ_bBJwLAAAkBJ4hBJzJAAGMBJ1TAAHOBJ3PAABmAABWBJ-TBJ7JAABSBJ9jAAF0AAEKAABiAABoAADAAADEBMAlBLTdBKGbAABsBKqTBKJhAAHUBKZZBKMjAAFABKSPBKPJAABWBKRLAAByAAEKBKUnAABQBKYJBKXLAAAYAAEEAAEABKpPBKcjAAFABKiJBKffAAEMBKhRAABqAAAyBKoLBKlRAABqBKnfAAHQAAAyAAEKAAAwBK-ZBKtjAAFABK1LBKwPAAByBKyRAABqBK0fAAEUAAEmBK3nAABQBK9hBK6fAAEUBK8RAABqAAEkAAESBLSPBLBjAAFABLJLBLIJBLFhAAFCBLHnAABMAAGcAAAqBLRhBLQJBLNRAABqBLPfAAD-AAAyAAAqAAESAAAwBLvnBLWZAABQBLuPBLlTBLahAAHUBLcLAABMBLeRAABqBLkbBLhJAAHSBLjjAAFAAAEKAABoBLnjAAFABLpLAABMBLthBLsJAAEAAAAqAAESAAAwBL_PBL4TBLzhAAHUBL3JBL2ZAABWAAA4AADGBL-ZBL7jAAFABL9LAAByAADUAAA4AAAOBM-ZBMfdBMEbAABsBMaTBMPnBMIhAAGcBMOJBMLLAAAYBMNjAAGmAADOAADCBMZPBMSLAAByBMYjBMVhAAB4BMXJAABWAADCAADOAAAQBMcRAABqBMefAAEUAAFqBMvPBMiLAAByBMujBMphBMmTAAB4BMoJAAB0AAAqBMtTBMsJAABWAADCAABiAADOBM9nBM8fBMzbAADYBM5TBM2jAAGmBM4RAABqAABoBM7RAABqAABoAABOAAAOBNeTBNdnBNcfBNJbBNEhAAHOBNIPBNHJAAEOAADCAAAwBNbPBNQLBNNhAAGeBNPJAAAYAADCBNUhBNTjAAB4AADOBNaJBNXdAAGgBNZRAABqAABoAADCAAAwAADAAADEBN0nBNzfBNyPBNpLBNkbAACyBNoJBNnhAAEAAABiAAAqBNxjBNsbAAF0BNwJBNvhAAEAAABiAAAqAADOAAAwAADAAADEBRvLBPKjBN5NAAAkBN7lAAFABOfPBOMZBOFJBOATAABWBOChAAEKBOEXAAHmAABiBOHXAAHmBOLhBOKTAAFsAAAqAADCBOOnAAEEBOeXBOVTBOSJAACMBOUhAAC-AADCBOdhBOYJAAEKBOcdBObfAAHQAAH6AAA-AAFOAADEBPJnBOwTBOjdAAHKBOphBOmXAAC-BOoZAAGcAAAwBOvJBOsXAACMBOuZAAGkAAAwAADCBPEZBOzdAAHKBPDfBO2bAAF0BO-JBO5hAAEKBO9RBO8XAAA2AABiAADcBPCRBPBXAAA2AAAqAADaAABOBPIJBPHhAAEKAAHeAABWAAAQBPMNAAAkBQmXBPvZBPQPAAHmBPclBPTfAADABPbdBPWnAAA4BPYRAAA2BPabAABsAACiAABOBPgdBPfnAAA4AAAQBPunBPnTBPkJAACMBPmhAAGcAADCBPpRAAA2BPtbBPsfAADQAABOAAGyAAAOBQLlBP8TBPzRAAA2BP7nBP2PAABMBP4hAABiBP6JAACMAAB0AAGmBQKnBP_PAABMBQJJBQEbBQDhAAFCAAB4BQGRAAA2BQIhAAFCAAB4AABWAAGmBQZTBQYPBQPJAACMBQXfBQSdAAHQBQURAAA2BQWbAACyAAGyAAEYAAHgBQlhBQkPBQjfBQebAACyBQgdAAHQBQiRAAA2AAGyAAEYAAHgAAB4BRulBRXdBQ-hBQrbAABsBQ3ZBQ0TBQvnAAFOBQxfAAE0BQzRAADeAACiBQ2JAAFCAAAqBQ9PBQ6JAAFCBQ8nAABMAAGmAAAwBRKPBRBbAABsBRJTBRIJBRFZAABWBRHnAABMAAGmAADkAAB4BRWJBRVTBRObAABsBRUZBRRRAACCBRTfAAF-AAEmAAAwAAB4AADkBRtnBRaPAABMBRoTBRfhBReZAAFOAAAwBRnJBRiRAACCBRmbBRlfAAEQAABOAABoAADkBRsJBRrhAAFCAAB4AAAqAACwAABcBUpjBRylAAFABT8XBSvNBSOPBR3nAAF4BR5ZAAAwBSJTBR8JAAAqBR-RAAA2BSEbBSBfAABmBSDhAAC-AAF6BSIfBSHdAABOAABAAAAyBSNhBSMJAABgAAAYAAFOBSUhBSRTAAC-BSTJAABgAAAYBSiTBSXJAAAqBShfBSgnBSbbAAF0BSddAAHKBSfRAAA2AAGsAAEAAAD-BSuZBStnBSmdAAA4BSsfBSpbAADQBSrRAAA2AADcAAGoAAGeAAByBTJdBSynAAHKBS-hBS9ZBS2TAAC-BS4bAABsBS8PBS7JAADIAAAYAAAQAABGBTITBTHPBTGJBTDbAABsBTFZAABWAABGAADCAAAQAADKBTjhBTYZBTNTAAC-BTRPBTQJAADIAAAYBTTRAAA2BTXbBTWfAADQAABOAAC8BTinBThfBTcTAAC-BTgJBTfPAAEAAAByAAAYAAGaAAA8BTznBTqfBTnbAAF0BTpRAAA2AAC8BTyTBTxPBTwJBTvZAABWAAGaAADCAABOAADKBT7ZBT6PBT5JBT4TAABWAADKAADCAAAOAAA8BUoNBUNPBUAnAAF4BUMZBUHhBUETAABYBUGJAABgAAAYBULJBUKTAABWAABiAABaAADEBUZhBUYnBUXfBUSJAABgBUWTBUVZAAGcAAByAAAYAAFGAAGuBUnnBUmfBUddAAHKBUlJBUgbAAF0BUkRBUjTAAAWAABiAABoAABaAAFGAAGuAAAoBWRlBVmnBVBhBU2TBUvZAAFOBUzNBUyPAAAQAAByBU1XAABiAAAoBVAJBU5NAADCBU_XBU8ZAADEBU-PAAEAAAByAAAoAAAYBVXXBVEZAADEBVWPBVHNAAAQBVVTBVObBVLfAAEQBVNdAABsAAGaBVQRAAA2BVUdBVTJAADsAAEKAAC8AAB4AAByBVlNBVaPAAAQBVkJBVjTBViZBVfdAAA-BVhfAAH6AABKAAByAAB4AAEKAAAoBWQZBV9XBVqfAADABV8PBVtNAAAwBV1TBVwRAAA2BV0bBVzdAABsAADUAACiBV7dBV4RAAA2BV6bAABsAACiAADUAAEEBWPNBWOPBWFTBWCJAABWBWEhAAHeAAEKBWNdBWIbAABsBWMhBWLJAADCAAAYAAB4AACwAAEEAAAoAAGmBW5XBW4NBWrPBWWZAAAwBWiTBWZJAAAqBWhfBWcdAABOBWeRAAA2BWgbAABmAAGyAAEYBWqhBWpnBWmdAAAOBWoJAAEAAAAYAAGmAAB4BW3ZBW2nBWvdAAA4BW1fBWyRAAA2BW0bAADQAAGyAAECAAEEAAByAADOAABcBdmVBW9XAACQBadZBYmnBXBlAABQBXPPBXENAABUBXKTBXHhAAGcBXJJAABWAADCBXMjAAGmBXOLAAByAADOBXvdBXgNBXTLAAAkBXVjAAGmBXbJBXYTAAA-BXafAAEUAAECBXfRBXefAAEUAAECAAD6BXuRBXjjAAGmBXlbAABABXpTBXofAAEUAABEBXtLBXsfAAEUAABEAADOAADgBYPNBX8TBXzjAAGmBX1LAAAkBX7bBX4hAAGcBX6JAABSAAEKAAD4BYIJBX_jAAGmBYBLAAAkBYHbBYGRBYFfAAAyAAECAAD6AAD4BYObBYNRBYMfAAAyAAD8AAAUAADuBYlbBYaTBYTjAAGmBYZLBYWhAAGcBYYJAAAYAADCAADOBYkJBYdjAAGmBYjLBYiRBYhfAAAyAABOAADgAADOAAAqAADSBZgPBYpNAABUBY_TBYsJAABWBY2hBYvjAAB4BYxLAAByBY1dBY0lAAHUAADOAADUBY-dBY5fAAEUBY9RBY8bAAEaAABEAAEcAADGBZVdBZCfAAEUBZOhBZFLAAByBZJjBZIJAAB0AAAqBZNRBZMbAAEaAABEAAEiBZURBZTlBZSbAAEaAABEAABiAACABZfhBZYLAAByBZejBZdbBZcJAAB0AAAqAADyAADUAACIBaSNBZ3TBZkJAABSBZ2hBZnlAAHUBZvdBZqfAAEUBZsLAAAkBZujAAB4AAECBZ1bBZyLAAAkBZ0jAAB4AAEEAADyAAEABaJdBZ6LAAAkBaIjBZ9lAAFABaHhBaAfAAEUBaGbBaDJAABgBaFRAAEaAAAUAABEAABiAAEEBaRJBaQhBaNLAAAkBaPjAABgAAEEAACIAADsBacdBablBaaRBaXfAAEUBaZbAAEaAABEAADgAAAQAAAOBctnBbsPBa1lBaiNAAAQBasTBalhAAHUBanLAABMBapJAAHSBarjAAFAAAEKBaujAAFABawLAABMBa0hBazJAAEAAAAqAAESBbPNBa4dAAAOBbObBa7LAAAkBbHhBa-JAAEABbAjAAF4BbGRBbFTBbEfAAB-AADAAAEIAAAsBbNTBbKJAABSBbMjAAF4AAEKAABiAAEGBblTBbkfBbZdBbULAAHQBbWhAAHMBbYJAAGgAADCBbjRBbibBbdLAAGUBbfhAAB-BbhJAAEoAADCAAEGAAAsAADABbrfBbqhBbpJAAEAAAAqAABiAADABcsNBcVTBb8hBbxlAAHUBbzdAAHMBb7bBb2JAABSBb6RBb5fAAB-AADAAAAsAAEGBb-JAABSBcElBcBjAAFABcDLAAAkAAEKBcURBcTfBcMdBcJLAAAkBcLjAAHKAAEKBcSbBcPLAAAkBcRjAACiAAEKAADwAADAAAAsBcrJBcelBcZjAAFABcbhAADCBcdLAAAkAAFsBcqhBchdAADGBcpbBckLAAAkBcoRBcnfAAGKAADAAAAsAAEGAABiAABWAAAwBdldBdklBdLTBc6NBczJAABSBc1LAAAkBc3hAAHUBc5jAAFAAAEKBdKRBc9bAAEaBdJPBdIfBdBJAAEMBdDLAAHQBdFhAAHUBdHjAAFAAAEKAABEAAAwAAAsBdjRBdWNBdPLAAAkBdRjAAFABdVJBdUhAADCAAGcAAGkBdiPBdZbAAEaBdhfBdcLAAHQBdgJBdfhAAD-AAGcAAAqAABEAAAwAAAsAADEAAA4BiELBfpjBdqNAAAkBeePBdtnAAEEBeLZBd2hBdxTAAFsBdzJAAEKBd1XAAHmAAAqBd4XAAHmBeEdBd7fAAHQBeBJBd-TAABWBeAlAAFAAABiBeDlAAFAAADCBeKRBeJJBeITAABWAACIAADGAAD0BeNlAAFABedXBeUTBeRJAACMBeThAAC-AADCBechBeXJAAEKBebdBeafAAHQAAH6AAA-AAFOAADEBe0dBelXBeilAAFABeknAAHKAAAQBenlAAFABezZBeshBernAAHKAAAQBeyJBexTBewnAAGkAAAQAABiAADCAAAwBfonBfVXBe4lAAFABe-TBe7hAAC-Be9JAACMAADCBfKhBfBJAAEKBfJRBfIfBfHZBfGbAAAyAADSAABWAABOAAAUBfUbBfTZBfSJBfRRBfQfAAAyAABOAAHqAADCAAHeAADSBfnbBfmZBffTBfahAAGcBfcJAAGkBfelAAFAAADCBflJBfihAAEKBfklAAFAAABiAAAqAAAwAADSAAAOBhVnBgklBftPAABMBgPZBfwXAADEBfyNAAAkBgETBf1hAAFOBgDRBf8bBf5dAABABf7fAAAyAABOBgCdBgBJBgAfAAF-AABEAADkAADSAADgBgOJBgNRBgKbBgJhAAFCAAB4BgMhAAFCAAB4AADgAAAqBgRNAAAkBgjXBgYTBgVhAABiBgXJAACMAAB0BgiJBghRBgebBgdhAAFCAAB4BgghAAFCAAB4AAAsAABWAAAwBg8ZBg7XBgoPAAHmBgqNAAAkBgsdAAA4Bg0TBgzbBgyfBgxRAAAyAAHsAABOAADSBg6RBg5bBg4fAAAyAABOAADSAAHsAABcBg-NAAAkBhUPBhTfBhCdAAHQBhSbBhLJBhITBhHRAAEoAAAsBhKhAAEAAAB4BhRTBhQhBhPRAAB-AAAsAADCAAHaAAHYAAEYAAHgBiDZBhmXBhZPAAHmBhbNAAAkBhllBhkdBhjRBhgbAABoBhifAADAAABEAACqAAAOAAAQBiCdBhpNAAAkBiBRBh2JBhxTBhufAAF-BhwbAAFYAABEBh1hBh0lAAFCAABcAAB4BiAhBh_lBh-TBh7fAAE0Bh9bAADcAABEAAAqAABcAADkAACqAACwAAGmBl8jBkVPBjKNBiJnAAF4BinZBiQhBiNTAABYBiPJAABgAAAYBiSXAAAwBiidBidJBiWTAABWBicRBiZbAABwBibfAABOAABEAACABihRBiglAAFAAABaAACoBimJBilTAABWAACIAACuBizhBiuXBirJAABgBitTAAC-AAAYBiydBixlAAFAAADEAAA4BjJTBjEXBjDRBi-bBi5fAAEmBi7JAAAqBi9lAAFAAAF6BjCfBjBdAABOAADyAABEAAAsBjIdBjHlAAFAAADEAAA4AAGcBjgdBjNlAAFABjPnAAHKBjfZBjahBjZXBjUTAAC-BjYRBjXJAADIAAAYAAAiAAAoBjeJBjdTAABWAADKAADCAABGBkEnBjvZBjklAAFABjqhBjnTAAGcBjpJAAEAAAAYBjuJBjtTAABWAADKAADCBkDbBkCfBjzlAAFABj7hBj2JAAEABj6TBj5RAAB-AAAsAAAYBkBJBkATBj_RAAEoAAAsAADKAADCAAGaAAHcBkUZBkTRBkOhBkNXBkKTAAC-BkMJAADIAAAYAAAoBkSJBkRTAABWAADMAADGAAAgAAA8BldNBk8JBkZhAABgBktTBkcXAAAqBkkdBkjZBkgnAAA-BkilAAFAAAGuAAByBksbBkrZBkqfBkpRAAAyAAAaAABKAAByAAGqBk7nBkwlAAFABk6fBkzdAAHKBk5bBk4RBk3ZAAAyAAByAAAaAAGwAAGoAAGeBlcTBlLhBlAXAAC-BlKZBlHfBlEnAAGcBlGlAAE0AAGuBlJlAAFAAAFGAAByBlNlAAFABlbXBlaRBlZfBlUdBlTnAAHKAAEABlYbBlXZAAAyAAByAADwAAD-AAAaAABaAAAYBlldBlglAAFABlkXBljnAAHKAAAQAAAoBl7nBl6XBl5ZBlqlAADEBl4RBlzhBluTAAC-BlybBlxfAAAyAABOAADSBl3bBl2fAAAyAABOAADSAAAaAAByAAAoAAAOBnmnBm5lBmUZBmBXAADEBmTNBmEPAAAQBmOTBmHhAAFOBmNJBmKdAAA-BmMfAAH6AABKAAEKBmSJBmRhAADCAAB4AAAYAAAoBm4PBmXNAAAQBmphBmoXBmfdBmcTAABiBmeJAAEAAAAYBmnfBmiJAAD-BmmRBmlTAABiAAAYAAAsAAGaAAAoBm3XBmwdBmvJBmuTAADsAAB4AAEKBm2fBm1RBm0bAAFqAAHcAAAsAAGaAAAoAAByBnPPBnONBnNXBm-dAAAOBnAZAAAwBnMbBnHhBnEJAAEABnGTAAFyAAAYBnLJBnKTAAAqAAB4AAEKAAHYAABcAADOBnlNBnkXBnjZBnUdAAA4BnibBnbTBnafBnZRAAAyAAAaAAECBnhJBngfBnfRAAAyAAAaAAECAAAYAAD4AAByAABcAADOBoCNBoBPBoAZBnrXAAAwBn_dBn0TBnvJAABWBnzhBnylAAHeAABcAAEKBn-hBn3fAABOBn9RBn8JBn7bAABwAABEAAAYAACqAAB4AACwAAGmAAEEBoWdBoVlBoURBoTXBoSZBoJfAADABoNTBoMbAABoAABEBoRhBoQbAABoAABEAAB4AAGmAAAoAACqAADOAADUB0FVBueLBq9jBpkNBodlAADOBpDnBogdAADUBoiPAAEEBokXAAAoBo0TBonZAAGmBozfBouBBorbAAH-BotRAAAmAABoBoyRBoxbAACiAAEGAAAsAADABo2ZAAGmBpCfBo9BBo6bAAH-Bo8RAAAmAABoBpBbBpARAACiAAAsAAEGAADABpFXAAAoBpjZBpIPAAByBpehBpLTAAB4BpbdBpUbBpPBAABsBpRRAAC8BpTJAAEKAAAUBpWfAAGaBpaRBpZBAAAmAABEAAFqBpdJAAEKAADsBpiTBphJAAAYAAEAAABiAADEBqWPBpnnAAEEBppZAAByBqFlBpsXAABcBqEdBp9RBpwbAAGyBp4TBpzhAAB4Bp1BAAHuBp3fAAECAABEBp8JBp7hAAEKAAGcAAAqBp_fAAECBqDBBqCbAABsAAAyAAAsAAA4BqVXBqMTBqJJAAAYBqLhAAB4AADCBqUhBqPJAAEKBqTdBqSfAABKAAH6AAA-AAFOAADEBqqXBqZlAABcBqpnBqcdAACwBqeZAAGmBqkTBqhhAAB4BqjJAAAYAADCBqohBqnJAAEKAABWAAHeAAAQBq8ZBqtnAAGmBq3hBq2dBq1lBqyTAAB4Bq0JAAEKAAAqAAAQAAAOBq7JBq6TAAAYAAFyAAEAAAAwBszNBsynBrZZBrCPAAByBrEdAAA8BrGlAABGBrQBBrPfBrKbAAGWBrMRAAAmBrOXAAAoAABoAACKBrYbBrTXAAAoBrXRBrWfAAAyAACKAAFwAAE2BsXhBruTBrdXAAAoBrflAADKBrtfBridAADMBroRBrlbAAB-BrnBAAAmAAEGBrsBBrrbAAGSAABoAAAsAACKBsAPBrxlAAAQBr_fBr0dAAAOBr6bBr3RAAGUBr5BAABmAAAsBr-BBr9RAAAmAAE4AAE2AACKBsWJBsDXAAAoBsFlAADCBsVfBsOBBsJbAAGMBsLRAAAmBsNdAADGAABoBsURBsRbAACgBsTdAADGAAEGAAAsAACKAABWBstPBsaXAAAoBsclAAAQBssfBsfdAAAOBsnRBsmTBsjBAAAmBslbAAGUAAEGAABiBsrBBsqbAABmAABoAAAsAACKBsxTBswJAAAYAAC6AAC4AAB2BtVPBs2ZAAByBtUnBtHhBtAlBs7XAAGuBs9TAAGeBs_JAAEAAAAqBtGfBtDJAAEABtFTAAGeAAFMAACKBtPlBtKXAAGuBtOJBtNTAAAYAAC4AAICBtTTBtSJAAAYAADCAAC4AAB2BudlBtuXBttnBtaZAADEBtghBtdTAABiBtfJAABaAABWBtoBBtnJBtkRAAA2BtmTAAAYAAC4AAC6BtsJBtrTAAAYAAC4AAC6AAB2BucnBt3TBt2ZBtzhAAFOBt1JAAAYAAC6AAAwBubJBuaZBuNRBuAbBt9dAABABt_fAAAyAABOBuIBBuDdAAA6BuHfBuGhAAF6AAGAAABOBuMfBuLhAAF6AAGAAABEBuZBBuUbBuRfAAEQBuTdAABsAABOBuYfBuXhAAF6AAGAAAEmAADgAAAwAAAqAAB2AAGCBx6jBw_NBw-PBvXZBuknAAGmBumlAAHgBuuJBupXAAAwBurTAABWButhAAB0AABiBvWhBvDBBuyRAABeBu8bBu1fAABmBu3TAAB4Bu5XAAAwBu7dAABsAACGBu-XAAAwBvCfBvBdAABOAABoAAFqBvRbBvORBvHXAAAwBvJdAABwBvLTAAB4BvNfAAAyAACGBvQTAAB4AACCBvVdBvUfAABOAABEAADyAAB8BwbnBvalAAAQBvcdAAAOBv2RBvfBAAIABvlhBviTAAB4BvkJAAEAAAEyBvvfBvobAACiBvuTBvtJBvsXAAAqAAEGAAE8AAE-Bv1TBv0JBvzXAAAqAADAAACEAAE0BwMbBwDTBv6hAAB4BwCBBv9fAABmBwBJBwAXAAAqAADAAACEAAAsBwLJBwGhAAEABwKfBwJBAABmAAAsAAE0AAEyBwUhBwTXBwQJAADkBwSTAAB4AAEyAABoBwaTBwZXBwYJAAAqAAE6AABoAADcBwxTBwiXBwfJAAAqBwhhAAB4AAB8BwwdBwvlBwmJAAHaBwsBBwpbAABsBwrhAAB4AAB8BwuhAAB4AAB8AADEAAA4Bw9hBw2XBw1JAADkAAEyBw8dBw7lBw6JAADCAAEyAADEAAA4AAGcAAAMBxTnBxCZAAGmBxSXBxFdAACwBxRfBxMRBxJbAACiBxLBAAA2AACkBxQBBxPbAAGiAAFIAAAsAAFUAAFcBx5dBx4lBxXXAABcBxvRBxkhBxbTAAB4BxjZBxebAAGyBxiPBxhJAAB0AAAqAAAMAAFcBxuZBxnbAAGyBxtJBxsPBxrTAABWAAFmAAAMAAB8AAFcBx3BBx2ZBxzfAAEYBx1bAABsAAFeAAFcAAAuAAAKAAAIBzKNBzJPBzInBybZByAlAAAQByCdAAAOByEXAAAwByWJByPRByITAABWByKBAABeByObByNfAAAyAACKAAE2ByVbByShAAEAByUTAABWAABiAABoByaTByZhAAGcAAEKAAEIByxhByeJAAEABywTByhlAAAQByvfBykdAAAOByqRBynBAAH8BypbAAB-AAE2ByuBBytbAABmAAE4AAAsAACKAAEyBzHTBy0dAAAOBy2lAAAQBzAbBy_fBy6BAABmBy-RBy9JAAEoAAEKAAAsAACKBzGRBzFBBzEJAAAWAAEKAAE2AAE4AAC4AAB2AAAMB0ElB0DnBzeZBzPXAADEBzXhBzSTAAFOBzWPBzVJAAEAAAAqAAAMBzdPBzcJBzbTAABWAAESAAEKAAAMB0CXB0BPBzmhBzjTAABiBzlJAAEAAAEyB0ATBz3bBzuBBzrfAAEQBztdAABsAAFUBz2RBz1JBzydAABoBz0fAAEoAAFUAAEKAAAsBz7dBz6JAADsAAEKBz_BBz-RAAA2AAFIAACkAAC4AAAMAAFcAAB2AADOB4fXB4eZB2fnB1WTB0LlAADEB0vPB0ONAAAwB0QdAAA4B0iLB0TjAAEEB0dbB0cfB0XJAABWB0ZRAAAyB0bBAADQAABqAACKB0hBB0gRAAA2AAGyAAE2B0ufB0pbB0mJAABWB0ohAAGcAADCB0tBB0sRAAA2AAC8AACkAAAGB0xdAAA4B1VLB1EjB01JAAGkB03hAAGcB1DfB0-bB07BAADQB09RAAAyAABqB1CBB1BRAAA2AAG4AADwAAD-B1UNB1NRB1IBAAA2B1MbB1LfAAAyAACKAAE2B1TbB1QJAAAqB1ShAAGcAAC6AAGyAAGCAAAMB10PB1ZNAAAwB1blAADEB1lLB1ejAAEEB1gdAAA4B1khB1jJAAEAAAHaAAB4B1zfB1uRB1pbAAAyB1tJB1shAAEAAADKAAAYB1yhB1xJAAEAAAAYAADKAAAGB12lAADEB2eLB15dAAA4B2dJB2OjB2LfB2EBB1_bAADQB2BRAAA2B2DhAAEKAADcB2KRB2HbAAAyB2JhAAEKAAG0AABqB2NhAAEKAAG2B2WBB2VfB2SbAADQB2URAAA2AAGyAACKB2cbB2bRB2afAAAyAACKAABqAAE2AAG6AAAMB4HPB2iNAAAwB3wLB3LTB22fB2nlAADAB2pJAABWB2xBB2sbAADQB2whB2vjAAFsAAB2AADCB21jB20hAAFsAADCAAB2B3KjB25hAAFsB27JAABWB3DBB2-RAAA2B3CbB3BdAABsAADGAABuB3JbB3IRB3HdAABoAADGAABqAABEAAB2B3vhB3cfB3PlAADAB3XBB3SbAADQB3WJB3VjAAEKAAB2AAHGB3bjB3aJAAEKAAHGAAB2B3ujB3fJAAEKB3nBB3iRAAA2B3mbB3ldAABsAAHIAABuB3tbB3sRB3rdAABoAAHIAABqAABEAAB2AAGGB4GlB4FdB30fAADAB4ARB37TB34BAAA2B36bAABoAABEB39BAAA2B3_bAABoAABEB4EBB4DbAABsAABuAABqAAAIAAAKB4dLB4cjB4XTB4QlB4NhAABiB4PJAAEIAAEAB4WNB4TJAAAqB4VhAAESAAEAAAAQB4bJB4ahAAEKAAGGAAG6AAB2AAAMAADiB7FnB5gPB5LNB4klAAAQB5KfB4ndAAAOB45BB4qbAABmB44RB4vTB4uZAABeAADiB43hB4yJAAEAB42LB41ZAABeAADiAAAYAABiAABoB5JbB5IRB4_TB4-ZAAAyAADiB5HhB5CJAAEAB5GLB5FZAAAyAADiAAAYAABiAABqAABkAAG-B5fLB5OjAAEEB5elB5XhB5WZB5TTAAFOB5VJAAEAAAAqAADiB5dZB5cJB5bTAABWAAB4AADkAADiAABcAAAoB7ENB6TlB6SZB55TB5mhAAFOB54LB5tdB5qjAADOB5sJAAA-AAC6B53fB5wJAAH6B50bB5zjAADOAAC6B52jAADOAAC6AABIAAAMB6RJB6QLB6BdB5-hAADCB6AjAADOAAB4B6JbB6IfB6FBAAEQB6HRAAAyAABqAABIB6PBB6MhAADCB6OjAADOAAB4AABkAAAMAAG6AADiB7DfB68JB67ZB6idB6dRB6aTAAA-B6chAADGAABiB6hjB6gLAADUAAAMAABcB6ubB6lRAAAyB6tBB6ohAAGMB6sjB6rLAAH-AAAMAABcAABqB66BB65RB6yTAAAWB64hB63LB62jAAEKAABcAAAMAABiAABoAABkAADiB7ChB7BZB7ATAAGcAAG6AADiAAHCAAG-AAGIB8JlB8IdB7jNB7ijB7LLAADOB7hPB7cTB7bZB7QfAABOB7WRB7TBAABeB7VbAABwAABEB7YJAABWB7ahAAHeAAB8AADiB7ghB7fJAADCAAAYAAGGAAAMAAB2B8HPB8AhB7_ZB7sfB7pTAAE0B7rJAAD-AAAqB76RB7zTB7wBAADeB7ybAADcAABEB75JB74jB73LAAEKAAAoAAB2AAAqB7-BB79bAABsAABuAABqAADiB8GTB8FJB8EZAABWAADiAAGEAAGGAAGIAAHAAAHECI6nCDTZB_WPB9VlB8QNAAAQB8SXAADEB8mLB8VVAAByB8fTB8YhAAFOB8ajAAEEB8eDB8dJAABWAADkAACQB8lJB8ihAAEAB8kjAAEEAAB4AAAqB9UVB9NTB8qhAAFOB9MDB87bB80fB8vjAAEYB8xBAADYB8zRAAAyAAA2B86dB83BAAEgB85RAABAAAA2AAAAB9FBB8-RAABqB9EfB9BjAAEYB9DJAABWAAEKAACUB9LfB9IjAAEYB9KJAABWAAEKAABEAAAkB9TJB9QjAAGmB9ShAAEAAAESAAAqAAAoB_VfB-iNB9ZdAAAOB9bXAAAwB-BVB9ejAAGmB9wTB9nbB9iRAAAyB9mDB9lBAADYAAA2AAFAB9vBB9qLAAByB9sJAABWB9uhAAGcAAEKAABsB-ADB97RB90LAAByB92BAABqB96JB95bAAAyAABsAAEIB9_BB9-bAADYAABoAAA2AAFAB-hjB-ShB-FTAAGcB-RDB-MBB-JJAAEAB-LLAAEEAAAYB-OJAAEAB-QLAAEEAAAYAACQB-gTB-ZbB-WJAABWB-YLAAEEAABaB-fDB-cLAAEEB-eJAABWAABaAACQAABiAABcB_CLB-lVAAByB-njAAEEB-7TB-6XB-rdAAA4B-xRB-uJAABWB-whAAGcAADCB-5DB-4BB-1JAABWB-3bAACyAAGyAAHuAAFAAABcB_BDB_AJB-_hAAEAAAB4AAHaAAFAB_MJB_FTAABWB_JVB_IjAAGmAADOB_LhAAEAAADKB_UhB_PTAAGcB_TVB_SjAAGmAADOAAAYAADCAAA0CASlB_ZXAADECARNB_wVB_dLAABGB_pTB_ghAAFOB_ijAAGmB_oJB_ldAAA-B_nfAAH6AAAAAAEKB_vJB_sjAAGmB_uhAADCAAHWAAEqCAQLCABTB_0hAAFOB_6dB_3jAADOB_5JAAA-AAIECAAfB_9JAAH6B__jAADOAAIEAAAACAPJCAIdCAFhAADCCAHjAADOAAB4CAODCALhAADCCANjAADOAAB4AACQAAEqAAH2AAASCDSfCB7jCAWVAAGmCBKLCAxhCAaTAAGcCAcJAAEKCAwNCAvXCAgdAAA4CAoRCAjbAAAyCAnBCAmDAAAuAAG6AABsCAuBCAtDCAsbAAF0AADmAAG6AAAUAAEqAAASCBJJCA0TAAGkCBIXCA3dAAA4CA_bCA6RAAAyCA-BCA9DAAF0AAHUAADeCBHBCBGDCBFNCBERAAAuAADcAAASAAHUAABsAABiAADoCB6XCBhTCBOdAAA4CBYbCBRhAAGcCBXDCBWNCBVJAAAqAADoAAASAAAMCBgNCBfRCBchAAGcCBeJAAAqAADoAAHyAAASCB5hCBwRCBlbAAAyCBvDCBodAAA4CBuBCBtJCBsNAAHwAAASAAAYAABsAAAMCB4BCB3DCB0dAAA4CB2bAAF0AAHyAAAMAAAaAAH0AAH2CDRLCDQNCCjVCCAdAAA8CCCXAAAoCCSTCCLbCCGRAAAyCCKBCCJDAADYAAFAAAA2CCRBCCQDCCPRAABqAABoAAFAAABsCCaRCCZDCCWbAAAyCCYBAABqAABsAAFACCiBCChhCCgbCCfDAADYAAFAAABoAABiAAA2CDPXCC4TCCndAAA4CCvRCCqbAAAyCCuBCCtDAAAuAAFAAABsCC3DCC2BCCzhAAGcCC1JAAAqAADoAAHuAAFACDODCDDRCC8dAAA4CDCJCC_bAAAyCDBBAAAuAABsAAH4CDFdAAA4CDNBCDMJCDLbCDKhAAFkAAB4AAGyAAH4AAHuAAFAAABcAAASAADqAAA0CHfPCGyfCEzNCEyXCDZdAAAOCDblAAAQCEFbCDeRAAEmCDyhCDrVCDiTAAFyCDkLAAAoCDmJAAEACDqDCDpBAAFuAAAsAAEyCDxjCDwDCDvBAAF0AAAsAADiAAHkCEETCD9VCD2LAAAoCD4JAAAqCD8DCD7BAAFuAAAsAAFCCEDjCECDCEBBAAF0AAAsAADiAAHkAAFECEdhCEUjCEJLAAEECELJAAEACENTAAFyCETDCESBCERRAAF2AAFgAABsAAEyCEcVCEbDCEaBCEZRAABqAAFgAABsAAFAAAHkCExTCEwRCEvBCEoDCEjLAAAuCEljAAF2CEnJAAAqAAEKCEuVCErLAAAoCEtJAAAqAAFCAADiAABsAAFgAAFEAADWCFnLCFEVCFDXCE4lAAFGCE-TCE7JAAAYCE9hAAGeAADCCFChCFBJAAEAAAEwAAFEAADWCFGjAAEECFmDCFdJCFclCFLhAAD-CFbXCFaTCFPdAADsCFVRCFSbAAEoCFUBAACCAABsCFZBCFYbAACyAAFgAAAsAAB4AADWAAHkCFlTCFkXCFjhCFilAABiAAHkAAHiAADWAAEwAADiCGxDCGwVCGvXCGYTCF7hCFybCFvBAAHOCFxRAAB-AAAsCF0dAACICF2lAABiCF6BCF5RAABqAAFgAABsCGJjCGCbCF_BAAF0CGBRAACiAAAsCGEdAACwCGIBCGHRAABqAAFgAABsCGXJCGMdAADsCGSbCGPBAAEOCGRRAAEoAAAsCGWBCGVRAABqAAFgAABsAAEKCGqjCGblAABcCGjBCGebAAF0CGiJCGhhAAEAAAFEAAEwCGpRCGmbAACiCGodAACwAABsAAAsCGuhCGtJAAEAAAEwAAG8AADWAAGYAAAkCHelCG1NAAAQCHdXCHIVCG5LAAGuCHHdCG8jAABcCHCTCG_hAABiCHBJAADsAAEKCHGJCHFhAAEAAAG8AAEwAAAACHcLCHbDCHUTCHTdCHOhAABiCHQjAAEECHSJAADsAAHiAAAACHaJCHXjAAEECHZhAAEAAAB4AAEwAADiAAGYAADWAAA0CI5NCI4XCILlCH2VCHlLAAAoCHvTCHohAABiCHqjAABcCHuDCHtJAAAqAAEKAAAMCH1JCHyjAABcCH0hAADCAAFsAABWCIKLCIBTCH6hAABiCH8jAADOCIADCH_JAAAqAAB0AADiCIJDCIEjAADOCIIJCIHhAADCAAB4AABWAADiAAByCInVCIOLAAAoCImjCIfhCISdAACwCIefCIZRCIWTAAB4CIYJAADkAABWCIbTAAB4CIdJAADkAABWAAAACIlfCIkJCIjTAAAqAAFEAADoAAA0AADqCI3fCI2jCI1LCIwhCItJAAEKCIvTAAESAABWCI0TCIzJAAAqAADoAAFEAAByAAHkAAA0AADWAAASCPOlCPNdCM6XCKtNCJSVCJBLAAAoCJDjAABcCJRPCJGZAAAwCJMTCJJJAAAqCJLhAABiAAEKCJQhCJPJAADCAAGkAAGcAAEECJ4TCJbZCJWPAAAwCJYhAABiCJaJAAAqAAEACJ3jCJeLAADOCJsRCJhbAABoCJrDCJkhAABiCJqPCJnfAABOCJpBAAFwAABEAAByAADiCJ2PCJvfAABOCJ1BCJ0DCJzbAAE2AAAyAADiAAAsAAByAAGmCKYZCJ7PAAAwCKTLCJ-jAADOCKSDCKJRCKCbAABoCKIhCKFBAAAuCKHfAADAAABEAAB4CKRBCKQhCKNbAACkCKPfAADAAACiAAB4AACqAAB2CKXhCKWJAADCAAAYAAGeCKsDCKrjCKcLAADOCKqPCKlRCKgbAABoCKkJCKjhAADCAAGcAAAYCKphCKoJAADCAAAYAAGcAAByAAGmAADiCL5jCKwVAABcCLkLCK3TCK0hAABiCK2JAAEIAAEWCLPJCK6hAAEKCLODCLFRCK-bAABoCLABAAFwCLEfCLDPAAECAAASAABECLNBCLIbAAE2CLMfCLLPAAECAAASAAB-AACAAAGGCLjPCLiDCLbRCLUbAABoCLaZCLXBAACWCLZfAADAAABEAAEwCLhBCLefAAECCLgbAAE2AAGOAAAWAABSAAASCL4DCLvRCLobAABoCLuZCLrfAADACLtBAAFwAABEAAGYCL3BCL2ZCLzfAADACL1bAAE2AAGQAAGYAAAmAAAkCM5LCMOVCMNPCL-fAABKCMGhCMBJAABaCMDTAABiCMFZAAByAAEwCMMJCMJTAAAYCMLZAAByAAGcAAEWAAASCM4DCM3ZCMgRCMTfAADACMfPCMaTCMXBAACWCMZbAABoAABECMcBAACWCMebAABoAABEAAASCMsTCMjfAADACMrBCMmhAABiCMqJCMpPAABWAAASAAEWAACqCM2BCM1JCMwfAADACM0bCMzhAAE8AAB4AACiAAHoAACqAAGmAAB2AAEuCOMNCN3VCN2ZCNjPCNAfAABOCNCjAAHgCNWTCNNbCNGRAABwCNIJAABWCNKLAAByCNMhAAHeAAEKCNPLAAByCNVBCNSJAABWCNUhAAHeAAEKAABECNiDCNdRCNabAABwCNcBAABqAABECNhBCNgbAACSAACUAAA2AAB2CNxTCNqLCNnhAADKCNpJAAAYAAEACNwjCNthAAB4CNvJAAHaAAEAAAEECN1hCN0JAADCAAEqAACOAADWCOLjCN6LAADOCOKPCODhCOCZCN_TAAHeCOBJAADCAAAYAADWCOJTCOIJCOHZAABWAADWAACaAACOAAH2AACcCPMPCOtVCOSLCORZAAByAADWCOsDCOrjCOqZCObhCOYTAAB4COaJAAB0AAAqCOjRCOebAAGyCOiJCOhTAABWAACOAAEWCOpBCOmbAAE2COofAAEYAACUAAA2AADWAAEuAAAkCPLLCPKjCO3hCO2ZCOzTAAFsCO1JAAEKAAAqAADWCPJTCPIDCO_BCO-JCO9ZAABWAADWAAEWCPHRCPCfAAECCPGJCPFZAABWAADWAAEWAAA2AACQAACOAACcAAAoAAASAAACAAAE"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0311


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0311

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0311
