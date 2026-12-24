module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1236

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [960, 1472, 1472, 1824, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 129, 130, 132, 144, 257, 258, 260, 264, 272, 513, 552, 560, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[65], [66], [68], [129], [40, 528, 544, 1040, 1056], [130], [132], [257], [258], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨102, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨204, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨153, ⟨[(0,6), (4,6), (0,7), (4,7)], [65]⟩⟩,
  .edge ⟨816, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨922, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨1360, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨51600, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1632, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1619, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨52416, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543936, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5312, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨4361, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨27728, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨45312, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨170, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨52313, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41888, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40969, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55296, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨543833, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41738, ⟨[(1,6), (4,6), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5209, ⟨[(0,6), (4,6), (0,7), (2,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨1542, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨543242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4618, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨543850, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5226, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨771, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨41104, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789610, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196704, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨594432, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659717, ⟨[(0,6), (2,6), (0,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365056, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548922, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430341, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4496, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1285, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨789696, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549027, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655372, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨425996, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548873, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430598, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659974, ⟨[(1,6), (2,6), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1481, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨788745, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789593, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1379, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨5132, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨937, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨789152, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365574, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨431104, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨660480, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594950, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨869, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨549061, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589834, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360458, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549792, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨46085, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨550336, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45571, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨550250, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655509, ⟨[(0,6), (2,6), (0,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5269, ⟨[(0,6), (2,6), (0,7), (4,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨788794, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4755, ⟨[(0,6), (1,6), (0,7), (4,7), (1,8), (4,8)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201408, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨41157, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1334, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩,
  .edge ⟨26880, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨197936, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨655552, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196614, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨197891, ⟨[(0,6), (1,6), (0,8), (2,8), (1,10), (2,10)], [65]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨427273, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51465, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330240, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨357008, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨41018, ⟨[(1,6), (4,6), (0,7), (1,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427322, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51514, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨357061, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨427530, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333984, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨352357, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨51722, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792576, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549642, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789002, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360608, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198144, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨589984, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨356768, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨4549, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨352304, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨196661, ⟨[(0,6), (2,6), (0,7), (1,7), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨201125, ⟨[(0,6), (2,6), (1,7), (4,7), (0,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨42586, ⟨[(1,6), (4,6), (0,7), (2,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨550490, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426842, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (0,8), (1,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201888, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨357541, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨854, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨426073, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨553989, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197456, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨553216, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196691, ⟨[(0,6), (1,6), (0,7), (2,7), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨656784, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1436, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨1738, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨196810, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨396288, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨419072, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨674816, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨4806, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨399372, ⟨[(2,6), (4,6), (3,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨42691, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨550595, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362176, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨422156, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨42432, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨417797, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨360646, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51910, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549830, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41926, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨422921, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨697600, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨4768, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4410, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [66]⟩⟩,
  .edge ⟨417846, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨395574, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨430390, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659766, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549008, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594224, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594179, ⟨[(0,6), (1,6), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201020, ⟨[(2,6), (4,6), (0,7), (1,7), (0,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨201228, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨360595, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42252, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52236, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591164, ⟨[(2,6), (4,6), (0,7), (1,7), (0,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591372, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659792, ⟨[(0,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51859, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4444, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨41836, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51820, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395872, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨418656, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨201875, ⟨[(0,6), (1,6), (0,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨789653, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52373, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430688, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨660064, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4716, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨395600, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨696400, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨5286, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨656233, ⟨[(0,6), (4,6), (1,7), (2,7), (0,8), (1,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656649, ⟨[(0,6), (4,6), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201155, ⟨[(0,6), (1,6), (2,7), (4,7), (0,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨789516, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41052, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548956, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4515, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨1589, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨655449, ⟨[(0,6), (4,6), (0,7), (2,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51769, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427577, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨419376, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨656953, ⟨[(0,6), (4,6), (0,7), (1,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589881, ⟨[(0,6), (4,6), (0,7), (1,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590601, ⟨[(0,6), (4,6), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591209, ⟨[(0,6), (4,6), (1,7), (2,7), (0,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426150, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨353872, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨362073, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591449, ⟨[(0,6), (4,6), (0,7), (2,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353024, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨361225, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198057, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (2,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨364886, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨419497, ⟨[(0,6), (4,6), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51872, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427680, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657056, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591552, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45616, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353738, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨430645, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (1,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330954, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4665, ⟨[(0,6), (4,6), (0,7), (1,7), (1,8), (4,8)], [65]⟩⟩,
  .edge ⟨591299, ⟨[(0,6), (1,6), (2,7), (4,7), (0,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197381, ⟨[(0,6), (2,6), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨360556, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427408, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656803, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨419331, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨427667, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657043, ⟨[(0,6), (1,6), (0,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656906, ⟨[(1,6), (4,6), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨364901, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨419482, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨361360, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46179, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41123, ⟨[(0,6), (1,6), (1,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨554083, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42346, ⟨[(1,6), (4,6), (1,7), (2,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30864, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨589932, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201365, ⟨[(0,6), (2,6), (0,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨426090, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655466, ⟨[(1,6), (4,6), (1,7), (2,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201305, ⟨[(0,6), (4,6), (0,7), (2,7), (1,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨196780, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201050, ⟨[(1,6), (4,6), (0,7), (2,7), (0,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨430675, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨553475, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330924, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨353708, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨198042, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (2,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨655526, ⟨[(1,6), (2,6), (1,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591254, ⟨[(1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788880, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788933, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51653, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201738, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨590736, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590789, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789190, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30729, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201785, ⟨[(0,6), (4,6), (0,7), (1,7), (2,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨197577, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨365621, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (1,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395978, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨418762, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨426176, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1708, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨430435, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨353948, ⟨[(2,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨361996, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591509, ⟨[(0,6), (2,6), (0,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365664, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395782, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨417948, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨426133, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46160, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨418566, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨426902, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (1,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656278, ⟨[(1,6), (2,6), (0,7), (4,7), (0,8), (1,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395525, ⟨[(0,6), (2,6), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨395676, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (3,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨656293, ⟨[(0,6), (2,6), (1,7), (4,7), (0,8), (1,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨554064, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365651, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨395948, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (3,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨418732, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨590684, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197532, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "A72HATVPAGwNADrVAAGFAAAEABijAAJnAACaAALZAAAYAAxTAAWRAAPDAADoAARJAAAMAATLAAAQAAVBAABgAAAAAAYDAADoAAofAAblAAHqAAdLAAAQAAlJAAgbAAA-AAkXAAjdAAAUAADgAAC4AAnhAADAAAEcAAqhAADAAAsLAAAQAAwJAAvBAAAGAAEeAAEcABLRABAfAA1lAAHqAA_hAA4BAABgAA6JAAAMAA8DAADqAA-LAABCAAAAAABEABKhABDDAADqABFBAABgABHJAAAMABJLAABCAAAAAABEABhhABODAADqABYfABXBABSlAAHqABUJAAAGABWLAABCAAAIAAA8ABgbABbLAABCABfJABeBAAAGAAA8AAAIAAAeAABEACgDABlTAADoACTRABoBAABgABqZAAAYABynABtLAAAgABvJAAAMABxhAAB6AADKAB-fAB1bAAD-AB9hAB4lAAB8AB8XAB7dAAAUAAEAAAC4AABEACShACHXACCJAAAMACELAAAgACGlAAGOAAGMACRlACQdACLJAAAMACNLAAAgACPbAAGKAAGIAAAoAAC4AABEACVLAAAgACfJACYBAAAGACaZAAAYACenACdhAAB6AAGUAABGAAAIADIBACjJAAAGAClRAABgACnZAAAYACvTACqLAAAQACunACthAAGGAACcAAEYADHnAC-lACzXAABSAC5bAC4LAC3hAADCAACcAAAIAC9LAC8hAADCAACcAAAIADGfADFXADCdAAAUADEbAAAmAAIAAAH4AABcAABeADKZAAAYADkRADRTADOJAAAMADQLAAAQAAAAADjnADUJAAAMADafADZhADYLAADCAAAAAACcADilADhLADeXAABSADghAADCAACcAAAAAABcAABeADqTADpnADohAAGGAACcAABGAAA8ADtFAAAEAFJjAEoDADxLAAAgAD_JAD0BAAAGAD-RAD3TAAAKAD5ZAABOAD7nAACaAD9hAADqAABEAABQAEdTAEChAADqAEEZAAA2AEGnAACaAEcRAERfAEKbAAAuAEMlAAHqAEQdAEPXAAC2AAC4AADIAETBAAA8AEblAEabAEXXAAHmAEZdAAHoAAAoAACAAAHkAAEcAEfhAADqAEnBAEmRAEjZAAAaAElnAACaAABEAAAIAAFcAFITAExLAEsZAAEOAEunAACaAEwhAABCAAB0AE9JAE0BAAAGAE8RAE3ZAABOAE5nAACaAE7hAADeAAB0AABQAFHBAFGRAFBhAAHiAFDZAAAaAFFnAACaAAB0AACUAAAAAAAyAGJDAFwBAFjTAFORAAA8AFQZAAA2AFinAFTLAAAgAFZfAFWJAAAGAFYhAAB6AACYAFhlAFcXAAC8AFgbAFfdAABaAAAoAAAeAABwAAByAFlLAAAgAFnJAAAGAFvhAFqnAAB6AFuZAFtRAAAaAAAIAAByAADAAGIRAF9TAF0ZAAA2AF8nAF3JAAAKAF5LAAAgAF7hAAB6AADKAAByAGDZAGAJAABOAGCLAAAgAAFcAGHhAGGnAAB6AAByAADAAABQAGvTAGeRAGTZAGOJAABOAGQLAAEOAGSBAAAaAAAAAGdnAGchAGXBAAFqAGZJAAHYAGbLAADCAAAAAACcAAByAGuBAGlZAGiLAAEOAGkJAAAGAACUAGtnAGoJAAAGAGsLAGrhAADCAACcAACUAAByAABQAAAyALMLAIBJAHaRAG1TAAAIAG3ZAABOAHJnAG6DAAAgAHCVAG9jAADkAG_FAADmAHBhAADCAACcAHEhAADCAHIjAHHFAABWAAAyAADAAHLDAAAgAHTFAHOVAADmAHSjAHRhAAG-AABEAAByAHZjAHYVAHXhAACYAABEAAAyAABeAHcBAAAGAHeDAAAgAIATAHhZAAEOAHxnAHqFAHlVAAHsAHnjAABWAHphAADCAACeAHwVAHtjAAGEAHvhAADCAACcAABQAH5VAH0FAAHsAH4jAH3hAADAAAEeAABGAH_jAH-FAH9hAAG-AAEeAABQAAByAAA8AJzTAIEZAAEOAIcnAIPVAIIjAAGEAIKDAAAgAIMFAAHsAIOhAADCAACcAIbRAISBAABqAIUDAAAgAIWhAADCAIaFAIZjAABWAADiAAAqAAAMAJEVAIfFAAHsAIjRAIiBAABqAAAqAJDjAIwfAInlAAGCAIvBAIqbAAAmAIuXAItdAAGAAADgAAC4AAAqAI6XAIzhAADAAI1DAAAgAI5BAI4lAADsAAF8AAAqAJCbAJBBAJAlAI_dAAF-AAAoAAC4AAAqAAAeAAEuAJyRAJXfAJIBAABqAJKbAAAkAJWdAJNXAAGAAJVlAJQDAAAgAJUFAJTjAABYAAByAAAqAAC4AAIMAJxjAJuFAJlXAJclAAIQAJeBAABqAJgDAAAgAJkbAJjhAAG-AAIOAAH-AJtbAJoBAABqAJslAJrdAAISAAAoAAC4AAH-AJwBAABqAAAqAAByAAAMAJ1DAAAgAK5FAKiVAJ_jAJ6ZAABoAJ8nAABWAJ-hAAG-AABEAKbRAKCZAABoAKEBAABQAKahAKRfAKIlAAC-AKKnAADCAKQXAKNbAAEmAKPdAAEoAAHEAAC4AKZbAKYlAKVXAAHGAKXdAAHIAAAoAAHCAACEAADiAKhhAKeZAABoAKgnAADCAAEuAADeAKujAKtBAKsRAKnZAAAaAKpnAABWAKrhAAG-AABEAAAMAAASAK4hAK3RAK0ZAKzBAAAaAAASAK2nAADCAAByAAAMAADAALLBALKRAK9ZAAAaALJVALEjALBnAAFQALDhAAF6AABEALInALHhAADCAACcAABeAAAyAADYAAAqAPOJAMfRALQZAABOAL2TALTDAAAKAL1FALWVAADmALwjALZBAAAGALjlALcfAABYALeXAAIIALibALhdAAH6AAAoAAGqALlnAABWALtfALsXALpbAAA-ALrdAAAOAAGuAAC4ALvhAAIWAAH2AL0nALzhAAHYAABCAAByAAACAMeVAMJjAL6nAADkAL8FAADmAMElAL_fAAGYAMDDAMChAAHKAABEAAACAMIhAMHDAAHKAAACAABEAMLFAADmAMdnAMSlAMRDAMQhAAB6AABCAAACAMcfAMbXAMWbAAA-AMYBAAAGAMadAAAOAAEAAAE4AAFCAAFEAAAQAMhBAAAGAOdFANyVAM7jAMmZAABoAMonAABWAM2TAMxlAMsfAABYAMuDAAAyAMwhAADAAAEeAMzDAAAyAM1hAADAAAEeAM6hAM5DAACcAAA8AABEANXTANWhAM_ZAABoANBnAAEsANLfANElAAHyANKXANHdAAEoANJbAAA-AADgAAC4ANVbANSlANPXAACkANRdAAHwAAAoANUDAAAyAAHuAAAeAABCANZZAABoANxnANofANdbAAA-ANjXANihANhDAAB6AAA8AABCANnhANmDAAB6AAA8AABCANwlANvbANuDANthAAB6AABCAAA8AAAeAAFCAAFEAOSjAORDAOQTAN3ZAAA2AN5nAABWAODfAN8lAABYAOCXAN_bAAA-AOBdAAC2AADgAAC4AOJXAOGlAAH4AOIhAACcAAH2AOPbAOOlAONdAAH6AAAoAAC4AAAeAAAQAABmAOcTAObDAOWZAAA2AOanAOZhAAB6AABCAAByAABmAAAQAPNDAPMTAOhZAAA2AO9jAO8VAOlnAAGiAOvlAOofAACwAOqXAADsAOubAOtdAAGmAAAoAAAeAO1bAOyfAAA-AO0hAADAAAGkAO7dAO6fAO5XAAC2AAC4AAAeAADgAABQAPLnAPClAPBhAAB6AABCAPKfAPJXAPGdAAA0APIbAAA-AAEAAAIGAABMAABGAAB2AAACARsTAQlDAPSZAAA2AP0VAPpjAPWnAAGiAPYFAAAyAPilAPbfAACwAPfRAPeBAAA8AAAqAPhhAADAAAEcAPoBAPlRAAA8APnhAADAAAEcAAAqAPvRAPsBAAA8APuFAAAyAAAqAPznAPyhAAB6AABCAAEuAQkRAP_nAP4hAAB6AP6BAAA8AP-FAP9jAABWAABCAAAqAQjjAQWbAQDfAAAuAQNlAQKFAQHXAAH4AQJdAAIAAAAoAQMBAAA8AAAqAQPBAAA8AQVFAQUXAQThAACcAAH2AAC4AAAqAQifAQhdAQaBAAA8AQgFAQdlAABYAQfXAAC2AAC4AAAqAAIMAAH-AAByAAAMARrFAQ-VAQzjAQqZAABoAQsnAABWAQwRAQvBAABQAAAAAQyhAADAAAEcAQ9hAQ2ZAABoAQ4nAAEsAQ8RAQ7BAABQAAAAAAEuAABCARgjARfBAReRARDZAAAaARNlARGXAAIGARIfAABYARMbARLdAAEAAAAoAAH-ARPnAABWARXbARWXARTfAAAmARVhAAGUAAH2AAC4ARddARcfARbXAACiAAC4AAH-AAIMAAAMAAAAARqRARpBARkZAAAaARonARnhAAFqAABCAAByAAAAAAAMAAACATURATTVASojASHBARyZAAAaAR0nAAFQASAlAR3fAACgAR5FAABQAR7XAADsAR_DAR-hAACeAABEAAACASGhASDFAABQASFDAACeAAACAABEASnFASKZAABoASYfASNnAABWASPlAABYASXXASSbAAEmASWDASVhAACcAABEAAAAAAC4ASanAABWASmbAShXASghASfDAACcAAAAAABEASlhASkDAACcAAAAAABEAAGIAAAqATAFASrZAABoAS1fASuBAABQAS0hASzDASynAAB6AAFEAAAAAABCAS_lAS-nAS5BAABQAS9DAS8hAAB6AABCAAAAAAFEAAFCATSBATDZAAAaATRnATKlATJDATIhAAB6AABCAAACATQfATPDATOhAAB6AABCAAACAAFCAAFEAAAqAAAQAAAIAoBZAYOnAUljATaVAAByAT8TATdDAAA2ATfFAABWATtBATiRAAAaAToNATlJAAFeATnLAAFEAACUATsJATrLAAGQAAACAAAMAT1NATwLAAFEAT0JATzRAAEuAABQAAAAAT7RAT6JAT5LAAAIAAACAAAqAABQAUQRAT_FAABWAUBBAAAaAUJNAUEJAAEuAUIDAUHLAAG6AAFcAAAyAUPDAUOJAUNLAAEQAAAQAAAqAAAyAUSFAABWAUcNAUbBAUWJAAFeAUaLAUZDAAG6AAAyAAAIAABQAUkDAUjBAUiJAUhLAAAAAAAQAAAMAABQAAAyAVLTAUoDAAA2AUqhAABEAVKFAU7BAUuVAABoAUwRAAAaAU2JAUzNAAAqAU1LAAGQAABCAU6NAU5LAAFGAACYAAAMAU9VAABoAVJRAVEJAVBNAAEyAVDLAAAIAABCAVILAVHNAAFGAADiAAAAAACeAACcAXZVAVOFAABoAWMRAVRBAAAaAVhDAVaJAVVLAAEQAVXNAAAMAVZhAAB6AABCAVgNAVdLAAA6AVfhAAB6AADKAAAqAVpJAVkNAAAMAVoLAVnhAAEcAACcAAACAV_fAV-LAV1XAVubAAAeAV0NAVxlAAC4AVzdAAAoAAEAAAAqAV9hAV4bAAAeAV8lAV7NAAH2AAAqAAH4AACcAAAAAWLlAWKLAWJNAWEXAAC4AWIbAWHdAADgAAEwAAA-AAAqAAAAAAH8AWgDAWXNAWQLAAA6AWWJAWTBAAAwAWVhAAB6AAGUAAAIAWZhAAB6AWfBAWeLAWdJAAAAAADeAABCAAGUAXYBAW_NAWkJAAAwAW2lAWtbAWoXAAC4AWqfAAAmAWsdAABaAAAOAW1fAWwXAAC4AW0LAWzhAAH2AACcAAAIAAA-AW-fAW5bAAAmAW9dAW8XAAAoAAH4AAIAAAICAXPlAXOJAXNLAXIbAXFdAABaAXHhAAFoAACcAXKXAAC4AXMhAAFoAACcAAACAADYAXXfAXWXAXTbAAAmAXVdAAAoAAIAAAH4AAHqAAA8AX5RAX4hAXdBAAAaAXfDAAB6AXnJAXiLAAEcAXmNAXlFAAEyAAAyAAAQAXvfAXuFAXtLAXsNAAG0AAASAAAAAAAyAX3lAX2NAX1LAX0FAAG0AAAyAAAAAAASAAGeAADAAYNhAX8DAAB6AYMBAYFJAYALAAFoAYENAYDFAAAqAAAyAAAQAYLNAYKLAYJFAAG0AAAyAAAIAAAMAAA8AADAAf0fAbTVAYSFAABoAaqjAYVlAABwAZJTAYYDAAA2AY0LAYnJAYcBAAGQAYeNAAAQAYgRAAAIAYmXAYjbAAGIAYldAAAoAAB4AAHSAYpNAAAQAYzBAYsRAAAaAYyXAYvbAAAmAYxdAAAoAAEaAAHQAAAqAZCBAZBNAY4JAAAwAY6bAAAmAZAdAY9RAAAaAY_XAAAoAAHQAAEaAAACAZIJAZHNAZGhAADAAADCAAACAAAAAZzRAZMBAAAaAZkLAZZNAZQJAAAMAZSbAAAeAZUhAABCAZYXAZXdAAAoAAEaAACkAZjJAZcDAAEQAZiXAZfbAAAeAZhdAAAoAAB4AAHcAAAqAZuNAZnJAAAMAZtXAZqbAAAeAZsdAAAoAAEaAABsAZyDAZxhAAHWAADCAAACAabJAaCNAZ3BAAAwAZ7LAZ6DAAA6AAA8AaBXAZ-bAAH-AaAdAAAoAAB-AABsAaUBAaNLAaGDAAAAAaMXAaJbAAAmAaLdAAAoAAEGAAHcAaTXAaQbAAAmAaSdAAAoAAB-AABsAaaLAaZDAaYhAAHWAAHaAAA8AAB2AapLAagNAafhAABCAAHYAaoBAanXAakbAAAmAamdAAAoAAEaAAHQAAAqAAAIAbSNAa_JAa2DAavLAAA6AaxBAAAwAazTAAA2Aa1RAAAMAAIKAa4BAAAwAa-LAa7TAAAQAa9RAAAMAAA8AAHMAbJDAbIBAbDRAAAaAbFTAAA2AbHLAAA6AAAIAACIAbRLAbQBAbNRAAAaAbPTAAAQAAIEAACIAAHMAACaAdTTAcORAbXBAAAaAbZDAAA2Ab7LAbsNAbdFAAFGAbpjAbglAAFCAbiJAAAIAboXAblbAAAeAbndAAAoAAEaAAE-AbrJAAAIAACIAbuJAAAIAb6jAb5FAbylAABYAb4XAb1bAAAeAb3dAAAoAAEaAABSAAAqAACaAcHjAcAFAb_hAAEiAADCAcGNAcFhAcEJAADeAAAAAADCAAACAcNFAcMNAcLJAAEyAAAAAACaAAHMAdAjAcrFAcSlAABYAcYNAcVLAAFGAcXhAAEiAADCAcqXAcbDAAA2AclBAckJAcfLAAGQAchbAAAmAcjdAAAoAACCAAAMAcpLAcohAAEiAAGSAABmAABSAc_BAc2JAcvLAAGQAcxDAAA2Ac1NAc0hAAG8AADCAAACAc4DAAA2Ac-NAc9LAc8hAABCAAHOAACUAAAMAABQAdSJAdDDAAA2AdLBAdGLAAGQAdKNAdJFAAAqAAHMAACaAdRLAdQNAdPFAAFGAABQAACaAAGaAADkAejRAeQjAd3FAdYlAABYAdqNAdbJAAEyAddbAAAeAdlLAdghAABCAdkXAdjdAAAoAAEaAACkAdpdAdoXAAAoAABsAAEaAd2XAdtbAAAeAdvdAAAoAd1hAdyBAAAaAd0DAACcAAD4AAGGAABSAd5BAAAaAeJNAeCLAeBDAd-JAAEQAeAhAABCAAH0AAAyAeIJAeHDAeGhAAHAAADCAAAyAAFcAePJAeOLAeNDAAEQAAAyAAAQAAAqAeiNAeTBAAAaAebFAeaLAeXJAAEyAeZDAAACAAGgAAGEAehJAegDAefLAAEQAAGEAAAyAACIAACaAfjjAfKNAe7FAeolAABYAe2JAevLAesBAAAqAeuDAAACAAA8AexbAAFWAe1dAe0XAAAoAABsAAB-Ae6LAe5hAABCAAHYAAAIAfJBAfEJAfDDAfALAAAAAfChAADiAADCAAAyAfILAfHhAABCAAHYAAAIAABQAfaFAfZhAfOlAABYAfYXAfXLAfWJAfTBAADKAfVDAACcAAA8AAAMAAAQAABSAAGGAfiBAfhJAfgLAffDAAAAAAAyAAAQAAAMAABQAfzJAfyLAfxNAfsFAfpDAAACAfrBAAAqAAA8AfwDAfvBAAAAAABQAAAyAACaAAGEAADkAkYNAh9JAgoLAgBVAf6RAAAMAf8TAAAQAf-BAAAwAgADAAA6AAA8AgJRAgETAAAIAgGFAAEyAgIDAAEQAAAyAgZjAgSFAgNBAAAqAgPTAAFGAgRDAAACAAA8AgYBAgVTAAGQAgXDAAAAAAAyAABQAghBAgcTAAGQAgeFAAAqAggDAAAAAAAyAgnFAgkTAAFGAgmDAAACAAA8AABQAg-RAgrVAAAMAg1TAg0hAgvjAADeAgxDAAA2AgzFAAEyAAHMAADCAg9jAg4FAAEyAg8hAg7DAAHAAAAyAADCAAGEAhYTAhJVAhIhAhDjAADAAhFDAAA2AhHFAABoAAHMAADCAhRjAhQhAhNBAAG8AhPFAAEiAABQAADCAhTDAAA2AhXBAhWFAAAqAAHMAAGaAhsVAhbBAAAwAhrbAheFAABoAhqjAhlXAhkhAhjDAAHWAAA8AADCAhphAhoDAAHWAAA8AADCAAIKAAAkAh8jAh7bAh6hAh1BAhyFAAAqAh0DAADiAAAyAh5FAh4DAACcAAA8AABQAADCAAAkAAGEAjpLAiiVAiBTAAAQAiZRAiEBAAAaAiGFAABoAiYjAiJDAAA6AiXbAiQXAiNlAADsAiPhAABCAAEkAiShAABCAiWlAiVdAADuAAEwAACkAAA-AACIAibDAAA6AihhAiejAABCAigFAABoAAIEAAHYAjejAi7FAimTAAFGAiohAABCAi6RAi5bAi0lAitBAAAaAivXAAD0AixDAAACAizdAAD8AAEwAi2BAAAaAi4DAAACAAEkAAA-AAHYAjRRAi-BAAAaAjOTAjNbAjIXAjDlAAE4AjFDAAA2AjHhAABCAAEkAjMlAjLdAAE6AAFAAAE-AAA-AjQhAABCAAH0AjThAABCAjdTAjYXAjXDAAA2AAHOAjcdAjbDAAA2AAHOAAAOAAHYAjoRAjhBAAAaAjnFAjkTAAFGAjmDAAACAAGgAACIAADkAkFTAjsDAAA2AkEBAjvRAAAaAj_jAj-hAj3XAj0FAAEiAj2VAADAAACUAj9bAj6FAAEiAj8VAADAAACUAAA-AADCAkDVAkCFAABoAAHMAADkAAAAAkXRAkIBAAAaAkSjAkRDAkQhAkNFAACcAkPVAAHWAAFcAADCAAAAAkWVAkVFAABoAACIAAGEAAAIAoAjAl_VAkcFAABoAlQBAkpDAkghAAHWAkoLAkjJAAAAAklRAAAaAknTAAA2AAHYAADCAlPLAk8JAktTAAGQAkvRAAAaAk7bAk2lAkzdAAEKAk1XAADsAAEEAk6XAk5hAAHgAAECAAHcAAEIAk-RAAAaAlOTAlHXAlGbAlDlAADsAlFhAADAAAECAAA-AlNbAlMlAlLdAAEKAAAOAAHQAAA-AADYAAACAleDAlThAAHWAlVTAAA2AldRAlcbAlbLAlaJAAEQAAAqAADCAACSAAHaAl-LAl9JAlwRAljTAAAIAlvbAlqlAlndAADuAlpXAADsAAEEAluXAlthAACYAAECAAHcAACSAl8TAl7bAl4lAl1XAADsAl3dAAFkAAHUAl6hAADAAAECAACSAAA8AAAqAAACAm9TAmgRAmDBAAAaAmZFAmGhAAEiAmYLAmJJAAAIAmRXAmQbAmNlAAD0AmPDAAA2AAEkAAA-AmXdAmWlAmVbAAD8AAA-AABSAAAUAADCAmfJAmcLAAAIAmeDAAA2AAACAAAqAm8JAm1BAmkLAAGQAmsXAmrhAmoFAAEiAmqDAAA2AAACAADCAm0dAmzhAmwFAAEiAmyDAAA2AAACAADCAAAUAm7FAm4DAAA2Am6hAAEiAAGSAABQAAAMAntRAnWXAnBBAAAaAnNFAnMhAnFDAACcAnLbAnKJAnJLAAEgAAAQAAASAAD2AAGGAnVbAnULAnTJAnSDAAEQAAAyAAAqAAAQAACSAnsdAnrlAnaBAAAaAnkFAnjLAngJAnfhAAEgAAGGAnibAAD8AAA-AAAQAnqJAnpLAnoDAAEQAAAyAAAQAAAqAABSAAAUAn_JAn-LAn5FAn4hAn3bAn0BAADKAn2DAACcAAA8AAD-AAGGAn9BAn8DAAAAAAAyAABQAAAQAAAMAACaA0pnAugfArHDAp6TApBVAoIjAAGiAoiRAoLBAAA8AoNFAAAyAoPbAAAuAoVXAoSdAAA0AoUlAAC8AAEAAoXhAAB6AodLAoaJAAAIAocNAAAQAAAqAohJAogNAAAMAABCAADKAokFAAAyApAJAotBAooNAAASAoqLAAAAAoshAAB6AABCAo3XAowdAAA0AoyhAAB6Ao2LAo1NAAAQAADGAADMAo5hAAB6Ao_LAo8bAACoAo-NAAAQAADGAADMAABOAplRApEBAAA8ApkNApNFApILAAACApKjAABWApMhAAB6AADUApjJApQLAAAIApShAAB6ApcXApVdAAA0ApbjApYlAAC8ApabAAAuAADWAADUApijApfbAAAuAphlAADSAACyAADUAACKAAAYAp5JAp4NApvjApqLAAG6ApsFAABWApuBAAFeAABQAp1LApyFAAACAp0BAAAAAABQAp3hAAB6AADUAAAYAABOArGLAqdNAp-jAAG6AqKJAqBBAAAAAqDFAAACAqFhAAB6AqJRAqIVAAAMAADAAAGUAqMhAAB6AqcVAqbRAqQbAAGwAqWXAqTBAABmAqVFAAACAAG2AqYBAABmAqaFAAACAAG2AABOAADAAq5JAqghAAB6Aq4jAq3VAqwRAqllAACqAqnbAACoAqpBAAAAAqrFAABWAqvXAqudAACsAACuAACkAqybAACoAq0FAABWAq2BAAAAAADGAAAYAACQAq7hAAB6ArFjArEVArDRArABAAFQArCFAABWAAAqAABOAAAYAACQAAEOAs3BAryFArdVArMRAABQArcJArPNAAAqArRjAABWArXTArUhAAEsArWLAAFcAABCArbLArahAAFoAACQAAEOAABOArxNArgjAABWAriJAAAqArqLArpRArmTAAB2ArohAAG0AADAAABOArwRArvhAruTAAFqAAEOAADUAABOAAAYAsiVAr_jAr2RAAFQAr-JAr5NAAFeAr9LAr8TAAFmAADyAAACAABOAsXNAsOJAsNhAsETAAF0AsKXAsHdAAAiAsJLAAFoAAEOAsMLAAFoAAEOAACcAsWRAsVhAsSTAAFqAsULAAFsAAEOAACcAABOAshTAsghAsbRAAFqAsfJAseLAAFoAAACAABOAACcAADyAs2TAs1LAssRAsnhAAFqAsrjAsqNAAFOAAAYAACcAs0JAszNAswjAAFeAsyhAAFoAACcAAAYAABOAAFMAAAyAtxFAtaVAtNTAs8hAAEsAs-jAABWAtGNAtBLAAAQAtFJAtERAAAMAAFaAAAAAtMRAtLLAtKJAAAIAADiAABCAAFSAtZRAtQjAABWAtYJAtTNAAAMAtXLAtWhAAEqAACQAAEOAACOAAA8AtwNAtdjAABWAtnLAtghAAG0AtmTAtlJAtkRAAAIAACeAAE8AADAAtvJAtuhAttTAtsRAAIUAAFaAAEOAADUAAAAAAAYAuPRAuAJAt7VAt2NAAAMAt6TAt5LAAAIAAACAADyAt_TAt-LAAAIAAFMAAAyAuOVAuNTAuIjAuHLAuGNAAAQAAAqAAAAAuMLAuLNAAAQAAAqAAAAAACOAACKAufJAueNAudVAuYjAuXLAuWTAAAQAAA8AAFaAucTAubLAAAQAAFaAAA8AABQAADGAABOAySTAwrVAviRAutBAumjAAFQAuoDAAA8AuqhAAFqAusFAABQAACcAvHDAuwFAAAyAuyjAAGiAu-JAu1NAAAMAu9lAu4XAAC8Au8bAu7dAAC6AAAoAACSAAHqAvGlAvBXAAC8AvFbAvEdAAC6AAAoAAA-AAH8AvTJAvKLAAAIAvMNAAAMAvSFAvPhAAEsAvRjAABWAABCAAACAvdFAvWhAAEsAvcLAvZjAABWAvbNAAAQAADiAAAAAvhLAvgNAAAQAAAqAAAAAwADAvljAAGiAv_JAv2NAvpBAAASAvrFAAAyAvvXAvulAAC8AABMAv1lAv0bAvzdAADQAAAoAAAeAABMAv4FAAAyAv-BAv7LAAAAAv9hAAB6AABCAADGAABOAwqJAwbBAwKNAwFhAAF0AwHjAAFeAwJFAAAqAACcAwQjAwNFAABWAwPLAAFmAAACAwWhAwTFAAEsAwVLAAFoAAACAwaLAwZFAAFcAACcAABCAwlFAwkLAwfjAABWAwhNAAAQAwjhAAEsAAFSAAFaAwpNAwoLAAAQAAFaAADGAABOAxtRAxsNAxDBAwwhAAFqAw4LAwzDAAA8Aw1jAAFOAw3FAAB2AACcAxClAw7XAABiAxBjAw-FAABWAxADAAA8AAFMAADUAAC-AxbFAxMDAxHjAABWAxJhAAB6AxLLAAACAADUAxUJAxPhAAIUAxRLAAAIAxTjAABWAADUAxaLAxXjAABWAxZhAAG0AAE8AAAAAxrJAxeLAAAIAxqDAxhhAAB6AxplAxkXAAC8AxobAxndAAC6AAAoAACAAAC-AAFMAACKAAAYAyRNAyQJAx1jAxyFAABWAx0BAAFeAABQAyPlAyADAx5hAAB6Ax_LAx8BAAAAAx-FAAACAABQAADUAyIBAyDFAAAqAyHhAyGLAAFoAAFMAACcAyOFAyNLAyMhAAG0AACeAAFaAABQAABwAABOAAAYA0oLAzvNAzGJAypDAyYhAAB6AyajAAG6AyoVAydRAAAMAyjXAygBAAAAAyiFAAACAAGUAylBAAAAAynFAAACAAGUAADAAy3BAysFAAAqAyujAAFeAy2lAy1VAyyXAABkAy0hAAFoAACcAAAyAABcAzBFAy6hAAG0AzARAy9VAAAMAy_jAABWAADAAAA8AzFVAzERAAAMAAA8AAAyAzYDAzJhAAB6AzXlAzMjAAG6AzWVAzVRAzQXAABAAzSBAABmAzUFAAACAAG2AABOAADAAABIAzuBAztRAzmFAzdhAAG0AzllAzgXAABiAzkbAzjdAABaAAAoAAA-AABIAzsVAzpjAAFQAzrhAAFsAACcAAAyAABOAACOA0PJA0OVAz9FAz0jAABWAz8hAz3RAAEqAz5BAAFoAz7DAAB6AAA8AACQA0NDA0ABAAAAA0MRA0DhAAB6A0LlA0GXAACMA0KbA0JdAABKAAAoAACSAABIAADGAADyAAAYA0nVA0mRA0dBA0UjAAFQA0clA0XXAABiA0bdA0abAABaAAA-AAAoAAHqA0lDA0kFA0hjAABWA0jhAAB6AACQAAAqAACOAABOAAAYAAEOA5vVA3mTA2bRA1uLA0vJAAAIA0xNAAAQA1tjA1SFA09lA02fAABYA04XAADsA08bA07dAADuAAAoAAA-A0_BAABQA1JbA1CDAAAyA1IXA1FfAAEmA1HhAADAAAEkAAC4A1RXA1MDAAAyA1QfA1PdAAEoAAEaAAA-AAC4A1sBA1dfA1WlAACgA1YbAAAmA1cXA1bdAACiAAEaAAC4A1rbA1klA1hdAADuA1jXAADsAAAoA1mDAAA8A1qXA1phAADAAAECAAC4AAA-AAAqAACaA2ahA1xjAADAA2FDA18fA11BAAA8A13FAAAyA17JA16NAAAMAACaAACIA2ENA1_JAAAMA2BBAAA8A2DFAAAyAACIAACaA2ZFA2QfA2JBAABQA2LbAAEmA2PJA2ONAAAMAACaAAAAA2YNA2TJAAAMA2XbA2WBAABQAAAAAAA-AACaAAHMAADCA3lJA3QBA2_LA2gNAAAQA2-jA2tlA2kfAAFiA2sbA2nFAAFcA2pdAAFkA2rXAADsAAAoAAAeA2vFAAFcA23fA2ybAAAmA22XA21dAAFgAADgAAC4A29XA26DAAAAA28hAADAAAECAAC4AACaA3PhA3CjAADAA3ONA3JfA3GDAAASA3IFAAAqAAHMA3LDAAASA3NFAAAqAAHMAACaAADCA3cFA3TDAAAyA3bhA3aLA3XNAAAQA3ZjAADAAACaAAFaAAEeA3kjA3jNA3gLAAAQA3ihAADAAADCAADGAABGAABOA42RA41LA4KNA3rJAAAMA4BBA34fA3vFAABQA3xDAABmA33jA30lAACgA32hAABCAABEAABeA4AhA37jAABCA39FAABQA3_DAABmAABeAABEA4JDA4IhA4FFAAACA4HjAABCAACIAABEAACOA40jA4rFA4ilA4PfAABYA4RBAABQA4bJA4UDAACUA4abA4XdAADuA4ZXAADsAAAoAACEA4hbA4eXAADsA4gdAADuAAAoAAA-A4qhA4lJAACYA4nBAABQA4pDAACcAACOAABEA4zDA4yhA4vJAACYA4xBAACeAAAqAABEAADyAACaAAEOA5uJA5tLA5WBA5NNA5EfA49FAAAqA4_DAAAAA5DjA5ChAABCAABEAABeA5MhA5HjAABCA5JFAAAqA5LDAAAAAABeAABEA5VjA5QDAAAAA5UFA5ThAADKAABEAADyAACaA5mFA5lDA5khA5ffA5cNAAACA5ejAACcAACaA5hjAACcA5jNAAACAACaAABEAAA8A5sNA5rjA5qhAABCAABEAABGAADGAAEOAABOA71jA70NA7FLA6UJA6BFA52DAAACA54BAAAqA5-TA57RAAAIA59hAABCAAEeA6AhAABCAABEA6DhAABCA6TDA6MfA6HBAAAAA6LRA6KTAAAIAABEAABQA6STA6PRAAAIA6RBAAAAAABQAABEAAB0A66FA65RA62TA6hlA6afAABYA6cXAAE4A6gbA6fdAAE6AAAoAAA-A6jBAAB2A6tbA6mDAAACA6sXA6pfAAE0A6rhAABCAAEkAAC4A61XA6wDAAACA60fA6zdAAE2AAEaAAA-AAC4A64hAABCAABEAABOA7EBA69hAABCA7DRA7CTA7BDAAA8AAB0AABEAABOAACKA7XJA7WhA7VTA7KRAADeA7QBA7NFAAAqA7PDAADiAAFMA7UFA7TDAACcAAFaAABQAAEOAADCA7zRA7yTA7rBA7qhA7jfA7elAAF4A7gDAAA8A7iFAAGUAAFMA7lFAAGUA7pbA7oDAAA8AAFMAAA-AADCA7xFA7wDA7vhAACcAADCAAAAAACKAAEOAABOAAAYAAByBkYPBPtZBDGnA-BVA78jAAByA7-NAAAYA8uLA8dJA8CRAABOA8ETAAEOA8MBA8HFAACKA8JDAAAAA8LhAADCAACcA8OhAADCA8WfA8VFA8SbAAA-A8UDAAFMAAA8AAGUA8clA8bDA8aFAAFMAAGUAAA8AAF4A8fhAADCA8hTAAEOA8tRA8oBA8lFAABQA8nDAAFaAACcA8sFA8rDAAFMAADiAAAqAADeA9gJA87FA8yBAACKA86hA81RAABOA83TAABEA85DAAB0AAA8AABCA89RAABOA9BTA9AhAABEAABCA9XlA9WBA9NbA9GXAAC4A9MDA9JfAAA-A9LdAAEaAAE2AAACA9VDA9QXAAC4A9UfA9ThAAEkAABCAAE0AAACAAB2A9ffA9eXA9bbAAA-A9ddAAAoAAE6AAE4AABYA90FA9zhA9kDAAB0A9sfA9nTAABEA9rRA9qBAABQAAAAAAAIA9yBA9vRAABQA9xTAABEAAAIAAAAAABCA-ADA9_BA96TA95hAABEAABCA9-RA99hAAEeAABCAAAIAAAqAAACBALTA-8RA-FJAABOA-HLAAEOA-fBA-QFA-LNAADGA-NjAABGA-PhAABEAABCA-SDAAA8A-UhAABEA-afA-ZjA-YNAACaAAACAACcA-eNA-djAACaAACcAAACA-pNA-ijAACaA-oDA-lFAADyA-nhAABEAADKAAAAA-zfA-shAABEA-yjA-xFA-wDAABeAAAAAAAqAABCA-7FA-6DA-3jAABeA-5hAABEAABCAAAAAAAqA--LAAEOA_qNA_BjAACaA_LFA_EDAADyA_GhAABEA_KJA_JBAAAqAACeAACYA_VlA_OhAABEA_UJA_TBA_SDAACOAACcAABQAACYA_pfA_oBA_fJA_abAAA-A_eXA_ddAAAoAADuAADsA_nDA_ibAACEA_mdA_lXAAAoAADsAADuAACUAABQAABYBAKJA_1BA_uDAACOA_whAABEA_0FA_zjAACIAABCAAACA__fA_4hAABEA_-jA_9FA_8DAABeAABmAABQAABCBAJFBAIDBADjAABeBAHlBAGhAABEAABCAACgAABmAABQAAAMBBXRBAOJAABOBAkBBAZFBASjAABGBAUNAADGBAYLBAXhAADCAADAAAAQBAjDBAchAAEeBAeLAAFaBAiNBAhjAACaAADAAAAQAAAyBA2LBAnhAADCBA1jBAqNAACaBAwfBAvDBAuFAAHMAAAqAAASBA0DBAzFAAHMAAAqAAASAADABBWNBA5jAACaBBLlBBKFBBDfBA-XAAC4BBCDBBBhAAECAADAAAAABBJbBBGXAAC4BBIdAADgAAFgAAAmAAFcBBVfBBObAAAeBBUFBBTdBBSXAAAoAADsAAFkAAFcAAFiAAAQBCFLBBahAADCBCEjBBxDBBeFAAHMBBofBBhNAACaBBnJBBkbAAA-BBmBAAAAAABQAAAMBBwBBBvbBBsJAAAABBuNAACaAAAMAAEmAABQBB7fBB0NAACaBB6JBB5BBB4FAACIAAAyAAA8AAAMBCDBBCCFBB_JAACIBCBNAACaAAAMAAAyAAA8AADABDFJBDENBCJjAACaBClFBCMBAAAqBCcfBCPbAAA-BCXlBCWDBCTXAAC4BCVhAAECAADAAAA8BCbdBCaXAAAoAADsAADuBCklBCjbBCgXAAC4BCidAAEaAACiAAAmAACgBC7lBC6BBCxbBCqXAAC4BCwDBCtfAAA-BCvdAAEaAAEoAAAyBC5DBC0XAAC4BC4fBC3hAAEkAADAAAEmAAAyAABQBDDfBDCXBC_bAAA-BDBdAAAoAADuAADsAABYAAAQAAAIBJQfBFfTBDKLAAEOBEENBDlJBDOVAAAYBDQRAABOBDaBBDTDAACOBDVFAAAqBDZjBDYhAACQAAB6AABWBDkjBDdlAAHqBDjXBDgdAAAoBDibAAA-AABaAABiAAFQBDnVAAAYBD5FBDqDAADyBD4BBDtRAADGBD3hBDwlAABIBD2XBDzbAACSBD1dAAAoAABKAACMAAB6AAAABEDjBD8hAACQBECRBEBBBEADAAA8AAB6AAFoAAEqAABWBEuJBEdDBEIBAACOBEKRAABOBESFBENVAAAyBERjBEQhAACcAAFsAAFQBEchBEVlAABIBEbXBEYbAAA-BEadAAAoAABaAABiAAG0BEthBEglAABIBEsjBEjVAADABElRAABOBErXBEqBBEpFAAG2AAACAABmAABAAAG6AAB6BFMDBE_BBE2FBEzVAAAyBE1RAAA8AAAMBE-hBE5RAAA8BE9VBE8jAADAAABWAAAMAAG0BFLFBFKjBFDlAABcBFFVAAAyBFJXBFIhAACcAAFoAABkAAFeAAAqBFehBFdjBFQVAADABFcRBFXXBFWBBFVFAAGUAAACAAAABFbBBFaFAAGUAAACAAAAAAAMAAG6AAB6BHHVBGGRBFjNAAAYBFlJAABOBGBjBFolAABwBF4DBFxBBFsFAABQBFuLAAFaBFwhAACeAAG0BF3FBF0hAACcBF2LAAFMAAFoAAAqBGAhBF7LAADUBF_BBF-FAABQAAACAAAAAAB6BGFFBGEBAABQAAFeAABWBGINAAAYBGyBBGbFBGMJAACKBGaLBGPDAAFMBGZhBGSlAAC-BGYXBGVbAACABGXdAAAoAAC6AAC8AAB6AAAIBGrDBGkJBGfLAAAABGjjBGihAAE8AAG0AABWBGqhBGpLBGojAADUAABWAAAIAAIUBGxjBGwhBGvLAADUAAACAAB6AABWBHGhBG_LBG2lAAC-BG-XBG5jAADUBG9FBG8DAAFMAAA8AABWAABiBHFDBHEjBHDFAACcAAB2AAFOAAA8AAFqBIRRBH0DBHLJAABOBHbBBHSFBHPNAADGBHRLAAFaAAAQBHULAAFaBHajBHZNBHYhAAFSAAEsAAAQAABWBHtNBHojBHjhBHgLAABCBHiFAACcAAFcBHnFBHmLAAACAAFoAAEsBHsFBHrLAAACAAFmAABWBHzhBHyjBHxFAACcAAAqAAFeAAF0BIQjBH3JAABOBIBNBIAFBH7BAADGBH_LBH-hAABCAAB6AAAAAAAyBIPBBIOFBILXBIGlAABMBIIbAAAeBIKdAAAoAADQBINlAABMAAC8AAAyAAASAAGiBJHBBIuDBIjJBIaFBIXLAAAABIZNAAAqAAAQBIihBIdLAAAABIhjBIgNAADiAAAQAABWAAEsBItLBIsNBInFAAACBIrhBIqjAABCAABWAAEsAAAMAAAIBJGFBJFjBI6JBIzlAAH8BI5XBI2bAAA-BI4dAAAoAAC6AAC8BJENBI9lAAHqBJDXBJAbAACSBJCdAAAoAAC6AAC8AAAMAAGiAAAyBJPjBJODBJNhBJMFAACcAABQAAFqAAA8AAFQBMqDBK7BBKCFBJlRBJWJAABOBJYNAADGBJaVAABQBJgjBJdTAAA8BJfLAAFaAAAQBJiLAAFaBJkTAAA8AAAQBJ1JBJoVAACKBJqTAACOBJwjBJtLAAAABJvNAAAqAAAQBJyLAAAABJ0NAAAqAAAQBJ7VBJ4TAAAyBJ6LAAFMAAAIBKBNBJ-TAADyBKALAAACAAAIAAAMBKaVBKFNAAAYBKZjBKQLBKJJAAAABKLhAADUBKNTAAEOBKPRAAFaAAIUBKYhBKTTAADABKVJAAE8BKXRAACeAAAIAAG0AABWBKoTBKdRAAA8BKnjBKgJAACOBKmNBKjLAAEOBKlhAACQAAEqAAAMAABWBK6hBK5jBKyNBKtRAAFSBKvLAABCBKxJAADiAAAIBK4LBK1JAAAABK3RAAFaAAAMAAAQAABWAAEsBMBFBLSVBK_TAAAyBLBLAAFMBLLRBLEJAABOBLGNAAAYBLKjBLJhAACcAAFoAAFeBLRhBLOjAACcBLQNAAAYAAFOAAFqBL2jBLfNBLWTAADyBLYhAACcBLeRBLbJAABOBLdLAAACAAFoAAFqBLpJBLiRAABOBLkhAACcBLoTBLnLAAEOAAFsAAFqBLrhAACcBL1TBLwXBLvLAAEOAAFoBL0dBLzLAAEOAAFoAAAiAAF0BMARBL5JAABOBL_NBL8LAAACBL-TAADyAAFmAAFeAAFQBMXVBMENAAAYBMWjBMVJBMOLBMJRAABOBMLhAADUBMNTAAEOAAFqBMQRAABOBMUTBMThAADAAAG0AAB2AAAqAABWBMpRBMaJAABOBMoNBMnjBMiTBMfLAAEOBMhhAACQAAFoBMmhBMlLAABCAAFcAAEsAABWAAAqAABQBN4TBMtLAAEOBNXNBM8JBM7hBMyjAACQBM0VAAAYBM2RAABOBM6BBM5FAAAqAABWAAFQAAB6BNWhBM_jAACQBNBVAAAYBNJRBNIbBNHFBNGBAADGAAAAAABWAACoBNVlBNUbBNTBBNSFBNPXAACkBNRdAACuAACsAABWAAAAAACoAACqAAB6BN3jBNsJBNrhBNcVAADABNeRAABOBNqbBNlXBNkBBNjFAAG2AAACAABmBNpBBNoFAAG2AAACAABmAAGwAAB6BN2BBN1FBN0hBNxRAAGUBNzVAADAAAAMAAB6AAACAAAAAAG6BOyVBOPRBN8JAABOBN-NAAAYBOIjBODLBOChAADUAAB6BOHFBOGBAABQAAAAAAACBOOLBONFBOMBAABQAAFeAABWAAG6BOxBBOSNAAAYBOqFBOVJAACKBOpLBOohBOfXBOajAADUBOebBOdlAACyAADSAAAuBOndBOijAADUBOmlBOlbAADWAAAuAAC8AAA0AAB6AAAIBOwLBOvjBOuhAADUAAB6AABWAAACAAA8BPsjBPTRBPSFBO3JAABOBPLBBPCXBPBhBO8LAADMBPAbBO_NAADGAAAQAACoAAB6BPKdBPJhBPGLAADMBPINAADGAAAQAAB6AAA0BPRNBPQLBPPhAABCAAB6AAAAAAASAAAyBPrBBPqFBPpbBPkXBPjhBPeLBPbJAADKBPdNAABCAAAMBPiJBPhNAAAqAAAQAAAIAAB6BPodBPnlAAEAAAC8AAA0AAAuAAAyAAA8AAGiBfhnBX8fBTZNBPyjAACaBR0VBQ3TBQIRBP3JAAAMBP5LAAAQBP_FBP8BAABQBP-DAAAyAAAABQBhAAGGBQDbAAD-BQHBBQGDAAA8AACcAADKBQgXBQLdAAAUBQNlAABSBQfBBQWFBQRJAAAqBQTLAAAQBQVDAAAyAAEQBQYLAAAQBQcJBQbbAAA-AAD8BQehAAGGAAEgAAAaBQ2BBQrFBQkbAACSBQmLAAAQBQoJAAAqBQqDAAAyAAEQBQthAAGGBQ1DBQwbAAD2BQyJAAASBQ0LAAAQAAEgAACcAAAaBRVRBQ6JAAAMBRCBBQ9FAABQBRBDBRAhAAGSAAEiAAA2BRULBRNXBRGdAAAUBRIhAADCBRMFBRLDAAACAAA2AAEiBRPhAADCBRTFBRSDAAACAAA2AAEiAAGQBRzBBReFBRZJAAAqBRdLBRcDAAACAAA2AAAIBRyhBRhLAADCBRxJBRqXBRldAAAUBRnlAABSBRpbAAA-AAD8BRsbAAA-BRwlBRvDAAEkAAA2AAD0AAAIAAEiAAAaBTYFBSlBBSYDBR5LAAACBR7JAAAqBSJRBR-TAAA8BSAbAACSBSElBSDhAAECAADABSIXBSHdAAHUAAFkAADsBSXTBSMbAACSBSSlBSPXAAHcBSRhAAECAACYBSWdBSVXAAEEAADsAADuAAAIBSkhBSjTBScRAAHaBSebAACSBSgLAADCBSiJAAAqAAEQAAA2AAHWBTNDBSoLAAACBS8JBS7RBSsTAADYBS0XBSvbAAA-BSxlAAHQBSzdAAAOAAEKBS2bAAA-BS6lBS5hAAECAADAAADsAAAaBTMTBTLRBTAbAAEIBTGlBTDXAAHcBTFhAAECAAHgBTKdBTJXAAEEAADsAAEKAAAaAAGQBTXhBTQLAADCBTWJBTVRBTUTAAHYAAA2AAAaAAAAAAHWAABoBV1JBUKLBTvTBTeRAAAIBTuBBTljBTiVAAGEBTkFAACIAABoBTnDAAAABTphAADCBTtFBTsVAAFcAAHWAACcAAAaBUJDBTyBAAAABUIRBT5jBT2VAADkBT4FAAHMAABoBT7hAADCBUDXBT-bAAA-BUCFBUBVAACUAADAAAEiBUHFBUGVAACUAADAAAEiAAAaAAA2BVSVBUXjBUORAADkBUWBBURFAACIBUVTBUUDAAGgAAACAAFGAAAaBU7FBUmRBUlhBUcTAAHYBUiXBUfdAAAOBUhDAAHOAAA2BUkDAAHOAAA2AABCBU6BBUrTBUqhAAH0AABCBUtbAAA-BUzXBUwlAAE-BUydAAFAAAE6BU5lBU4DBU3hAAEkAABCAAA2AAE4AAAaBVRTBVQhBU_RAAHYBVBbAAA-BVHlBVGBBVFDAAEkAAACAAAaBVPBBVOXBVNDBVMdAAEwAAD8AAACAAD0AAAaAABCAAFGBV0TBVdRBVcDBVXhAAHYBVbjBVaFAAIEAABoAABCAAA6BVzBBVyFBVhjAACIBVxDBVkbAAA-BVsXBVrhBVolAACkBVqdAAEwAADuAABCBVwlBVvhAAEkAABCAADsAAA6AABoAAAaAAAQBXLLBW2RBWdTBWKVBV7jAAGEBV9bAAAkBV_hAADCBWFBBWCFAABQBWEDAAA8AACcBWJFBWIDAAAyAADiAAAqBWcBBWNbAAAkBWbFBWQjAAIKBWWXBWThAADCBWVDAAA8AAHWBWYhAADCBWaDAAA8AAHWAABoAAAwBWtVBWmjBWlDBWiBAAGaBWkFAAHMAAAqAAA2BWohAADCBWsBBWrFAABQAAEiAAG8BWvhAADCBW1jBW0DBWzFAAHMAABoAAA2AADABXKVBXBTBW6jAAGEBXAFBW9hAADCBW_DAAAyAAHAAAEyBXDhAADCBXJjBXIDBXHFAAHMAAEyAAA2AADeAAAMBXzVBXsRBXdjBXWBBXRFAABQBXVTBXUDAAA8AAACAAFGBXcTBXbFBXaDAAAyAAAAAAAqAAGQBXlFBXgBAABQBXkTBXjDAAAyAAAAAAGQBXrBBXqTBXpDAAA8AAACAAFGAAAqBXyTBXxFBXwDAAAyAAEQAAEyAAAIBX7RBX6TBX5BBX4DAAA8AAA6AAAwAAAQAAAMBceVBafTBZQRBYRjBYCJAADkBYELAAGEBYGNAACaBYMFBYJDAAAyBYLBAABQAAAABYQDBYPBAAA8AAAqAAACBYrNBYcFBYVBAABQBYXJAAAMBYZLAAAQBYbDAAAyAAAABYehAAGGBYqlBYhXAABSBYjLAAAQBYlJAAAMBYpBBYoDAAA8AACcAADKAABYBY7FBYuBAABQBY0JBYxLAAAIBYzhAAHYAABCBY2DAAAyBY6LBY5hAADCAADiAAAABZPlBZCJBY_LAAAIBZBhAAHYAABCBZKLBZJbBZGdAAB-BZIXAABsAAAoAAFWBZOBBZNDAAA8AAACAAAqAABYBZkjBZTNAACaBZjBBZcFBZXJAACIBZZDAAAyBZbLAAGEAAEQBZeLAAGEBZiJBZhDAAGgAAACAAEyAAAaBZ-FBZ9BBZuNBZpJAAAqBZrLAAAQBZtDAAAyAAEQBZ2LBZxJAAFcBZzDAAAyBZ1hAADCAAHABZ4DAAAyBZ8JBZ7hAAH0AABCAAEQAAAaBaelBaNNBaCXAABSBaMbBaLdBaGhAAGGBaKBBaJDAAD4AACcAAAaAAAoAAAeBadJBacbBaVLBaSdAAEaBaUXAABsAAAoBabhBaYXAACkBaadAAEaAAAoAABCAAAeAAEyAABYBblRBa0jBajJAADkBazDBasBBanLAAGaBapNAACaBarFAABQAAFGBayLBavNAACaBaxFAAHMAAAqAAGQAAA2BbKFBa3BAABQBbBJBbADBa7NAAAMBa9LAACUBa_hAAHOAABCAAA2BbJLBbIDBbFNAAACBbHhAADCAAG8AAA2AAGQBbklBbfNBbOXAABSBbeDBbVBBbSLAABmBbUhAAGSAAEiBbXJAAAMBbdLBbcbBbbdAACCAAAoAAAmAAGQAAA2BbjLBbihAADCAAEiAAFGAABYBcdBBccDBb7LBbwjBbrFAAHMBbtNAACaBbvJAAAAAAEyBb4FBbzNAAACBb1hAADCBb3JAAAAAADeBb6hAADCAAEiBcLNBcKJBb_jAACaBcBFAAAqBcJlBcEXAABSBcIbBcHdAAEaAAAoAAAeAABYAAAIBcbFBcQjBcPJAACIAAAIBcalBcZJBcUXAAE-BcYbBcXdAAEaAAAoAAAeAAAIAAFCAAFGAAA2AAAaBfgFBdJjBciNAACaBc2JBctDBcmLAAHMBcoBAACIBcsRBcrTAAIEAAAQAAAaBcvBAACIBc1RBc0TBczLAAAIAAA6AAA2AAAaBdADBc_BBc6LAAHMBc-TBc9RAAA8AAAMAAAQAAAwBdILBdHBBdGTBdFRAAIKAAAMAAA2AAAwAAA6BfflBesTBeDRBdcJBdPLAAAIBdZNBdSBAAAqBdUXAAHQBdYbBdXdAAEaAAAoAAAmBdbhAAHYAABCBd2NBdlBBdgLAAB2BdiDAAA8BdkhAAHaAAHWBdtLBdoXAABsBdsbBdrdAAB-AAAoAAAmBd1DBdwXAAHcBd0bBdzdAAEGAAAoAAAmAAAABeCBBd_LBd6XAABsBd-bBd9dAAB-AAAoAAH-BeBDAAA8AAA6AAAwBerBBeULBeLNBeIDAAACBeKhAADCAAHWBeTJBeOXAABsBeSbBeRdAAEaAAAoAAAeAAAMBegNBeXJAAAqBefDBeaXAAHcBeebBeddAAB4AAAoAAAeAAEQBeqJBepbBeohBelXAACkBendAAEaAAAoAABCAAAeAAAMAAAaBfeDBfDLBe2BBexJAAAABezNAAACBe1hAADCAADABe4NAAACBfCJBfBbBe8dAAEaBfARBe_XAAHQAAAoAAAaAAAmAAAwBfRJBfQNBfHBAAAqBfPRBfKXAAHQBfObBfNdAAEaAAAoAAAmAAAaAAAQBfdBBfcNBfbRBfWXAAHSBfabBfZdAAB4AAAoAAGIAAAIAAAQAAGQAAA2AABwAABoBjLjBimTBgZVBf6RBfnhAADABf5DBfqBAAA8BfyJBftNAAAMBfvLAAAIBfxFAAAyAAG0Bf4LBf1NAAAQBf3FAAAyAAAqAAFoAAB6Bf8hAADABgYBBgXDBgQJBgJfBgClAAGeBgENAAASBgGLAAAABgIFAAAyAAG0BgLFAAAyBgNLAAAABgPNAAASAAG0BgWLBgTNAAAQBgVFAAAyAAEyAAEcAAB6AAAaBilFBhoRBhVDBgeBAAA8Bg4NBgplBgifAAHqBgkXAAH4BgobBgndAAIAAAAoAAAmBgrJAADYBgtLAAACBgzbBgyXBgxhAACcAAFoAAC4Bg3dBg2hAACcAAFoAABaBhUJBhDlBg8fAAICBhCbBg_dAAIABhBXAAH4AAAoAAAmBhNbBhGfAAA-BhMXBhJLAAAIBhLhAACcAAH2AAC4BhTXBhSfBhRdAAAOAABaAAAmAAC4AAAwBhfNBhehBhZBAAGUBhbLAABCBhdJAADeAAAAAAB6BhnLBhiJAAAIBhmBBhlhAAGUAAB6AAAwAAA6BikBBiVDBiOJBh5fBhulAAH8BhwLAAAABhyNAAAqBh4XBh1bAAA-Bh3dAAEwAADgAAC4Bh7LAAAABiFXBh-hAACcBiEbBiBlAAH4BiDNAAAqAAH2AAAeBiNbBiINAAAqBiMlBiLdAAEAAAAoAAC4AAAeBiUNBiRLAAACBiThAACcAAEcAAAMBidJBiYNAAAqBicLBibhAADKAAB6AAA6BijLBiiNBihhAABCAAB6AAAMAAEQAAAaAABoBjKDBjJhBiqFAACcBi6BBi5VBiuRAACeBi0JBixLAAAABizNAADiAAFGBi4NBi3LAABCAAAIAAEyAABoBjIVBjHRBjCJBi_NAAAMBjBLAACYAAFGBjGNBjFLAABCAAGQAAAqAAAaAABoAABEAAA2BkXVBj2TBjjRBjiFBjZNBjSDAAAyBjUBAABQBjWJAAAMBjYLAAAQAAAABjbBAABQBjhJBjeLAAAIBjgDAAAyAAG6AAFeAABWBj1FBj0BBjtNBjoDAAAyBjqJAAAqBjsLAAAQAAEQBjzJBjwDAAAyBjyLAAFcAAG6AAEuAAAaAABWBkWDBkVFBkIBBkBNBj8RAABQBj-JAAAqBkALAAACAAAIBkHLBkEJAAAABkGRAABQAAEuAAFEBkURBkPNBkMJAAAMBkOLAAACAAGQBkTJBkSLAACUAAFEAAFeAAAaAABWAAA2AAByBw-NBsjLBoiJBmFTBkeRAAAIBkgVAAAQBlMjBk1FBkkBAAAqBk0ZBknnAAFEBkvlBkqfAAFCBksDAAACBkuhAABCAAB6BkxDAAACBkzhAABCAAB6AAAaBlLZBlCfBk5lAAFCBk7nAAFEBlBBBk-DAAAABlAhAABCAAB6AABQBlKBBlFhAABCBlHDAAAABlJnAAFEAAB6AABQAABoBluBBlPFAAAqBltZBlgfBlfnBlUbAAGIBlaXBlXhAABEBlZDAAAAAACcBlchAABEBleDAAAAAACcAABWBlsnBlrlBlkXAAC4BlqbBlnDAAAABlphAABEAACcAAEmAABYAABWAABoBmEZBmDnBl4lBlzhAABEBl3FBl2DAAACAACeAABQBmCfBmBFBmAXBl9DAAACBl_hAABEAACeAADsAABQAACgAAFQAAAaBnNDBmIFAAACBm2VBmVjBmMRAAAMBmOBAAAABmUZBmRnAAByBmThAABCAAFqAAAaBmXBAAAABmZRAAAMBm1ZBmslBmrnBmkbBmfdAAIMBmhfAAH-BmjXAAC4AACiBmmXAAC4BmqfBmphAAH2AAGUAAAmAABWBm0XBmzfBmwbAAH-BmydAAAoAAEAAABYAAIGAAAaBnCjBm5hAABCBnBZBnAnBm9RAAEuBm_BAAAAAABQAAEsAABoBnMZBnLnBnIRBnHhAAEcAADABnKBAAAAAABQAABWAABoBohZBoAVBnRRAAAMBn3nBnUjAAByBnibBnXfAAH-BnZdAAIMBnhBBncFAAAqBnglBnfXAAC4AAC2AABYAAA8Bn2fBntlBnsBBnnFAAAqBnpXAAC4BnrhAAH2AACcAAA8BnxFBnwBAAAqAAA8Bn1XBn0dAAAoAAIAAAH4AAAuBn_hBn-BBn7FAAAqBn9jAABCAABWAAA8AAB6BoMjBoHRBoEnAAEuBoGhAABCAAB6BoLBBoKFAAAqAAAyAAA8BognBofFBoWlBoRBAAAqBoVRBoUhAAEcAADAAAA8BoefBobRBoahAAEcAADABodBAAAqAAA8AACwAAAyAAGiAAA2BrSRBrRBBpWFBonDAAACBopTAAB2BpVZBo6jBotnAABGBo3lBowfAABMBoyXAAIGBo2dBo1bAAEAAAA-AAA0Bo5hAABCAAB6Bo8VAABQBpUnBpLlBpGbBpBdAADgBpDfAAAeBpFXAAC4AAC2BpKfBpJhAAGkAADAAAA-BpTfBpSXBpPbAAAeBpRdAAAoAAGmAADsAACwAAGiAAA2BqCVBpjjBpaTAAAQBpcDAABmBpiZBpfnAAByBphhAABCAAB6AAA2BplDAABmBpnTAAAQBqBZBqAnBp3fBpyXBptbAAAeBpvlAAC4BpxdAAAoAAH6Bp2lBp1hAAH2AACcAAH4Bp_lBp6XAAC4Bp-bBp9dAADgAAC2AAA-AABYAABWAAA2Bq6jBqfTBqeZBqHnAAFEBqRfBqKlAAFCBqMbAAAeBqODAAA8BqQhAABCAAB6BqdbBqYXBqVhAABCBqXDAAA8AAB6BqahAABCBqcDAAA8AAB6AAA-AABoBqhhAABCBq5ZBq4nBqvfBqmbAAAeBqqlBqpDAAHuAAAyBquXBqtdAAAoAAHwAACkBq3lBqyXAAC4Bq2dBq1bAADgAAA-AAEoAAHyAAEsAABoBrQZBrPnBrCTBq_hAABEBrBDAAA8AACcBrIlBrHDBrGhAAEeAADAAAAyBrOfBrNDBrMhAAEeAADAAAAyAABYAABWAABoAAAGBsiZBr9TBrWVAAAQBrsjBrrFBranAAFEBrmlBrdfAAFCBrfXAAE4BrlbBrkBBrjdAAEAAAAOAAAGAAA-BroDAAACBrqhAABCAAB6AADmBr8nBr7FBr0lBrxhAABEBrzDAAACAAHKBr6fBr3DAAACBr5hAABEAAHKAAGYAADmAADkBshDBsAFAAACBsgVBsHjBsEnAAByBsGhAABCAAHYBsfBBsWlBsVnBsOfBsNhAAH2AAIWBsQXAAC4BsUbBsTdAAGuAAAOAAA-AABWBsefBsdXBsabAAGqBscdAAAoAAH6AAIIAABYAAAGAADmAAAKAABOBvvJBt-TBt9DBs6FBspBAAAqBsrRAADYBs5ZBsuVAAAyBs0jBsxnAABeBszhAACcAADCBs4nBs3hAABEAAF6AAFQAAAaBtSVBtHjBs-hAADABtARAAAMBtEZBtDnAAByAADCBtGBAAASAAAaBtJBAAASBtLRAAAMBtRZBtQnBtPhAABEAAG-AABWAAAaBt2jBtbRBtWhAADeBtaZBtZnAAEuAADCAABoBt1ZBt0BBtfhAADiBtpfBtibAACEBtklAAHCBtoXBtndAAAoAAHIAAHGBtzlBtynBttXAAC4BtxbBtwdAAHEAAEoAAEmAADCAAC-AABQAABoBt8ZBt7nBt6hAABEAAG-AABWAABoAAAgBvuZBvXnBuwVBuDRAAAMBuffBuGjAAByBuKFBuJBAAAqAABqBuUXBuNbAAH-BuTBBuQlAAC4BuSdAAAoAAISAABqBuelBudBBucDBuZbAAH-BubhAAIOAAG-AAAgAABqAAIQBuvBBuubBujdAAIMButXBumlAAC4BusDBupFAAAqBurjAAByAABYAAAgAAGAAAAkAABqBvWFBvTRBu0jAAEuBvIfBu_XBu4bAAAeBu6BAAAqBu8lAAC4Bu-dAAAoAAF-BvHhBvGDBvDBAAAqBvFlAAF8AADsAAAgAADABvSlBvLBAAAqBvRbBvOXAAC4BvQdAADgAAGAAAAmAAGCBvVBAAAqAABqAAHsBvlVBvaRAAAMBvkBBvjDBvihBvfFAAAqBvhjAADiAABWAADCAAAgAABqBvtjBvsDBvrFBvqhAACcAADCAAHsAAAgAAGEAAEOBwXRBwWBBwVDBv0TAAA8BwUZBwFnBv-VBv5jAAByBv7FAABQBv9hAAEeAAG-BwEFBwBjAABGBwDhAAEeAADAAAHsBwNFBwIVAABQBwMjBwLhAACcAADCAAGEBwTVBwSjBwRhAACeAADCAABWAAHsAAEOAAAgAAAGBw9TBw8ZBwrnBwqDBwjFBwejAABeBwgVAAAyBwihAABEAACYBwpVBwmjAAByBwohAABEAAG-AADmAAAgBw7DBw0VBwzhBwwjAADABwyFAAAyAABWAADCBw6jBw5FBw4hAACcAADCAADmAADkAAAgAABOAAAIB0EVB0DFByojBxpDBxETAAAyBxWRBxHBAABQBxRZBxKnAAByBxQJBxNLAACUBxPhAACcAADCAAAGBxVLBxUJAACUAAAGAAEOBxiZBxZnAAByBxbhAACcBxhBBxgJBxfLAAAAAADCAAHYAAFqBxoJBxnLBxmBAAAAAAAaAAEOAABOByDBBxsRAABQBx4TBxzZBxwhAADABxynAAByAAB6Bx3JBx2LAAFcAAAgAABOByCZBx7nAAByByBJByALBx_hAADKAAB6AAAgAAAKAAA2ByRTByQLByPJByIhAADAByOnByLZAAByByNRAAAIAAAaAAB6AAAGAAAgBynRBymZByVnAAByBylLBygfByZlAABwByfXBycbAAAeByedAAAoAABaAAC8BykJByjhAACYAAB6AAAGAAAgAAA2AAA8BzKDByrTAAAyBzDLBy4JByvBAAAAByxRAACUBy3hBy2ZBy1nAAB0AACaAAAaAAHiBzCBBy7RAABQBzBZBzAnBy_hAAB0AADeAACaAABOAAAGBzJZBzInBzHhAAB0AABCAACaAAEOB0CLBz1JBzYTBzXhBzQBAAFcBzSRAAAIBzWZBzVnAABEAACaAAAaAADqBz0hBzzZBzynBzdRAAEcBzpfBzoBBzhlAAHkBzjbAACABznXBzmdAAAoAAHoAAHmAAA8BzxbBzwlBztdAADIBzvXAAC4AAC2AAHqAAAuAACaAAA2AADqB0BBBz4RAABQB0ATBz_ZBz-nBz9hAABEAADqAACaAABOAAAKAAAGAAAgAAAEB3qFB2PjB1SDB0rBB0qZB0RRB0MTAAA8B0OnAABGB0QhAACcAAGGB0lTB0UnAABeB0kJB0ffB0YlAABcB0aLAAAAB0eXB0dhAACcAADCAABSB0hhAACcB0jLAAAAAADCAAAMB0pJB0oLAAAAAAAQAAAMAAAYB1RJB1QRB1PZB1ITB0xnAABeB07lB00fAABcB02XAAH4B06dB05bAAIAAAAmAAAUB1HXB1CbB0_LAAAIB1BhAACcAADCB1ELAAAIB1GhAACcAADCAABSB1OLB1LnAAEYB1NhAACcAAGGAAAQAAAYAABgAAAGB2OTB1hRB1gLB1XJAAAIB1fBB1eZB1bnAABGB1dhAAGUAAB6AAAYAAAGAAAgB2NBB2MZB2FnB16fB1nhAABEB1zXB1qlAAC4B1sdAAAoB1yJB1xLB1wbAAGIAAGKAAAgAAAMB15JB14LB13lAAGMAAGOAAAgAAAMB2EbB19hAABEB2DlB2AXAAC4B2CdAAEAAAAUAAB8AAD-B2LLB2KJB2JhAADKAAB6AAAMAAAgAAAYAABgAADoB3pnB3oZB3DTB2qRB2VhAABEB2pDB2gfB2ZbAAAeB2fLB2cJAAAIB2eBAAA8AAAGAABCB2iBAAA8B2olB2nJB2mLAAAIAABCAAAGAAHqAADqB22fB2thAABEB21DB20BB2zJB2yLAAAAAABCAAAMAABgAADqB3ClB25hAABEB3BBB3AJB2_DB2-LAAAAAABCAADqAAAMAABgAAHqB3fRB3eDB3PfB3OhB3NLB3KJAAEcB3MBAAEeAAAGAAAQAADAB3dlB3cLB3VJB3UhAAEcAADAB3bbB3YXAAC4B3adAADgAAAUAAA-AAAQAAHqAADoB3nDB3mJB3lLB3kBAAAAAABgAAAQAAAMAADoAAAYAACaAAAE"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1236


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1236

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1236
