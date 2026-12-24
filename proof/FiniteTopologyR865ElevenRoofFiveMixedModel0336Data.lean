module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0336

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1600, 896, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 68, 72, 80, 130, 132, 136, 144, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [130], [132], [65], [72], [260], [513], [258], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49258, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨540778, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540864, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨816, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨540684, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541590, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨922, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨50576, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542096, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨542368, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786598, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1542, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨51718, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543238, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2720, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨13059, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨2448, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨551168, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨549008, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1360, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨543328, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1436, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨555603, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (2,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24656, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨543056, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨55811, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42252, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1632, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨22019, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨218624, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨14601, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329219, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨393388, ⟨[(3,6), (4,6), (2,7), (4,7), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨348160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨196777, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨211360, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨327685, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655370, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589833, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨604416, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602204, ⟨[(3,6), (4,6), (1,7), (3,7), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12373, ⟨[(0,6), (3,6), (1,7), (3,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨50848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36873, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655520, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨626688, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨655468, ⟨[(3,6), (4,6), (2,7), (3,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨12441, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨208944, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨340124, ⟨[(3,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [72]⟩⟩,
  .edge ⟨342284, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [72]⟩⟩,
  .edge ⟨13877, ⟨[(0,6), (3,6), (1,7), (2,7), (2,8), (3,8), (0,9), (1,9)], [65]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20485, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨295104, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327881, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨196709, ⟨[(0,6), (3,6), (2,7), (3,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨294924, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295018, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327779, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨303184, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26160, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨297296, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198149, ⟨[(0,6), (3,6), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨393418, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨340048, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨342464, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨209050, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨211210, ⟨[(2,6), (4,6), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50698, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37061, ⟨[(0,6), (3,6), (3,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41104, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655558, ⟨[(2,6), (3,6), (3,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692227, ⟨[(0,6), (2,6), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨14789, ⟨[(0,6), (3,6), (3,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨208982, ⟨[(2,6), (3,6), (1,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨211398, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨233632, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590021, ⟨[(0,6), (3,6), (3,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360611, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296336, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨304384, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨25440, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨393312, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3084, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨330761, ⟨[(0,6), (4,6), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨197941, ⟨[(0,6), (3,6), (1,7), (2,7), (1,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨1334, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨2570, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨428544, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199845, ⟨[(0,6), (3,6), (2,7), (4,7), (3,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨3238, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25350, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨854, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨393222, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨541530, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3264, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨12339, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨199365, ⟨[(0,6), (3,6), (3,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨542010, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21811, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨592387, ⟨[(0,6), (2,6), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2758, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨199177, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨395968, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨24630, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨209664, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨211600, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨57402, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨236032, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50490, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602256, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395788, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨20579, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨26892, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24732, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨20681, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨39427, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42556, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23235, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨27072, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨330435, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨217094, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296458, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13573, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨217290, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨53411, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41052, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14755, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨354723, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨352307, ⟨[(0,6), (2,6), (1,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14995, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨219840, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨788998, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786538, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42346, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210272, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨342678, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨340742, ⟨[(2,6), (3,6), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [68]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13667, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨13769, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨59952, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42432, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨551472, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210378, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨309813, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (2,7), (2,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657712, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨696368, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨299013, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨39941, ⟨[(0,6), (3,6), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297270, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303158, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,9), (4,9)], [68]⟩⟩,
  .edge ⟨543030, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198345, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨2362, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨671750, ⟨[(3,5), (4,5), (2,6), (3,6), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨210512, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨592901, ⟨[(0,6), (3,6), (3,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21331, ⟨[(0,6), (2,6), (1,7), (3,7), (1,8), (2,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨589987, ⟨[(0,6), (2,6), (2,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37027, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396298, ⟨[(2,6), (4,6), (3,8), (4,8), (2,10), (3,10)], [68]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨343184, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨341248, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13157, ⟨[(0,6), (3,6), (2,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨27792, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨413699, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨23561, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨220170, ⟨[(2,6), (4,6), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨658438, ⟨[(2,6), (3,6), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15509, ⟨[(0,6), (3,6), (1,7), (4,7), (3,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨212118, ⟨[(2,6), (3,6), (1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨41738, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426896, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434944, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨656272, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨697088, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295830, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303878, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (2,8), (1,9), (4,9)], [68]⟩⟩,
  .edge ⟨340022, ⟨[(2,6), (3,6), (1,7), (2,7), (0,9), (1,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨1738, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨210182, ⟨[(2,6), (3,6), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨395580, ⟨[(3,6), (4,6), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨342438, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨417840, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨548922, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360457, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3178, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨354569, ⟨[(0,6), (4,6), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨394140, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨418560, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨44112, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨212058, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15449, ⟨[(0,6), (4,6), (1,7), (3,7), (3,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨549792, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656220, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51808, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51536, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨631555, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨630869, ⟨[(0,6), (3,6), (1,7), (3,7), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨606213, ⟨[(3,5), (4,5), (0,6), (3,6), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨657750, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21913, ⟨[(0,6), (4,6), (1,7), (4,7), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨696406, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (4,9), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨43606, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788128, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49318, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2396, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22873, ⟨[(0,6), (4,6), (1,7), (3,7), (1,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨42406, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656790, ⟨[(2,6), (3,6), (1,7), (4,7), (1,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨697606, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨1708, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨41888, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210588, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨210348, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [72]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591525, ⟨[(0,6), (3,6), (2,7), (4,7), (2,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38565, ⟨[(0,6), (3,6), (2,7), (4,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨603040, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨693765, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨789088, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14905, ⟨[(0,6), (4,6), (1,7), (2,7), (2,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨217184, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨671840, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13225, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨50010, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295770, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨425994, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673280, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨787978, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13907, ⟨[(0,6), (2,6), (1,7), (3,7), (2,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨549642, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨353027, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨352409, ⟨[(0,6), (4,6), (1,7), (4,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨199785, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨2668, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨211548, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨211308, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨394650, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (3,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨544777, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨417946, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨26266, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BROdAdpnALEFAAFHAAAOAFFDABmXAAJTAAAmAALVAAAcAA9NAAOPAAAKAAQjAAFQAAkJAATbAAA6AAVRAAA-AAjlAAcBAAZhAABcAAbZAACAAADuAAeLAAAGAAiZAAhhAABUAABYAAHgAABWAA8lAAxBAAohAABcAAqZAACAAAsLAAAGAAwbAAvRAAAuAAAMAAB4AAzLAAAGAA3ZAA2hAABUAABYAA7bAA6RAAAuAAAMAAB2AABWAA_jAAFQABlLABklABDPAAAeABVBABGhAABcABOJABJbAADsABLRAAFKABNZAACAAADuABURABRbAAAuABTZAACAAAFSAAAyABbbABYJAADsABaRAAAuAAAyABfZABehAABUAAFMABjJABiRAAFKAAEyAAB2AABWAABGADKPABpjAAFQABrNAAAKAB1LABufAAG8ABwlAAAeAB0VABzTAAAaAADKAAC2ACjVACMRAB5bAAB0AB7JAAAWACLlACCBAB_hAABcACBZAACAAAB4ACIZACFhAABUACHTAAAiAADoACKTAAAiAAHaAAC-ACOTAAAiACilACZhACSBAABcACUZAABUACYbACXJAAAwAAAMAABMACdZACcBAACAAADoAChbACgJAAAwAAAMAADuAAC-ADJlAC4hACnBAABcACpZAABUACxJACsbAAAwACwRACvTAAAQAABGAABMAC3bAC2RAC1TAADQAABGAAAyAAGiADITAC_bAC8RAADQAC-JAAAwAAAyADHBADCZAACAADGJADFRAAAQAAEqAAB4AAH0AABGAAC-ADMjAAFQAEIBADnTADQVAAAiADmNADXbADUJAAA6ADWRAADQAAAsADZZAACAADbhAAGwADhRADeJAADSADgLAAAGAAB4ADlfADkLAAAGAABaAABEAADYAEBlADqhAABcADsZAACAAEALAD3bADwJAADsAD2RADzVAAB0AD1NAAAGAADYAAAsAD_JAD-RAD7NAAAGAD9VAADGAADYAADuAADwAAAoAEHfAEGNAEFLAAAGAAAoAADqAADKAEkTAELVAAAiAEjNAESbAEPJAAA6AERRAADQAAAsAEefAEZZAEWhAABwAEYLAAAGAABYAEdJAEcRAADSAABMAAB2AEiRAEhJAADSAACkAABEAADYAFELAE_lAEybAEpJAADsAExhAEwRAEtVAAB0AEvNAAAGAADYAAAsAADoAE2ZAE1hAABUAADoAE-JAE9RAE6NAAAGAE8VAADGAADYAABMAAB2AFDfAFCNAAAGAADqAADKAAAoAIfPAFINAAAKAF4VAFLXAAAcAF3TAFOLAAAaAFQjAAHoAF2lAFjRAFUJAAAWAFcBAFXZAACAAFZhAABcAFbbAAB0AAB4AFebAAB0AFiZAFhhAABUAABOAADaAFtBAFmhAABcAFoZAACAAFsbAFrJAAAwAAFOAACeAFxZAFwhAABUAABOAF1bAF0JAAAwAAFOAABMAAC-AADIAHkXAGhTAF8LAAAoAF-jAADgAGglAGRBAGChAABcAGKRAGFbAAAuAGHZAACAAGJJAAAsAAB4AGMZAACAAGQbAGPJAAAwAAAyAAEqAGXbAGUJAAAwAGWRAAAuAAAyAGbZAGahAABUAABOAGfRAGeJAAAsAADaAAEwAAC-AHXlAG8RAGlbAAAuAGxBAGohAABcAGwLAGrjAABuAGtZAACAAGvJAAAsAAFSAABGAG7LAG0jAABuAG4ZAG3hAABUAABOAG6JAAAsAAHsAABGAHWLAHJBAHAhAABcAHIJAHDbAAAwAHFZAACAAHHjAABuAADuAAAyAHNbAHMJAAAwAAAyAHVZAHUfAHRhAABUAHTjAABuAABOAAF2AAAqAABGAHjfAHebAHbJAAAwAHdRAAAuAAAyAHiLAHhjAABuAABWAABGAAEQAIYlAIXLAH8bAHpjAABuAH1hAHsZAABUAHuBAABcAH0TAHxJAAAwAHzRAAGkAAAyAADIAH7TAH4JAAAwAH6RAAGkAAAyAADIAIKBAH_hAABcAIBjAABuAIDZAACAAIJRAIIJAIHTAAAMAADIAAGeAACeAIQZAINjAABuAIPhAABUAABOAIWTAIVJAIURAAAMAABMAAGiAADIAAGUAIefAIdLAIcjAABuAAFeAAGUAAC2AKFXAIiVAAAcAJONAJNLAImTAAA0AIojAAHeAJMlAI5JAIsbAAA6AIuRAAA-AI0BAIxhAABcAIzZAACAAADuAI4ZAI3hAABUAABOAAAqAJDBAI8hAABcAJCRAI_bAAAuAJBZAACAAACcAAASAJHbAJGRAAAuAAASAJLZAJKhAABUAABOAAB2AABWAAAYAJ-lAJ9TAJibAJTRAAAuAJbBAJWhAABcAJaLAJZJAAE4AAAyAAAYAJdjAADgAJhLAJgJAAE4AAAyAAAYAJwBAJlhAABcAJnjAADgAJpZAACAAJvLAJuJAJtRAAAMAAE6AACcAAAYAJ2ZAJzjAADgAJ1hAABUAABOAJ8LAJ7JAJ6RAAAMAAEyAAB2AAAYAAGGAKEfAKDjAKCTAADgAAGGAACWAACCALDTALCLAKNjAKKVAAHoAKMNAAHeAADYAK9lAKmBAKRhAABcAKfbAKYJAKVNAAA6AKXVAACQAADYAKeRAKbVAAB0AKdNAAC8AADYAAAsAKhZAACAAKlJAKkRAAAMAACeAACcAK0bAKtJAKqNAAA6AKsVAACQAADYAKzRAKwVAAB0AKyNAAC8AADYAAAsAK4ZAK3hAABUAABOAK8JAK7RAAAMAABMAAB2ALBVALANAABGAACWAAFeAAAYAADIATuNALHPAAAKANfLAL0XALLTAAA0ALNVAAAcALzDALQHAAAIALSjAAHeALylALjJALWbAAA6ALYRAAA-ALeZALbhAABUALdBAAD8AACUALiBALhhAACMAADuAAESALxRALmbAAAuALsZALphAABUALrBAAD8AACUALwBALvhAACMAAHMAAB2AAA2AABWAAAiAM4HAL3DAAAIAL5jAAHeAM3lAMObAL9JAAA6AMHBAMAZAAH-AMGRAMDVAAB0AMFTAAC8AAAiAAAsAMNRAMKVAAB0AMMTAAC8AAAiAAAsAMkBAMRZAAH-AMThAABiAMdTAMaJAMXRAAAMAMZVAABGAAGIAMcVAABGAAF0AMjJAMiRAMhVAAAyAAAiAADuAADwAMoZAMnhAABUAABOAMwTAMrVAABGAMvJAMuRAAAMAAESAAFyAM2VAM1JAM0RAAAyAAAqAAEgAAAiAADUANeVAM7TAABGAM9jAAHeANdlANEbANBJAAA6ANDRAAB0AAAsANMZANLDANIhAABUANKBAAD8AADoAADIANWRANPJAAAyANVBANUhANTDAACMAADIAADwAAB2ANcDANbBANahAACMAADuAABMAADIAAD6AADAAQzXANiVAAAcAPGRAOZfANmbAAAuANoJAAA-AOIHAN1BANsZAABsANuhAABiAN0jANxDAABgANzTAADgAAAiAAB4AN_DAN4jAABgAN6TAADIAN-hAN9ZAABwAAB-AACUAOHTAOCjAADgAOGhAOFZAABwAADaAABOAAAiAOYTAOLjAADgAOXDAOSZAOPBAABAAORhAABwAABYAOWhAOVBAADkAAB2AAB4AAAYAAHIAO_HAOgBAOdbAAAuAOfJAAA-AACkAOuDAOjTAADIAOljAABgAOtlAOsZAOpbAAAuAOrJAAA-AACkAAHSAABWAO2lAO1ZAOybAAAuAO0JAAA-AACkAAFcAO-jAO9ZAO6bAAAuAO8JAAA-AACkAAFCAADUAPFlAPCbAAAuAPEJAAA-AACkAACIAQQTAPxHAPKDAADIAPgfAPVhAPOZAABwAPQBAABiAPUJAPTbAAA6AAESAADGAPXjAADgAPfBAPaZAABsAPebAPdJAAA6AADGAAGIAABOAPwbAPpBAPkjAADgAPolAPnJAAA6AADGAADUAPtlAPsJAAA6AADGAPvjAADgAADUAAHCAQJfAP0jAADgAQIDAP_BAP4ZAABAAP-JAP7bAAA6AP9hAADkAAHOAAA2AQHhAQCZAABwAQGJAQFbAAA6AAESAAA2AABYAAAYAQPlAQObAQNJAAA6AAA2AABCAACIAQyHAQtfAQgBAQVZAABsAQfDAQYjAABgAQahAABiAQebAQdJAAA6AAAMAADuAAAiAQsDAQjjAABgAQrhAQmZAABwAQqJAQpbAAA6AAESAAAMAACUAAAiAQxbAQwJAAA6AAAMAAHKAAHIATFHASMfARpDARoTARPRAQ6bAAF2AQ8VAACgARGBAQ_ZAABsARBJAADWARDhAABiARFjAABgAAB4ARIJAADWAROZARLhAABwARNjAABgAADMAAFyARRVAACgARdBARUZAABsARWhAABiARcJARZbAAA6ARbjAABgAABaAAAsARnJARgbAAA6ARmZARjhAABwARljAABgAADMAAESAAAsAAAoASLVAR0ZARthAABwARvBAABsARzjARyTAAHoAAAoAABOAR6bAR3RAAB0AR5JAAA6AAAsASKTAR9jAAHoASFhASABAABiASEJASDRAAAyAAEaAADaASJJASIRAAAyAABaAAB4AAAoAADOATETASlVASQjAAHoASklASXbASURAAB0ASWJAAA6AAAsASfZASaBAAH-ASeJASdRAAAyAABEAACkASjJASiRAAAyAABEAACkAAGgATDDAS0RAStBASqbAAHuASsJAADWAACkASzlASwbAAHuASyJAADWAACkAAC2ATClAS9BAS4ZAAH-AS8bAS7JAAA6AAAsAABEATBbATAJAAA6AAAsAABEAAC2AADOAAAoATtVATsTATJjAAHoATrlATQbATNRAAB0ATPJAAA6AAAsATYZATThAABUATXDATWBAABIAABYAAAYATmBAThJATcRAAAyATghATfDAABQAAAYAABaATlhATkDAABQAAAYAAB4ATqJATpRAAAyAABMAAB2AABSAAAoAADAAY-VATxXAAAcAVVTAUePAT1LAAAaAUblAT4jAABWAUaDAT7HAAHqAULRAT-bAAB0AUAJAAAWAUGZAUDhAABUAUFBAABIAACGAUKBAUJhAABQAAB4AABoAUZJAUObAAAwAUUZAURhAABUAUTBAABIAACGAUYBAUXhAABQAAH6AABMAAG-AAAGAUdjAAHoAAC-AVMlAVLHAUiDAAHqAUkjAABWAU4BAUnZAAH-AUphAABiAUxbAUwLAUtRAAB0AUvJAACQAAAsAAAGAU3JAU2LAU1RAAAMAACuAAAGAACsAU8ZAU7hAABUAABOAVEbAVDLAVARAAB0AVCJAACQAAAsAAAGAVKLAVJJAVIRAAAMAACqAABoAAAGAAA8AVUHAVTfAVQDAACgAVSjAAHoAADUAACCAAA8AX1PAW4HAV9JAVabAAAwAVcRAAAWAV8fAVpBAVgZAABsAVihAABiAVojAVlDAABgAVnLAABuAAAGAADuAVzDAVsjAABgAVuLAAAYAVyhAVxZAABwAAFmAACGAV7LAV2jAABuAV6hAV5ZAABwAAAqAABOAAAGAABEAWXDAWAjAABgAWCLAAAYAWWlAWNhAWGZAABUAWIBAABiAWMRAWLbAAB0AABoAAAMAWVRAWQbAAB0AWUZAWTBAAH-AACGAAB4AAAMAAC-AW3LAWufAWjhAWcZAABwAWeBAABiAWiRAWhbAAB0AABoAADSAWljAABuAWtBAWoZAABsAWsbAWrRAAB0AADSAACsAABOAW2bAWxjAABuAW1lAW0RAAB0AADSAADKAAG4AAAGAXofAXPJAW8bAAAwAXOLAW_RAAAUAXBjAABuAXNDAXIBAXFZAAEWAXHhAAFaAADuAXMhAXLZAABwAABMAADoAADIAAH2AXnLAXSjAABuAXmDAXdBAXWZAAEWAXYhAAFaAXcbAXbRAAB0AAG-AAH4AXlhAXgZAABwAXkRAXjbAAB0AABoAAG-AADoAADIAAH2AX0lAXvbAXsJAAAwAXuRAAB0AAG-AXzRAXyJAAAWAAEYAABEAACIAY9HAY8DAYhfAX6jAABgAYgLAYNJAX-bAADyAYGBAYBZAABsAYDRAADeAYFhAABiAADuAYIRAADeAYMhAYLZAABwAACqAADcAYXBAYQZAABsAYShAABiAYWbAYVRAAB0AAAsAADwAYfhAYaZAABwAYeRAYdbAAB0AABoAAAsAADcAAAoAY7lAYqBAYlZAAH-AYnhAABiAYpjAABgAAD0AYybAYxLAYuJAAGQAYwRAAB0AAAsAAAoAY6ZAY5RAY4LAY3JAADeAACkAAAoAABEAACiAACCAADmAAA8AcQHAbJDAaIBAZDjAABgAZtTAZQbAZHRAAHuAZPJAZKLAAGQAZMPAAAwAZOXAADIAADYAAAyAZkfAZTZAABsAZVhAABiAZbLAZYPAAAYAZaXAADIAADYAZjRAZiJAZfPAAASAZhXAADIAADYAAB4AAEqAZmXAADIAZsPAZrJAZqRAAASAABEAAGcAADYAaHLAZwPAAAYAaGlAZzZAAH-AZ9JAZ2bAAGQAZ4hAABiAZ8RAZ7XAAFOAADYAADuAZ_hAABiAaFbAaEXAaDRAAAuAAAyAADYAAFSAABWAABGAaKjAABgAayTAaZbAaORAAHuAaYJAaRLAAGQAaTPAAAwAaXlAaWXAADIAADYAAC-AAAyAabXAADIAapfAaoPAafLAAAYAanhAaiZAABwAamJAalRAAASAAESAABoAACGAADYAaxPAawlAavJAauRAAASAABEAAGcAAC2AADYAbILAbHlAa2PAAAYAbGXAa9bAa6RAAAuAa8JAAGQAAAyAbBZAbAhAABUAACUAbFJAbERAAFOAAESAABoAADYAABWAABGAcPTAcOLAbpPAbSbAbPRAAGkAbRJAAAwAAAyAbUjAABuAbeBAbXZAAH-AbZhAABiAbdJAbcRAAAMAAGIAACsAbolAbjZAbihAABUAABOAbnJAbmRAAAMAAESAABoAADUAcNXAbwbAbtRAAAuAbvJAAE4AAAyAcGfAbzjAADgAb9BAb2ZAABsAb4hAABiAb8JAb7RAAAMAAGIAACsAcFhAcAZAABwAcEJAcDRAAAMAAESAABoAABOAcMlAcLJAcKRAAAMAAE2AACkAACCAADYAAAGAAAiAdoPAdnXAc6TAcVLAAAoAcbbAcYRAAAuAcaJAAAwAAAyAczfAcejAADgAcyDAclZAciBAABAAckhAABwAACGActhAcoBAADkAcsJAcrRAAAsAAESAABoAcxJAcwRAAAsAAEqAAB4AAAGAc5lAc4RAc3JAAAsAAEYAABCAACIAdmLAdZfAc-jAABuAdYDAdFbAdCJAAAwAdERAAAuAAAyAdPBAdIZAAEWAdKhAAFaAdOJAdNRAAAsAADuAAFSAdXhAdSZAABwAdWJAdVRAAAsAAESAABoAACUAAAiAdllAdgbAddJAAAwAdfRAAAuAAAyAdkRAdjJAAAsAAEYAABCAACIAABGAADAAAA8ApzfAnSlAhhHAduFAAAAAf8DAeJNAdyPAAAEAd0LAAACAd6TAd3VAACgAd5jAAHmAABuAeIXAd9VAAC2AeFJAeARAACSAeCbAAA6AeEjAAHmAABuAeHjAAHmAABuAAAoAeVVAeMTAACgAeOXAAC2AeSPAeRjAAHmAADgAeUjAAHmAADgAfLBAeYjAAHmAeyLAebPAAAYAexXAeeTAADIAeoJAehbAADyAejZAABsAelRAAFOAenhAAGSAADuAewRAerZAABsAetbAABEAevhAAGSAAD4AAAyAADYAfKTAe1XAADIAfJPAfARAe5bAAF2Ae7ZAABsAe9JAAASAe_hAAGSAAB4AfIJAfDZAABsAfFbAACkAfHhAAGSAABkAAAyAABuAABGAfNjAAHmAfnLAfQPAAAYAfmXAfdJAfUTAADIAfchAfXRAAFOAfZZAABUAfbbAADyAAESAACUAflRAfgbAABEAfkhAfjZAABUAABoAACyAAAyAADYAf7hAf6TAf5PAfyRAftJAAASAfvbAAF2AfxZAABUAABoAf4JAf1ZAABUAf3bAACkAAESAAAyAABuAABGAACGAgwNAf_PAAAEAgZXAgCVAAC2AgSJAgFbAAA6AgHRAACSAgRTAgKjAADKAgOBAgNLAAGoAABuAgQLAAGoAABuAAAiAgYTAgVjAADKAgXLAAGoAABuAAAiAgrVAggbAgdRAAB0AgfJAAA6AAAsAgmLAgjTAABGAgljAAC-AADgAgqTAgpjAABWAABuAAAoAgvjAguLAAC-AADOAAFwAhQVAgzXAAC2AhLPAhERAg3bAAB0Ag5JAAAUAhDLAg8jAAGgAhABAg_TAABqAADgAhCTAABqAADgAAAGAhKLAhHjAAGgAhJTAABqAADgAAAGAhPjAhOTAABWAADmAACmAhgTAhZjAhYLAhVPAAGgAhXXAADKAADYAAAGAhfPAheLAhdXAAAoAAFwAAAGAACmAAAiAj9PAiiXAhlNAAAEAhnVAAC2AiZLAiWDAiBBAhsZAAEWAhuFAAG8Ah6JAhxbAACkAhzTAAAoAh1hAAC0Ah3RAAAsAh5jAAGgAADuAiARAh9bAABEAh_hAAC0AABmAAAyAiDTAAAoAiFFAAG8AiVhAiOJAiJbAACkAiLZAABUAiNRAAAsAAESAiURAiRZAABUAiTbAABEAABoAAAyAABiAiYjAAGgAABgAihTAicjAADKAigFAifDAAAkAABgAAByAABGAikNAAAEAjiFAjZDAioLAAG8AjWTAi_RAisbAADQAiuVAAAiAi4BAixZAACAAizjAADUAi1JAAGAAi3hAABcAAB4Ai-hAi7JAAGAAi9ZAABUAAGiAABiAjLBAjCZAACAAjEhAABcAjGjAADUAjKJAjJbAACkAABkAAE-AjNjAADUAjVhAjUJAjRZAABUAjTbAACkAABMAAE-AABiAjYjAADUAADgAjhjAjgTAjdVAABWAjfLAAGgAAGUAADIAABgAj8VAjxRAjsTAjnbAAB0AjpjAABWAjrLAABqAAByAjwjAjvLAAGgAAH2AADgAj3jAj0LAAGgAj2TAABWAAH2Aj7LAj6TAABqAADgAAByAADAAmBXAkAVAAC2AlEFAk1DAkETAAAkAkyLAkbJAkIbAADsAkKNAAAGAkUBAkNZAACAAkPhAABcAkRRAAFGAkTjAADUAADuAkahAkXZAABUAkZRAAFGAAEyAABiAknBAkeZAACAAkghAABcAkijAADUAkmRAklbAABEAAD4AAF8AkpjAADUAkxhAkwRAktZAABUAkvbAABEAAB2AAF8AABiAk0jAADUAABuAlDjAk4TAADKAlCNAk_JAk8bAAA6Ak-LAAC-AAAYAlBLAAC-AAAYAAGGAABgAmANAlzLAlcJAlJbAAA6AlLTAAGoAlNRAACSAlbDAlWBAlRZAAD8AlThAACMAlVjAAC-AADuAlahAlZZAABUAAESAABiAAAiAlejAAC-AlyDAlhTAAGoAlxRAlqhAllBAACMAlnZAABUAlpbAABEAAB2AlwBAltZAAD8AlvbAABEAAD4AABiAAA2AABgAl7JAl2bAAA6Al6TAl5jAADKAABuAAHIAl_TAl-jAADKAABuAAHIAAA8AnHDAmiFAmFjAADUAmhLAmObAmJJAADsAmNRAmMTAADQAADgAAAsAmaBAmRZAACAAmThAABcAmZTAmYJAmXRAAAMAABkAAD4AADgAmgTAmdNAAAGAmfVAAAiAADYAADgAABuAnGNAnFVAmqbAmnRAAB0AmpJAAA6AAAsAnAjAmxZAmuBAAFqAmwhAABUAABiAm7BAm0hAABOAm2LAAC-Am6RAm5JAAAyAAD4AABkAm_RAm-JAAAyAAB2AABMAnELAnDTAABGAADgAABuAADAAAA8AnRTAnQjAnLVAABWAnPLAnONAAC-AADYAAAYAABgAADIAogPAn1XAnWNAAAEAnYVAAFkAnoDAnhLAncTAAAoAneHAAAYAngFAAG8AABeAnnTAnkHAADIAnmFAAAkAABeAABGAnwFAnrHAAAAAnvLAnuTAAAoAAHqAAEmAn0LAnzTAAAoAAAiAAAGAoLHAn4FAAAAAoCDAn7LAAAYAoBVAn-NAAAEAoATAACgAAHYAAFWAoKVAoFNAAAEAoJLAoITAABqAAEkAAAGAAFWAofFAoWDAoPLAAG8AoVVAoSTAAAiAoUNAAAEAAHYAAFWAoeVAodTAoaLAABqAocNAAAEAAEmAADIAAFWAABeApMHAo3XAokFAAAAAouDAonTAADIAopVAAFkAotLAosNAAACAAAgAAG6Ao2NAoxVAAFkAo1TAo0LAAGoAAAeAAAiAAAgApLNApCLAo7DAAACAo9FAAAAApBVApATAABGAAEkAAFWApKTApFFAAAAApJDApIVAACgAAFWAAAeAAAoAAAgApyFAphDApYXApRTAAAkApXNApULAAAGApWVAAFkAAG6AAAgApgNApbLAAAGApfTApeVAAAiAAFWAAAoAAAgApxNApqXAplVAAFkAppTApoLAAGoAAAYAAHqApwTApvLApuVAABGAAFWAAAYAADIAAAgAABeBDzlA3AjAvThAp4ZAABUArkBAp7DAABOAp9FAABcAqxNAqeVAqBTAABWAqNHAqEPAACEAqGLAAC-AqKRAqJXAADCAAAoAqMXAADCAAAoAqXRAqQJAAAyAqUPAqTXAADYAADIAqWLAAC-AAAYAqZLAAC-AqdPAqcXAADYAADIAAAYAqoHAqhPAACEAqjLAAC-AqnTAqmXAADoAADOAAAiAqqLAAC-AqwPAqvTAquXAADqAADAAAAiAAAYArLVAq0TAABWAq8HAq3XAADCAq7PAq6LAABYAAAGAADmArKXArJPArEJArBbAAFoArDRAAAsAAF2ArIRArHbAAB0AAEYAADSAAA8AADIArVHArULArPPAABYArTXArSTAADoAAAiAADYAAAGArjLAriTArdJAraRAAAMArcbAAGOAABCArhRArgbAAGaAAEYAAAyAAAiAAAGAtcbAsXTAroVAABWAr-FAr9HAryPArtNAAA8ArvJAAEAArxRAAGaAAAyAr0RAAGaAr2XAAD6Ar8JAr5LAAGOAr7DAADUAAFcAAAsAABsAsKNAsBLAAC-AsJXAsEPAADqAsIDAsHHAADIAABsAAFcAAFEAsWPAsVXAsOLAAAoAsQRAAGaAsUDAsTHAADIAABsAAAGAAFEAACiAs1DAsiLAsbFAADUAshHAseNAAC-AsgPAAAYAACiAABsAs0HAstPAsmJAAIAAsoNAACWAssVAsrRAAB0AAAMAABGAsxVAswXAAFeAAAoAszFAADUAAHSAABsAtLLAtKXAs5NAAC-AtJHAtCFAs9JAAGOAs_RAAD-AtBVAADAAAAyAtEJAAGOAtIRAtHVAAB0AAAiAADSAABsAAEEAtbPAtaXAtTNAtQJAAA6AtSRAAEKAAAMAtZVAtWJAAFoAtYRAAB0AAAMAABGAAEEAAFcAvSHAuHFAtgDAADUAt0PAtrTAtkXAAD6AtmLAABSAtqJAtpRAAGYAABEAADaAtzXAtuNAAA8AtwLAABSAtyVAADAAABGAAEEAt-XAt9LAt4TAAD6At8JAt7RAAGKAAAqAACkAAFcAuGLAuFTAuCNAAC-AuEVAABWAADYAAEEAAFcAu1VAugNAuVDAuMPAACWAuOXAAFeAuQLAAC-AuURAuTJAAAyAACkAABEAuXTAABWAuZLAAC-AufPAueRAudJAAAyAADaAAAqAAFcAuqDAupPAukXAAFeAuoRAunJAAH8AABoAABEAACiAusTAABWAu0PAuzJAuyRAuxXAAAsAAEEAAAqAABoAACiAvJNAvADAu5PAACWAu_XAu8LAAC-Au-TAADIAAHSAAFEAvCLAAC-AvIPAvHTAvGXAADqAAFEAAAiAAFcAvRPAvQJAvPRAvOXAAAsAAFEAAESAABoAACiAABsAzNbAw2TAvXVAABWAv9FAvaDAADUAvwHAvjPAveNAAA8AvgJAAEAAviRAAGaAAAyAvlRAAGaAvtNAvoLAAC-AvsBAvrZAACAAABwAAFaAvvXAAD6AADYAv4LAvzNAAC-Av1JAAGOAv3RAAGaAAAyAv8BAv7ZAACAAABwAABiAwfNAwALAAC-AwSXAwDPAADqAwLDAwKZAwHBAAFqAwJHAADIAABiAABwAwRBAwORAAGaAwQJAAA6AADGAAFaAweBAwXDAwWZAAFqAABwAwdHAwaJAAA6AwcRAAGaAADGAADAAAFUAwrBAwiRAAGaAwqJAwlLAAGOAwpDAwoZAAFqAABwAAAGAAAyAw1PAw0XAwzHAwwDAADIAwyLAAAoAAAGAABiAAFUAACyAx0DAxJLAw6FAADUAw8NAAC-AxEHAw_PAAAYAxDBAxCZAAFqAABwAACyAxIBAxHZAAFqAABwAABiAxLFAADUAxjVAxWHAxTPAxQJAAIAAxSRAAB0AAAMAxVXAAFeAAAoAxcNAxZJAAA6AxbRAAB0AAAMAxiBAxhXAxgZAAFqAABwAAH2AABiAxtPAxsNAxnHAACWAxrBAxqZAAFqAABwAABiAABGAxzBAxyNAxxZAAFqAABwAABGAAHQAyeLAx3NAAC-AyNFAyIHAyBXAx8JAAGOAx-RAAD-AyAVAADAAAAyAyDPAABSAyHBAyGZAACAAABwAADkAyMBAyLZAACAAABwAABiAydVAyUBAyRJAAGOAyTRAAB0AADSAycPAybXAyYJAAFoAyaRAAB0AADSAADkAACyAAAiAy-PAytXAymNAyjJAAA6AylRAAEKAAAMAysVAypJAAFoAyrRAAB0AAAMAABGAy9HAy0FAyzBAyyZAACAAABwAADkAy8VAy7NAy6BAy5ZAAECAABwAADkAAAGAAAiAADIAzMBAzLHAzKXAzFFAzEZAACAAABwAzJVAzIZAAFsAABwAAAiAAAoAAAYAAFaA2_ZA0EDAzRFAADUA0BHAzoPAzVNAACWAzfVAzYXAAFeAzaBAAFqAzeJAzdRAAH8AABEAAGuAzlXAziLAAAYAzkTAADIAABGAznBAAFqAAFUAz2XAzrVAAFeAzzNAzuLAAC-AzwTAADIAzyBAAFqAAHQAz1BAAFqAACyAz4BAAFqA0ANAz7LAAC-Az_TAz-VAABWAAFUAAAoAACyA0DBAAFqAABiA1UTA0tPA0SXA0JNAADqA0PFA0MHAAD6A0OBAACAAABiA0RLAAAoAAAGA0UVAABWA0gFA0dHA0YNAAA8A0cJA0bRAAGYAABEAAGcA0fBAACAAABiA0sHA0lNA0kBAAECAAFUA0rJA0qLA0pRAAAMAABEAAAGAAGcAADAA0vVAABWA09FA02NA0zLAAC-A01BAACAAAFaA08XA05HAAD6A07BAACAAABiAADYA1LNA1ALAAC-A1KRA1JBA1IHA1HJA1GXAAHAAADOAACkAAAYAAFaAAHCA1THA1SJA1RLA1QRAAAMAAE2AAAGAACkAAA8A2iHA11FA1mPA1ZBAACAA1lXA1cNAAA8A1kRA1fJAAAsA1hLAABSA1jVAADAAABGAAGsAADkA1wXA1pBAACAA1vLA1uRA1tJAAGKAACkAAGsAAFaA10RA1zBAACAAADkAABEA2NNA2CBA15PAAECA17LAAC-A2BRA2AVA1_JAAAyAACkAAAiAAHKA2ELAAC-A2MPA2LRA2KVA2JXAADYAADkAAAiAAGsAAFaA2hVA2YBA2RXAAFsA2XJA2WPA2VRAAG0AABEAADmAAG4A2gPA2fJA2eRA2dXAAAsAADkAAGsAAGuAACyAAAiA2-RA29XA20PA2tNA2oVAADYA2sFA2rBAACAAABiAAAiA2xFA2wBAACAAABiA2zJAAAsAAEYA28LA23NAAC-A27FA26BAACAAABiAAA8AAAYAADIAAF2AABwA9YbA6pBA4yZA3FFAACAA4JDA3cNA3JJAAA6A3TRA3MTAAAqA3SXA3PPAAEKA3RLAAD8AABuAADgA3VLAAD8A3bPA3aXA3ZTAAEIAAAMAAE-AABuA32HA3pTA3gRAAAqA3mJA3jPAAB2A3lLAADaAABuA3oVAABIAAAyA31XA3sRAABMA3yJA3vPAAB2A3xLAADaAABuA30VAAFsAAAyAADgA4ILA35JAADaA4BRA38TAAAqA4AXA3_PAAEaAAA8AADgA4HPA4GTA4FVAABIAAAyAAGmAAA8AAByA4xHA4ePA4VXA4ONAAECA4QVAAFsA4SJAAB2A4URAABMAAAyA4XNAAECA4ZJAAB2A4dRA4cVAAB0AAFwAAGyA4oXA4hVAAFsA4jRAABMA4nJA4mNAAA6AACmAAHEA4wNA4vVA4sJAAA6A4uRAAB0AAAsAAFwAACmAABgA6ohA59DA5ULA4_TA44NAACMA46VAABQA48RAAHwA4-JAAEeAAAyA5BJAAEeA5TXA5ENAACMA5MRA5HHAAGWA5JFAABcA5LPAAEcAAA8A5OFAABcA5SHA5RPAAAYAAF8AAGmAADgA5qTA5XRAAHwA5pPA5gHA5bVAABQA5dNAACEA5fJAAHyAAAyA5iFAABcA5oNA5lXAAEMA5nJAAA6AAE-AAByAABuA58PA57XA5yHA5vJAAHyA5xRAAGWAAAMA54NA51JAAA6A53RAAEKAAAMA56FAABcAAByAADgAABuA6nHA6AFAABcA6UPA6LXA6ENAACEA6GVAADCA6IJAAHyA6KRAAGWAAAyA6NNAACEA6TVA6QJAAHyA6SRAAB0AAGyAAFwA6eXA6XVAADCA6dNA6aRAAGWA6cJAAA6AAHEAACmA6mNA6lVA6iJAAA6A6kRAAB0AAAsAAFwAACmAABgAABwA8FhA6sZAABUA8EDA7XFA7WHA7DPA66XA6zVAADAA61NAAA8A63JAAEAA65RAAD-AAAyA68JAAEAA7CTA6_LAAAYA7BRAADQAAE-AADgA7VLA7OTA7HRAADQA7JNAAAGA7LVAAAiA7NJAADsAAAyA7UXA7RJAADsA7TRAAD-AAF8AADgAABuAABsA8DHA7wPA7lXA7cTAADIA7kVA7fJAAFoA7hLAAAYA7jRAAB0AAAMAAHWA7vVA7uTA7pJAAICA7rLAAAYA7tRAAB0AAE-AADgAAFEA76TA75NA74LA71VAABGA73XAADIAAFEAABuAACiA8CVA79RAAB0A8BJA8ANAAA6AACiAAF8AAHWAABsAACoA9XDA9WHA8vFA8cPA8TXA8MVAADAA8ONAAA8A8QJAAEAA8SRAAD-AAAyA8bTA8WJAAEAA8YLAAAYA8aRAADQAAE-AADgA8uLA8nTA8gRAADQA8iNAAAGA8kVAAAiA8mJAADsAAAyA8tXA8qJAADsA8sRAAD-AAF8AADgAABuA9FPA9AVA85TA80JAAICA82LAAAYA84NAAGGAACGA8_XA88NAADYA8-LAAAYAACGAADgA9ETA9DXAADIAAFUAACUA9VLA9OTA9NNA9KVAABGA9MXAADIAAFUAACyA9UXA9TNA9SVAAGUAACUAACyAADgAABuAABiAABOBBGZA_vDA-8LA-ZTA92NA9fBAAD8A9hFAAAGA9rHA9kXAADIA9mPAAAYA9qJA9pRAAAMAABEAACkA9tVAABGA91XA9wPAAAoA90JA9zRAAAMAABCAACkAADAA-MVA95FAAAiA-FHA98BAABIA9-PAAAYA-EJA-BRAAAMA-DXAADIAABEAACkA-LJA-IBAABIA-KhAABUAABiAAEYA-UPA-PXAAAoA-TJA-SRAAAMAABEAAGcA-YJA-XRAAAMAAE2AACkA-7XA-sBA-dNAAD8A-rRA-gFAACAA-mHA-jJAAFOA-lPAAAYAACkA-qJA-pPAAAsAAA8AAEYAAF-A-yPA-vHAAAYA-xhAABUAABiA-6RA-5JA-2HAAFOA-4hAABUAABiAACkAAF-AADgA_mTA_VBA_AVAABIA_UPA_JNA_EXAAEIA_GFAACAA_IHAAECAADAA_TJA_MFAACAA_SHA_PRAAASA_RXAADIAABEAAByAAFAAABuA_lPA_eHA_ZXAADIA_dJA_cRAAASAABEAAFAA_iFA_hhAABUAABiA_khAABUAABiAABuA_uPA_tXA_sJA_rRAAAsAAF-AAFAAADgAABuBALFBAKHA_zBAACAA__PA_6XA_3NAAA8A_5hAABUAABOA_-TA_9hAABUAABOAADgBAJLBAEXBADhAABUAABOBAIRBAHhAABUAABOAABEAABuAABgBBFHBAwPBAhXBAYNBARVAADYBAXRBAUBAAECBAWhAABUAABOAAHGBAgJBAbRAAAsBAfTBAeLAAAoAAAGAAF-AAG2BAvRBAoNBAlBAAECBAnhAABUAABOBAuJBAtTBAsLAAAMAAAGAADgAAG2AABEBBENBA9RBA8LBA3VBA2JAAAyAACkBA7TBA6JAAAMAACkAAAiAABuBBDVBBCTBBBLAABGAABuAAF-AAHGAACmAABgBDyhBC3BBBKFAABcBCMDBBxLBBONAACMBBiHBBZXBBSTAADIBBYRBBVJAAFOBBXPAAAYAACkAAF-BBbPAAAYBBhRBBgJBBfTAAAMAADgAACkAABEBBwJBBrRBBmTAAAMBBqXBBpPAAAsAAA8AADgBBvVBBuTAABQAAF-AABCAAEYBCDTBCCPBB7HBB2XAADIBB6JBB5RAAASAABEAAFABCBNBB-XAAEMBCAVAABQAADAAAByAABuBCLPBCKXBCJJBCIRAAAsAAF-AAFAAADgAABuBC2HBCjPBCYXBCRNAACEBCXJBCURAAAsBCWVAADCAAHGAAG2BCaNAACEBCiJBChTBCgRBCfLAAAMAAAGAABEAADgAAG2BC1JBCuVBCtLBCsNBCpRAAAyBCrTAABGAAF-AACmAABuBC0LBCzRBCyTAAAMAAAiAAHGAABuAACkAABgBDxDBDwHBDVPBDEXBC9TAADIBC_LAAAYBDDJBDCRAAAsAAF-AAFABDUTBDNFBDILAAAYBDMJBDLRAAASAABEAAFABDTRBDQJAAASBDSLAAAYAAFAAABEAADgBDnXBDmLBDfFBDaTAADIBDeRBDdJAAFOAACkAAF-BDhTAADIBDlRBDkJAAFOAACkAAF-AABuBDvRBDuJBDtTBDsLAAAMAABuAADgAACkAABEAABsAACoAABwBLxHBIAPBGpXBEGFBD5NAAA8BD7VAADABEBbBD-JAAEABEARAAD-AAAyBEFRBEEJAAAsAACOAAC6BFCDBEJTAADIBExVBEMNAADYBEgbBEXZBEQBAAFsBESLAAAYBEWhBEVjAAFuAAC-AABcBEZLAAAYBEfBBEcJAAFoBEeRAAB0AAAMAAFCBEwJBEjRAAAsBEvjBEqBBEnhAABOBEpZAAFsAABwBEuZBEthAAFuAABcAAFCAAF6AACOBFBjBE8ZBE1LAAAYBE7NBE4BAAECBE6hAAEUAABcAABGBFABBE_hAABOAABwAAFCAABWBF8bBFfBBFSNBFHVAADYBFJZAAECBFRTBFMRAAEKBFOLAAAoBFQJAAA6AADGAAAiBFeLBFVTAAAoBFdVBFYZAAFsBFaJAAFoBFcRAAB0AADSAAAiAAAGBFvVBFiNAADYBFuLBFlJAAFoBFtZBFshBFpRAAB0BFrTAAAoAADSAABcAAFCAAAGBF7TBFyLAAAoBF6NBF5hBF4ZBF3jAAEiAADUAAFCAABcAAAGAAAiBGojBGVBBGMNBGBVAADYBGLRBGEZAAECBGKTBGHLAAAoBGJJAAAsAAFIAAAiAAC6BGUJBGPRAAAsBGTTBGSLAAAoAAAGAAGCAACOBGnZBGeNBGbTBGahAAEiAABcBGdVAADYAAAiBGmJBGjTBGiLAAAoAAAGBGlRAAAsAAGCAACOAAFCAADUBH_VBHeTBHFNBGuFAAA8BGwDAAGGBG4bBGzRAAB0BG1JAAA6BG3LAABGAAFGBG6LAABGBHEJBG_BBG-RAAAyAABEBHDZBHCRAAAyAABEAAFCAAFIBHZJBHMFBHJbAAEABHLRAAA2AABEBHSDBHPbAAICBHRRAAASAABEBHYLBHVbAACQBHXRAAAMAABEAAAGBHdbBHcRAAB0AACSAACOBH-jBHtFBHiNAAA8BHoJBHlbAAEABHnRAAA2AABEBHsRBHrbAAB0AACOAACSBH9DBH4ZBH1NBHyBAAECBH0hAAEUAABcBH3LAAAYAAHYBH8hBH7BAABOAAFCAABwAAEkAADKAAC2BLwNBKFLBJYVBIFTAABGBInXBIYRBIJFAADABITZBIMBAAFsBIODAAGUBIQbAAB0BISJAAAyAACkBIVJAAAyBIXbAAB0AACkBIijBIbDAAGUBIdFAADABIhbBIgJAAA6AAGAAAGCBImbBIlJAAA6AAF4AAF6BJXjBJAbBIvZBIsJAAA6BIuRAAB0AAAsBI5FBIyJAAA6BI0DAAAGBI4BBI3RAAB0AAAsAAEEBI_BBI8JAAA6BI-RAAB0AAAsAAFCBJSDBJLZBJEBAAD8BJGFAAAGBJKJBJJRAAAyAABEAACkBJRhBJOFAAAGBJQBAABOAAFCAABwBJWRBJVJAAAyAACkAABEAADKBKEXBJlFBJgRBJdJAAG-BJfbAAD-AACkBJkbBJjJAAA6AAC4AAC6BJ_RBJsTBJpJAAAMBJrbAAC8AACkBJ-DBJ1ZBJwBAAD8BJ0hBJzjAAHcAABWAABcBJ9BBJ4JAAFOBJ8hBJ7jAABOAABWAABwAAFCAAAiBKDbBKCJAAA6AAC4AAC6AAC2BLvjBLOVBKrDBKYTBKRZBKMBAABIBKOFAAAiBKQhAABKAABcBKTFAAAiBKXhBKWBAABOAAFCAABwBKeRBKbbAAB0BKdJAAAyAACkBKqXBKlZBKkJBKjbAAA6AAHKAAAMBKpbBKoJAAA6AAAMAAHKAAAoBLNFBK8BBKvXAADABK3bBKyZAACABK0JAAA6BK2RAAB0AAAsBK7RBK6JAAAyAACkAABEBLMhBLFbBLARAAB0BLCJAAA6BLEXAADAAAAsBLHXAADABLLRBLKJAAAyAACkAABEAAC0AAAeBLuXBLTDBLSTAADIAAG6BLtFBLibBLbBBLYJAAA6BLaRAAD-AAC4BLhhBLeJAAA6BLgRAAD-AAC4AAC0BLsRBLnBBLmJAAG-AACkBLrhBLqJAAG-AACkAAC0AAC6AAAeAAC2AABuAAAgBRNFBOuDBNDNBMQVBL3TAAAiBL5LAAAGBMLjBMGBBL9ZAACABMDRBMAJAAAyBMChAABOAABwBMFhAABOAABwBMKhBMJZAAEOAABsAABiBMPPBMOXAADYAADKAABuBNCXBMTLAAAGBM1PBMWTAADmBMqRBMhBBMaZAACABMcJAAAsBMgjBMfhAABOAABwAABWBMphBMkbAAEKBMojBMnZAAEOAABsAABWAABiBM0bBMvBBMuJAAA6AAAMBMzhBMyJAAA6AAAMAABiAAC6BNBjBM8hBM5ZAAEOBM7BAABOAABsBNABBM_ZAACAAABwAABiAABuAAC2BOtPBN6VBNHTAAAiBNtXBNcbBNTBBNMZAACABNOLAADOBNQJAAFoBNSRAAB0AAAMBNbhBNWJAAFoBNYLAADOBNaRAAB0AAAMAABiBNsJBNfRAAAsBNrjBNmBBNjhAABOBNlZAACAAABwBNqhBNpZAAEOAABsAABiAAF6AACOBN5jBN0BBNxZAACABNzhAABOAABwBN4hBN3ZAAEOAABsAABiAADKBOsXBOnbBOSBBN_ZAACABOJLBOCJAADsBOETAAAoBOIhBOHjAABOAABWAABwBORTBOMRAADQBOQhBOPjAABOAAC-AABwAABGBOmhBOdLBOWJAADsBOYTAAAoBOcZBObjAAEOAABWAABsBOlTBOgRAADQBOkZBOjjAAEOAAC-AABsAABGAABiBOrRBOqJAAAsAACOAAC6AAC2AAAgBRMjBQTNBPuVBPXBBPIbBO1ZAACABO3JAAA6BPBLBO6TAABGBPAXBO9PAADYBO_RAAB0AAASAADIBPDRAAB0BPHPBPGXAADYAAFOAAAYBPOTBPLhAACUBPNZAACAAABwBPWRBPTPBPSXAADYAADIBPVJAAAyAACkAAF2BPthBPsZBPbTAABKBPlRBPebAAB0BPiPBPhXAADYAADIBPkLAAHcAAAYBPnLAAHcBPrPBPqXAADYAADIAAAYAABsAABiBQSTBQRXBQGBBP3PBP0ZAACABP2hAADcAABwBP5ZAACABQBbBQALBP9JAAA6BP_RAAC8AAC4AAAYBQFhBQELAACGAAAYAABwBQQhBQLPBQKZAAEiAABsBQPLBQOZAAHcAABsAAAYAABiAAC2AAEQBRDVBRCPBRBLBQsBBQdTBQahAACUBQcZAACAAABwBQlRBQgbAAB0BQkJBQjXAAAsAADIAACOBQrXBQqJBQpbAAFoAAF2AAHkAADIBRAhBQxTBQwZAABKAABsBQ5RBQ4XBQ1bAAB0BQ3JAAAsAACOAADIBQ_bBQ-JBQ9XAAFoAADIAAHkAAF2AABiAACKAAAgBRLPBRKXBRJTBRILAAAoAACKAAEQAAC2AAAgAABgAABeCE0nB4rfBeslBWvHBRUFAABeBT0DBRXjAABgBSRNBRiVBRbPAAAgBRdXAAC2BRfTAAEQBRhLAACKAAAoBRkPAAAgBRmLAACKBR8BBRphAABiBR5TBRyRBRtbAAF2BRvJAAHkBRxXAADIAAFoBR0XAADIBR4bBR3JAACOAAAsAAB0BR7ZAABsAABKBSMTBSFRBSAXAADIBSCJAAHkBSEbAAF2AAFoBSLbBSIJAACOBSKXAADIAAAsAAB0BSQhBSPZAABwAACAAACUBS3VBSUTAAEQBSWXAAC2BSiBBSZhAABiBSfPBScLAAAYBSeZAABsAAHcBShZAABsAAEiBSyPBSxZBSqbBSnhAABwBSpLAAAYAACGBSsLAAAYBSwJBSvRAAC4AAC8AAA6AACABS2ZBS1hAABwAADcAACABTPBBS6hAABiBS8ZAABsBTOTBTFRBTELBTBPAAAYBTDXAADIAADYAAHcBTNbBTKPBTJLAAAYAAHcBTMXAADIAADYAAB0AABKBTfbBTaTBTTRAAF2BTXPBTWJAACkAAAyBTZXAADIAADYBTehBTdZAABwAACAAACUBTzZBTyJBTpLBToRBTlPAAAYBTnXAAFOAADYAAB0BTxTBTsXAADIBTwPBTvRAAASAAB0AADYAABGAAA6AACABVgNBT3PAAAgBUrVBT6XAAC2BUAbBT9RAAC6BT_JAACOAAAsBUWBBUDhAABiBUNLBUGTAABGBUMRBUJZAABsBULjAAC-AAEOAADQBUVJBUUTBURZAABsBUTjAABWAAEOAAAoAADsBUqZBUhLBUaTAABGBUgRBUdhAABwBUfjAAC-AABOAADQBUpJBUoTBUlhAABwBUnjAABWAABOAAAoAADsAACABVfTBU6XBUvjAADKBU1BBUyhAABiBU0ZAABsAAEOBU5ZBU4hAABwAABOAACABVMbBU9JAACOBVLRBVAjAAF6BVGBBVDhAABiBVFZAABsAAEOBVKhBVJZAABwAACAAABOAAAsBVWBBVPhAABiBVVJBVULBVTRAAAMAAB0AADOAAFoBVeZBVdLBVcJBVbRAAAMAAB0AAFoAADOAACAAAAiBWUVBVjXAAC2BWTLBVyPBVnjAABuBVthBVqBAABiBVsZAABwAACABVxZBVwBAABsAABOAAEOBWSTBV_RBV2bAAC6BV8BBV5hAABiBV7JAAAMAAA6BV-JAAAMAAA6BWJBBWChAABiBWIbBWFjAABWBWHZAABsAAEOAAEKBWRZBWQJBWNjAABWBWPhAABwAABOAAAsAACAAADmAAAGBWuTBWtLBWcjBWZPAABuBWbXAADKAADYBWiBBWfhAABiBWhZAABsAAEOBWsZBWnRBWmhAABwAABOBWrJBWqhAABwAABOAAAyAACAAAAGAAAiBahPBWyNAAAgBYeLBW1jAABuBXXVBW4XAAC2BXUDBW7FAAAeBXHbBW-RAAC6BXEBBXBhAAC0BXDJAACkAAG-BXGJAACkAAG-BXPBBXKhAAC0BXOJBXNRAAC4AAD-AAA6BXTJBXSRAAC4AAD-AAA6BXWTAAG6AADIBX7DBXaFAAAeBXsBBXdhAAC0BXlbBXkXBXhRAABEBXjJAACkAAAyAADABXrRBXqJBXpXAAAsAADAAAA6AAB0BX6XBXzbBXwRAABEBXyJAACkAAAyBX5ZBX4JBX3RAAAsAAB0AAA6AACAAADABYPTBYKRBX_XAAAoBYFZBYCbAAHKBYEJAAAMAAA6BYHJAAAMBYJbAAHKAAA6BYObBYNJAACkAAAyAAB0BYXZBYWFBYThAABwBYVBAAFCAABOAAAiBYdBBYcFBYbhAABcAABKAAAiAABIBZMVBYhXAAC2BZBFBYoRBYlbAAC6BYnJAAC4AAA6BY8TBYrDAAAiBY1ZBYuBAAFCBY0JBYxhAABwBYzjAABWAABOAAFOBY7BBY4hAABcBY6jAABWAAHcAAD8BZAJBY_bAACkAAC8AAAMBZHRBZEbAAC6BZGJAAC4AAA6BZLJBZKbAACkAAD-AAG-BagTBZ_XBZQjAADKBZobBZXDBZURAABEBZWJAACkAAAyBZfZBZahAABwBZeFBZdBAAFCAABOAAAGBZnBBZmFBZjJAACkBZlRAABEAAAyAAAGAAD8BZ6ZBZxFBZsBAAFCBZwJBZvRAAAsAAB0AAA6BZ5JBZ4DBZ1BAAEEBZ3RAAAsAAB0AAAGAAA6BZ-JBZ9RAAAsAAB0AAA6BaPRBaGjBaDbAAF6BaFJAAF4AAA6BaODBaNFBaKbAAGCBaMJAAGAAAA6AADAAAGUBafFBaWZBaVJBaUbAACkAAB0AAAyBaeBBadDBacbBabJAACkAAAyAAB0AAGUAAFsAADAAABGBb5XBakVAAC2BbGTBanjAADKBa5FBaqDAAEkBawZBathAABwBavBAAFCAABOBa0NBazLAAHYAAAYBa4BBa3hAABcAAEUAAECBbFNBbAJBa9RAACSBa_bAACOAAB0BbEbBbDRAABEAAA2AAEAAAA8BbgNBbNJBbKbAACOBbMRAACSAAB0BbbFBbWDBbRLAAAGBbVbBbURAABEAAAMAACQBbabBbZRAABEAAASAAICBbfbBbeRAABEAAA2AAEABb4FBb3DBbwbBbvLBbmJAAFIBbsBBbpZAAFCBbrRAABEAAAyBbuRAABEAAAyAABGBb2RBb1JBb0LAAFGAABGAAA6AAB0AAGGAAA8BedFBdiDBcpbBb-jAADUBcSBBcBZAAFCBcLNBcEJAACOBcITBcHRAAGCAAAsBcKLAAAGAAAoBcPTBcOVAAAiAADYBcRhAABcAAEiBccNBcVJAACOBcbRBcYTAAGCBcaLAAAGAAAoAAAsBcoVBcfRAAC6BcnZBciTAAAiBcmLBclJAAFIAAAsAAAoAAECAADYBdHBBc4VBctTAAAiBc3LBcwNAAAGBcyhAABcBc0ZAAFCBc2jAADUAAEiAAAoBdGNBc7LAAAGBdFJBc-ZAAFCBdAhAABcBdERBdDTAADSAAAoAAB0AAFoAADYBdVNBdKLAAAGBdUTBdNVAAAiBdTZBdSJBdRRAADSAAB0AAFoAAFsAAAoBdhVBdgZBdZTAAAiBdfRBdeLBddJAADGAAA6AAAoAAEKAAECAADYBecTBd1VBdmjAABWBdsZBdpBAAFCBdrhAABwAABOBd0LBdvNAABGBdzBBdyhAABcAAEUAAECAAAYBebNBeIbBd5JAACOBeHRBd8jAAF6BeCBBd_ZAAFCBeBhAABcAAFuBeGhBeFZAABwAAFsAABOAAAsBeSZBeRLBeMBAAFCBeQJBePRAAAMAAB0AAFoAAAYBeaBBeZLBeWhAABcBeYjAAC-AAFuAAAYAAFsAADYAADIBerNBeqVBelbBeiRAAC6BekJAACOAAAsBepJBeoRAAAyAAD-AAEAAADAAAA8BrgjBlJbBhcZBexhAABwBftBBe0DAACoBe2HAABsBfSPBfBXBe6RAABEBe8JAACkBe-TAADgBfALAABuAAAMBfDLAABuBfLFBfKTBfHRAAF-BfJJAACkAAFOAADIBfRTBfORAAF-BfQJAACkAAFOAADIBfkXBfVTAADgBfdFBfYRAABEBfcJBfbLAAFAAAAYAAASBfjLBfgJAAFABfiRAABEAAASAAAYBfsTBfrLBfoJAAFABfqRAAF-AAAsAAAYAADIBhbFBgaDBfxHAABgBgFPBf0JAACkBf8VBf3LAABuBf5RAAHGBf7TAAAiAAAMBf-LAABuBgANAACmBgERBgDTAAF-AABGAAAyBgRXBgQNBgJJAAG2BgLTAADgBgNRAABEBgPLAAAGAAAMAACEBgZNBgUJAAG2BgYRBgXVAAHGAADCAAAsAACEBg2LBglTBgePAABuBggXAADgBgiJAAFABgkRAAF-AAAsBgnPAABuBgvHBgqNAAByBguXBgtVAADAAABQAAEMBg1XBgyJAAFABg0RAABEAAASAADIBhaNBhHHBg6JAAEYBhARBg9VAABCBg_TAAF-AABQBhGTBhDXAADgBhFPAAA8AAAsAAAMBhRXBhQPBhLRAABEBhNJAACkBhPTAADgAAAMAAAYBhZTBhURAAF-BhYJBhXPAACkAAAYAAFOAADIAACMAABcBi0DBiZFBhgHAABgBh2PBhjNAACmBhrRBhmVAAHGBhoTAAF-BhqLAABuAABGBhtLAABuBhzVBhwTAAAiBhyJAACkAAAMBh1JAACkAAAyBiGXBh5RAABEBiBNBh8JAAG2Bh-TAADgBiALAAAGAAAMBiFBBiEhAABOAABUAAECBiQNBiJJAAG2BiPRBiMTAAF-BiOLAAAGAAAoAAAsBiYVBiTRAAHGBiXBBiWhAABOAABUAAECAADYBibHAABgBizBBioPBifLAABuBilXBiiRAABEBikhAABOAABUBinhAABOAABUBiuXBirTAADgBithAABOAABUBiyNBixhAABOAABUAAA8AACABjoLBi_TBi4PAABuBi6XAADgBi8JAAFABi-RAAF-AAAsBjRBBjCPAABuBjKHBjHFBjGhAABiAABUBjJhAABiAABUBjQXBjNJAAFABjPRAABEAAASAADIBjnVBjUPAABuBjgNBjXJAAFABjfFBjaHAAByBjeRBjdXAABEAADIAAASAACABjmXBjlFBjkHAADAAAECAACAAAEIAABIBkMTBjrXAADgBj7BBj2PBjvRAAF-BjxJAACkBj1HBj0hAABiAABUAAFOBj6HBj5hAABiAABUAAAYBkLNBj-RAAF-BkKFBkFHBkCJAAEYBkEPAAA8AAAsBkJJBkIPAACkAAAYAAFOAACAAAD8BkwNBkbVBkUPBkRJAACkBkTRAAE2AAAMBkaXBkXJAAGcBkZRAABEAAAMAAAoBkvFBkkHBkfJAAEYBkjBBkihAABiAABUAABIBkuBBktPBkoJAACkBksRBkrXAABEAADIAAAMAAAYAABIAAAiBlIBBlHFBk-HBk9VBk2XAADABk8PBk5JAACkBk7RAABCAAAMAAAoAABGBlGXBlFPBlCJAACkBlERAABEAAAMAAAYAADIAAAGAAD8Bn5BBmehBlNDAABOBlPHAABiBl3FBliPBlTLAABuBlbTBlWXAADgBlYNAACyBlaVAACUAAGUBldNAACyBlhVBlgXAAFUAADIAABGBloVBllTAACUBlnXAAFUAADIBlwTBlrXAADgBlvNBluLAACGAAAYAADYBl2JBl1LBl0NAACGAAGGAAAYAAICBmLPBl6LAABuBmCTBl9XAADgBmBJBmARAAF8AAD-AADsBmKRBmJNBmIVBmHJAAAyAADsAAAiAAAGAADQBmVXBmOTAADgBmUJBmTLBmSRAAE-AADQAAAYAAEABmdVBmcNBmbJBmaRAAAyAAD-AAEAAAA8AADABn4ZBmhDAACoBnPFBmkHAABsBm4PBmvTBmoVAAHWBmuRBmrJAAF8BmtNAACiAAA6AAB0BmxNAACiBmzLAABuBm3VBm2XAAFEAADIAABGBnEXBm7VAAFEBm9TAADgBnDJBnCLBnBRAAE-AAB0AAAYAAICBnOTBnHVAAHWBnNJBnMLBnLRAAAMAAB0AAAYAAFoAADIBnRHAABsBnlPBnULAABuBncTBnXXAADgBnbJBnaRAAF8AAD-AADsBnkRBnjNBniVBnhJAAAyAADsAAAiAAAGAADQBnvXBnuJBnpTAADgBntLBnsRAAE-AADQAAAYAAEABn3VBn2NBn1JBn0RAAAyAAD-AAEAAAA8AADAAABUBpxZBn8hAABwBooDBn_HAABgBonFBoUPBoLXBoENAACmBoGVAAFwBoKJBoJRAAAsAAB0AAA6BoTVBoONAACmBoSRBoRJAAHEAAA6AAGWAADCBoeXBodNBoYVAAFwBocJBobRAAGyAAB0AAHyAACEBomNBolVBokJBojRAAAyAAGWAAHyAADCAACEAABcBpSLBo9TBosPAABuBouXAADgBo4HBozNBoyFAAByAABcBo3JBo2RAAAMAAEKAAA6Bo8JBo7RAAAMAAGWAAHyBpRRBpAPAABuBpKHBpJFBpENAAByBpIXBpHJAAE-AAA6AAEMAABcBpQVBpPNBpOJAAAyAAHyAACEAABQAAHwBpoTBpnJBpWXAADgBpmNBpfRBpeFBpbHAAGmBpdPAAF8AAAYAABcBplHBpkFBpjPAAA8AAEcAABcAAGWAACMAAEeBpwNBpvVBpuRBptJAAAyAAEeAAHwAABQAACMBrfFBqcDBp1HAABgBqJPBqAXBp5NAACmBp7VAAFwBp_JBp-RAAAsAAB0AAA6BqIVBqHRBqEJAAHEBqGNAACmAAA6AABMAAFsBqTXBqSNBqRJBqORAAGyBqQVAAFwAAB0AAB2AAECBqbNBqaVBqZJBqYRAAAyAABMAAB2AAFsAAECBrKNBqxHBqgLAAByBqwJBqpRBqkPAAA8BqmTAAGmBqoVAAAyAABIBqvTBqsXAADgBquPAAA8AAEaAAAqAADaBq_TBq0XAADgBq-RBq5JBq4VAAAyAAFsBq9PBq8LAABuAADaAAB2AABMBrJRBrEJBrDVAAAyAABIBrIPBrHLAABuAADaAAB2AAAqBreJBrVRBrULBrPPAABuBrRXAAE-BrTTAAAMAAEIAAD8BrdTBrYXAADgBrcPBrbLAABuAAD8AAEKAAAqAAA6AACABzOhBvVbBrkZAABwBugDBtRTBsEHBrpRAAF2BrrXAADIBr1PBruLAAAYBr0NBrxFAAA8BrzBAABiAACAAAC-Br9NBr6FBr5JAAEYAAAsBr8BAABiAACABsDVBsAFAAAiBsCBAABiAACAAADYBsyFBsbNBsIVAAAiBsSBBsLPAACyBsNJAAGuBsPRAAGsBsRXAADkAAAsBsaXBsVJAAG4BsXPAADmBsZRAABEAAG0AAFsBsnBBsmLBsfPAAFaBshRAAGsBsjVAAAiBslXAADkAADYAAC-BsxPBswLBsrRAAHKBstVAAAiBsvJAACkAAAyAAC-AAECBtCPBs5XBs2RAABEBs4BAADkAACABtBBBs8LAAFaBs-RAAGsBtAJAACkAAGKAACABtQBBtFXAADkBtPNBtIRAAGsBtOJBtNLBtMVAABGAADAAABSAAAsAAA8AACABt5PBt4VBtrFBteNBtXHAAA8BtZJAACkBtbLAAAGBtdRAAE2AAAMBtqLBthRAAHCBtjBAAFaBtlHAAAYBtnJAACkBtpXAADOAAHAAAC-BtzNBtuXAADYBtyHBtxBAABiAACAAAD6Bt3LBt2BAAFaAACAAAC-AABWBuVXBuUVBuJFBt-HAADABuGNBuBJAAGcBuDLAAAGBuFRAABEAAAMBuIBAAFUAAECBuNHBuMBAABiAACABuTNBuQJAAGcBuSRAABEAAGYAAA8AABWBufNBuaFBuZLAAAGAAAoBueHBudBAABiAACAAAD6AADqBvUFBulHBukBAABiAAFqBu_PBuyXBuxBBuqNAACyBuwLButTAAAoBuvVAAFUAABWAAC-AAFqBu-VBu3NBu2BAACyAAFqBu9LBu8TBu7BAAHQAAFqAADIAAC-AAFeBvTNBvKVBvFXBvEBAAFUAAFqBvJLBvITAABGAADIAAAYBvSXBvRBBvOJAAGuBvQRAABEAAH8AAFqAAFeAACWAADUBxtTBwwDBwHLBvoPBvbBAAFaBvdHAAAYBvfXAAAoBvlFBviVAAAiBvkZAABwAAFsBvnZAABwAACABv6XBvrHAADIBv1FBvuVAAAiBvwNAAAGBvyBAADkBv0ZAABwAAECBv3BAADkBv5ZAABwAACABwCNBv9VAABGBwBJBwARAAAMAAB0AAFoBwGJBwFRAAAMAAEKAAA6BwvNBwaFBwLVAAAiBwVBBwOPAACyBwQXAADkBwUJBwTRAADSAAB0AAFoBwZJBwYRAADSAAB0AAGOBwgHBwdBAABiBwfZAABwAACABwoXBwnPBwkBAADkBwmZAABwAACAAABSBwuJBwtRBwsVAAAyAADAAAD-AAGOAAC-BxcLBxbFBxEVBw7PBw2BAAHQBw4NAABGBw6ZAABwAAFqBw9NAABGBxDHBxABAABiBxCZAABwAAFqAACWBxSHBxNNBxIBAABiBxKXAAH2BxMZAABwAAFqBxRJBxQRAAAMAAB0AAA6BxWPBxVXAAAoAAFeBxaJBxZRAAAMAAB0AAIAAADUBxsFBxrNBxkHBxhBAABiBxjZAABwAAFqBxqPBxnBAACyBxpZAABwAAFqAAAYAAC-AADUBzNVByoFByHNBx8BBxzPAACyBx1XAAFUBx3HAABiBx7DBx6LAAAGAAAoAADIByGRBx_JAAAyByFLByCDAAAGByEZAABwAAFqAAGOAAGaBynLByWXByLBAAFUByTDByOHAADABySJByRRAADGAAGaAAA6ByVZAABwAAFqBymPByfDByaBAAFaByeRBydJAADGAAA6AAGaByhZAABwBylBBykHAABiAADIAAFqAADqAAC-BzMDBy3HBywLBytBAABiByvZAABwAACABy2NBy1JBy0RAAAyAAGaAAGOAAC-BzFPBzERBy9NBy8XAADYAAD6BzDLBzABAAFaBzCZAABwAACAAAC-AAGaBzLNBzKJBzJRAAAyAAGaAAEAAAA8AADUAABWB4qZB2_BB1IbBzTHAABsB0fFBzyVBzfNBzYPAACiBzaJAABoBzcRAAESBzeXAAFEAAAsBzpDBzoLBzjPAAFcBzlTAAAiBznXAAFEAADqAAC-BzxPBzsXAAFEBzwLBzvTAAHSAADIAAC-AACWB0INBz_DBz-TBz3PAACiBz5JAABoBz7RAAAqBz9XAAEEAAAsAABWB0BPAACiB0HXB0ERAABEB0GJAABoAAH8AAFeB0UDB0TTB0SLB0NPAAFcB0PRAAAqB0RJAADaAAAyAAC-AABWB0ePB0dXB0cLB0ZRAABEB0bJAACkAAAyAAC-AAFeAACWB1HDB00PB0rXB0kLAAFcB0mTAAEEB0qNB0pVAADYAABWAAC-B0tLAAFcB0zTB0wJAACkB0yRAAAqAAGKAAD6B0-TB03XAAEEB09NB08LB07VAABGAADAAABSAAA8B1GXB1FLB1CJAADaB1ERAABEAAGYAABSAAD6AADUB2OTB1xDB1cLB1NPAAFcB1PXAAEEB1XNB1SVAABGB1WJB1VRAAAMAAB0AAFoB1bJB1aRAAAMAAEKAAA6B1eXAAEEB1wNB1hHAABsB1pFB1oJB1lRAADSB1nVAAAiAAB0AAGOB1vJB1uRB1tVAAAyAADAAAD-AAGOAAC-B2FLB10HAABsB18PB15VB14FAAHSAADUB17XAAAoAAFeB2EJB2DNB2AVAABGB2CRAAAMAAB0AACWAAIAB2NFB2IHAABsB2MNB2LPAACiAAAYAAC-AADUB2-VB2pFB2eNB2TPAACiB2VXAAFEB2dLB2cRB2ZDAAAGB2bHAABsAADIAAGaAAAoB2oLB2hXAAFEB2nPB2kDAAFcB2mHAABsAADIAADqAAC-B2rHAABsB23PB22RB21XB2wJAAAsB20LB2zDAAFcAADUAAGOAAD6AAGaB29NB28JB27RAAAyAAGaAAEAAAA8AABWB4pDB4oFB31NB3cVB3THB3GLAAAGB3ITAAAiB3OJB3LRAAAyB3NbAAEYAAGaB3SRB3RbAABCAAGOAAAMB3VLAAAGB3bPB3YXAADYB3aTAAAiAADoAABYB30TB3tHB3gXAADIB3iPAAA8B3oJB3lRAADSB3nbAAEYAAB0B3sbB3rRAAF2AAAsAAFoB3zXB3wPAADmB3yLAAAGAABYAADCAABWB4JVB4AHB3_LB36PAAAYB38TAAAiB3-XAADAAADqAAC-B4IPB4HLB4ETAAAiB4GXAADOAADoAAC-AACEB4nTB4cHB4TRB4SLB4PPAAAYB4RXAADIAADYAAC-B4bJB4YPB4XLAAAYAAC-B4aXAADIAADYAAAyB4mPB4lLB4iRB4hXAAAoAADCB4kXAAAoAADCAAC-AACEAABWAABcAABOAABUB7NlB6APB5VHB4wFAABeB5CDB4zNAAAgB47XB42TAADIB44LAAAYB46VAAFWAABGB5BVB4-TAAHqB5ALAAAYAAGoAAFkB5MXB5FNAAAgB5LLB5ITAAAoB5KVAAFWAAAiAAAGB5UTB5PNAAAgB5TLB5SVAAG6AAFkAAAGAAAkB5rXB5YNAAAgB5iLB5bTAAAoB5hFB5eDAAAeB5gVAAFWAACgAAAAB5qDB5pFB5mVAAFWB5oTAAEkAABGAAAAAAACB5_FB52DB5vNAAAgB51VB5yTAAAiB50LAAAeAAGoAAFkB5-TB59VB56LAAG6B58NAAAgAAACAAFkAADIAAAAB6sXB6XHB6EFAABeB6ODB6HVAAFWB6JTAADIB6NLB6MNAAEmAAAEAABqB6WLB6RVAAFWB6VTB6UNAAHYAAAEAAAiAAG8B6rFB6iDB6bVAAFWB6hNB6eLAAAGB6gTAAEkAABqAAAEB6qLB6lVAAFWB6pNB6oTAAHYAACgAAAEAAAYAAAAB7MNB7LVB68DB61FB6yLAAAGB60TAAAiAAAoB67HB64LAAEmB66TAAHqAAAoAAAAB7ELB6_TAABGB7DHB7CFAABeAAAkAADIB7KTB7JHB7IFAABeAAG8AAAYAAAoAAFkAAAECA_HB-kPB8hXB7cDB7TTAADIB7VjAABgB7bVB7YLAAAYB7aNAADYAAC-AABWB8CFB7fNAAA8B7hVAADAB79bB7ojB7lLAABuB7nTAADgAABGB74ZB7vBB7sRAABMB7uJAAB2AAAyB73hB72LB7zRAABkB71JAAD4AAAyAAC-AABOB78BB77hAABiAABUAAFqB8BRB8AJAAAsAAA6AAB0B8gjB8FLAABuB8ZbB8OBB8JTAADgB8NNB8MVAADYAAAiAAAGB8YZB8XhB8STAADgB8UJAAD4B8WRAABkAAAMAABcAACAB8fJB8cRAAAsB8eTAADgAADQAADsAADUB-jVB9gFB8lNAAA8B8zLB8sJB8pTAAHIB8rjAABuAADKB8ybB8vTAAHIB8xjAABuAADKAAA6B9LJB9KjB83DAABgB9JTB86RAAA2B9ChB89BAABiB9BZB9AbAAD4AABEAAD8B9IBB9HZB9GbAAB2AABEAABUAACMAAGoAAC-B9fbB9eTB9dRB9QDAAAiB9WBB9ThAABiB9VZAAESAABUB9cZB9bhB9ajAADuAAC-AACMAAD8AACSAAGoAAA6B9wDB9jjAABgB9vTB9mNAAGGB9qJB9pLAAAYAAC-B9ubB9tLAAAYAAC-AAA6AADKB-iTB91LB90jAABuAADUB-NJB-CBB-BjB96hAABiB98RAAF8B-AZB9_bAAB2AABEAABUAADUB-MZB-LhB-KjB-HRAAF8B-JbAAD4AABEAADUAABcAACAB-hbB-gNB-XBB-ShAABiB-WZB-VRAAEyAAFGAABUB-fZB-ehB-dRB-cjAADuAADUAAFGAABcAACAAAAGAADsAAAkAAC2CAAXB__NB_CFB-pVAADAB-1RB-wjB-tLAAByB-vTAADgAABqB-0LB-zTAAH2AABWAAGgB-7TB-4jAADgB-6LAAH2AAGgB_BbB_AjB-_LAAByAABqAABWAAB0B_MDB_FjAABgB_HTAADIB_LVB_KLAAGUAAGgAABWB_-LB_RTB_QjAADgAADUB_pRB_eBB_djB_WhAABiB_YJAAE-B_cZB_bbAABMAACkAABUAADUB_oZB_nhB_mjB_jJAAE-B_lbAABkAACkAADUAABcAACAB_9bB_8VB_zBB_uhAABiB_yJB_xZAAGiAABUAAGAB_7ZB_6jB_5JB_4hAAB4AABcAAGAAADUAACAAAAiAADQAAG8AAAECA-NCA9VCAMLCAFTAABGCALjCAIFAAByCAKDAABgAAAkAADKCAQDCAPjAABgAAGgCAmBCAlTCAkFCAVhAABiCAdJCAYRAAAyCAcZCAbbAABoAABEAABUCAjbCAiZCAhRAAESAAAsAABUAACkAAG8AAAoCA8ZCA7FCAwJCArRAAAyCAvbCAuhAABmAAC0AABECA6bCA5TCA4hCA3RCA2jAADuAAGgAAAsAAC0AAAoAACkAAG8AAEWAAC2AAAECEzFCCmDCBzNCBUVCBFTAAAiCBNjCBIPAACmCBKLAAAGCBMXAAFwAAAoCBPLAAAGCBTPCBSXAADYAADKAAGgCByXCBbPCBYjAACmCBaTAADmAABWCBjRCBeLAAAGCBijCBhTAADgAABqAAGgCBxbCBwJCBnLAAAGCBvjCBsBCBrTAADgAABqCBuTAADgAABqAAGgAAAUAAB0AAC2CClPCCMXCB7VCB4jAAFwCB6LAADOAAC-CCHbCCCLCB_TAAAoCCBjAABuAABWCCGTCCFjAADgAAC-AABGCCLRCCKJAAAsAAA6AAB0CCkVCCVJCCQTAAAiCCUjCCTLAABuAAGoAADKCCjbCCiRCCZTAAAiCChjCCeBCCdLAABuAAGoCCgLAABuAAGoAADKAACSAAA6AAC2AAAECEaNCEPVCDaBCDZjCDALCCthAACGCCvTAABGCCxPAABuCC5RCC0JAAAyCC4ZCC3bAAESAACkAABUCC_JCC-bCC9ZAABoAABUAAF2AAASCDYPCDDXAADYCDNJCDGRAAAyCDMbCDJhAACyCDLZAABoAABUAABECDXTCDQhAACUCDWRCDVZCDUbAAESAADyAABUAAFOAADIAAAYAAHmCEOjCD1LCDeTAABGCD0XCDhPAABuCDrRCDkJAAAyCDqZCDpbCDohAABkAAGSAACkAABsCDzbCDyZCDxJCDwhAAB4AAGSAAASAABsAAF2AADICENPCD4XAADYCEMTCEDJCD8RAAAyCECZCEBbCEAhAAD4AAGSAABEAABsCELbCEKZCEJRCEIhAADuAAGSAAFOAABsAADyAADIAAAYAAHmCEZTCEYXCEVPCEUjAADgAAHmCEXjAADgAAHmAAC2AACgCEyPCExLCEsTCEfXAAAoCErVCEkJCEjjAABuAAHmCEqRCEpbCEojAABuAAHmAAA6AACSAAC2CEwVCEvjAABuAAHmAACgAAACAAAEAAAACXaFCOxNCJiVCGRHCE6PAAA8CE8XAADACFqTCE_LAABGCFNfCFClAACICFIbCFFRAABCCFHJAAEYAAAsCFMJCFLRAAAyAAAuAAAwCFpjCFQDAAAiCFkbCFbBCFUhAACUCFaZCFXJAABoCFZRAAESAAAsAABwCFjZCFihCFfJAAFSCFhRAADuAAAsAAFaAAEWCFoJCFnRAAAyAAAuAAAwAABuCGQLCGLbCF0fCFvlAACICFxRAABCCFzJAAEYAAAsCGKjCF3DAAAGCGFZCF-hCF7JAAB4CF9RAAEqAAAsCGEBCGBJAABoCGDRAAESAAAsAADkCGJBCGIhAACGAABwAABAAADgCGPRCGOJAAAyAAAwAAAuAAAoCHZDCGUTAAAiCGWLAAAGCG8PCGZXAADYCG3bCGifCGdlAACCCGfJAACkCGhRAAE2AAAMCG2jCGtBCGmhAABOCGsZCGpJAABoCGrRAAESAAAMAABwCG1ZCG0hCGxJAACsCGzRAAGIAAAMAABiAABsAADgCG7RCG6JAAAyAAE4AAAuCHUbCHTjCHKBCHBlAADUCHHZCHEJAABoCHGRAAESAAAMCHJhAABOAABUCHSZCHRhCHOJAACsCHQRAAGIAAAMAABiAAH-AABuCHYRCHXJAAAyAAAwAAGkCIbBCIajCHzTCHeLAABGCHglAABWCHyPCHjXAADYCHtbCHqZCHnJAABoCHpRAAESAAFOCHshAACUAABUCHxRCHwJAAAyAAGQAAAuAAAYCINbCIMXCH_fCH4PAADYCH6lAAC2CH8JAAGcCH-RAABEAAASCIBPAADYCILLCIEhAACGCIKZCIHJAABoCIJRAAESAAASAABwAAAYAADICIZRCIQJAAAyCIYLCIXPCIUlAAC-CIWXAADYAADIAAAwAAGQAAHuAABgCJhjCI4TCIfLAABGCI3PCIilAABWCI2ZCItJCIshCInbAAFSCIpXAADYCIrRAAAyAAAuAABiCI1bCI0hCIxRAADuCIzXAADYAAFOAABiAAGQAAH-AAAYCJWbCJDfCJCXCI9PAADYCI_JAAGcCJBRAABEAAASAADICJVZCJUhCJPLCJIRAAEqCJKJAAB4CJOPCJNXAADYAADIAAASCJTPCJSXAADYAADIAAAYAABiAABsCJgRCJZJAAAyCJfLCJePCJdXAADYAADIAAAwAAGQAAHuAABgCOwXCNNTCKuPCJnHAAA8CJpDAADmCKFfCJslAACCCJ-BCJ3bCJwZAACiCJyRAABECJ0LAAAoCJ2JAACkAADeCJ5LAAAoCJ9JCJ8RAAAsAAB0AAGQCKEZCKDhCKCjAAD0AABgAABiAAH-CKtjCKILAAAoCKcJCKTBCKMhAADcCKSZCKPRAAAsCKRbAABoAAB0AABwCKbZCKahCKXbAADwCKZRAAAsAAB0AABiAABsCKsbCKlBCKkRCKhhAADcCKjZAACqAABwAADeCKrZCKqRCKphAADuAABiAADeAABsAADyAABgCLsHCK9fCKylAACICK4bCK1RAABECK3JAAEYAAAWCK8JCK7RAAG-AAB0AAAwCLXJCLALAAH2CLWjCLDDAADICLNBCLGhAADoCLMZCLJRAAG-CLLbAABoAAB0AABwCLVZCLUhCLRbAAH4CLTRAAG-AAB0AAFaAAEWAABuCLrbCLaLAAH2CLqRCLpjCLeDAADICLkBCLhhAADoCLjZAABMAABwCLoZCLnhAADuAAFaAAEWAABuAAAUAAAwCMoJCMPDCLwLAAAGCL6fCLzbAAG4CL5jCL2lAADKCL4RAADSAAB0AABuCMGhCMFjCL-BAABOCMEZCMBbAACsCMDRAADSAAB0AABsAABuCMOZCMNBCMKRAADSCMMbAABoAAB0AABiAABwCMnjCMmLCMTlAAC-CMdhCMWRAAAMCMcbCMZZAAB4CMbBAACGAAH-AAB0CMlZCMkBCMhRAAAMCMjbAABoAAB0AABiAABUAAAYAABgCNMbCNLRCMsfAABECNABCM3DCMwLAAAGCM2jCMzhAABOCM1ZAAAqAABwAABuCM_jCM-LCM7hAACGCM9ZAAFmAABwAAAYAABgCNKZCNJhCNEjAADuCNIDCNHLAAAGAABuAABgAABiAABsAAAWAAAwCOFPCNYlCNRHAAA8CNTfAACCCNXDCNWjAADUAAHoAACgCNaHAAA8COEDCODjCNwBCNtZCNmbCNhLAAAGCNjJAABoCNlRAACqAAAMCNoLAAAGCNsRCNrJAAAsAACQAAB0CNvhAABOAABUCOCZCOBhCN6bCN1JAACsCN3LAAAGCN5RAACuAAAMCN8LAAAGCOARCN_JAAAsAACQAAB0AABiAAH-AABWAAHqCOvLCOKlCOJjAAC-AAHoCOujCONDAAAGCOtHCOeRCORJAAG-COdbCOYZCOVBAABMCOXhAAH6AABQCOchCObBAACGAABIAABUAAAwCOsbCOrJCOmZCOjBAABoCOlhAAB4AABQCOqhCOpBAACGAABIAABUAAAWAAB0AAHqAABWAAAaAAAcCXZPCVCLCRvXCPeHCO3VAADACO5TAAAoCPdjCO8lAABSCPYbCPRZCPEBCPBJAAB2CPDRAABMAAAyCPKJCPHhAAB4CPJDAAAYAABQCPQRCPNhAABaCPPDAAAYAABQAAAyCPXhCPUDAAAYCPWBAABYAABIAABUCPcRCPbJAAAsAAA6AAB0AAHoCQYfCPhTAAAoCQBVCPkDAADOCP0RCPnlAAC2CPtBCPqbAABECPsJAAAsAAA6CPzZCPwbAABECPyJAAAsAAA6AAH-CP8BCP3lAAC2CP7bCP6JAACkAADWAAHuCQAbCP_JAACkAADWAAHuCQXjCQElAAGgCQSbCQLZCQIJAACkCQKRAABEAAAyCQRBCQOJAACkCQQRAABEAAAyAAH-CQWRCQVJAAAsAAA6AAB0AAHoCQ8DCQbVAADOCQzZCQubCQfTAAAoCQtjCQmhCQjJAAB4CQlRAABaAAAyCQsBCQpJAADaCQrRAAEaAAAyAABiAAHoCQyRCQxJAAAsAAA6AAB0CQ7hCQ6BCQ3jAABOCQ5TAAAoAAHoAABsAABwCQ-TAAAoCRYRCRXVCRMBCRDJAAAsCRLbCRGZAAESCRKhCRJjAADMAABgAABwAAA6CRWZCRVhCRQJAAAsCRUbCRTjAABaAABgAAA6AABiAABsAACgCRubCRtVCRkBCRjJCReZAAFyCRihCRhjAADMAABgAABwAADWCRsZCRrJCRqhCRpjAAB4AABgAABiAADWAABsAACgAAF2CVBVCTeRCSVTCR0HAAHICR6fCR3bAAHKCR5JAAAMAAA6CSIBCR9DAAAiCSHjCSAhAACUCSGZCSDJAAAMCSFbAAESAAA6AABwAABgCSUZCSLDAAAiCSTjCSShCSPbAADuCSRJAAAMAAA6AABiAABgAABsCS1HCSefCSZlAACICSbbAABCCSdJAAA2AAA6CS0jCShDAAAYCSrBCSkhAABYCSqZCSnJAAA2CSpbAAESAAA6AABwCSzZCSuJAAA2CSybCSxhAAHOAADkAAA6AABAAADgCTdDCTIfCS5bAAHCCTBBCS-lCS9jAADUAADgCTAJAADGAAA6CTHjCTElAADUCTGJAADGAAA6AADgCTUhCTTjCTMBAABOCTSZCTPbAAGICTRJAADGAAA6AABsAADgCTcZCTbBCTYJAADGCTabAAESAAA6AABiAABwAADICUMfCTnHCTilAACICTmbCTlJAACkAAA-AAAuCUHBCT6DCTzlCTsjAADUCTuZAAFCCTybCTxJAACkAAA-AAAuCT1ZAAFcCT5bCT4JAACkAAA-AAAuCUGTCUFjCT-lAABWCUAZAAHSCUEbCUDJAACkAAA-AAAuAABgAADICULbCUKJAACkAAA-AAAuCVAbCU_JCUgHCURTAAHICUfjCUUDAAAYCUaZCUXhAAB4CUZBAAB2AADkCUeBCUdhAABYAABwAABAAADgCU0BCUrDCUkTAAAiCUqjCUnhAABOCUpZAADaAABwAADgCUzjCUyTCUvhAACUCUxZAAB-AABwAADIAABgCU-ZCU9hCU4jAAB4CU8DCU7TAAAiAADgAABgAABiAABsAAA-AAAuAAAcCWuXCVrHCVGVAADACVqTCVpjCVKlAAD6CVkbCVdZCVURCVPDAADICVRBAABMCVThAADuAACMCVcJCVXBAAB2CVZhAADwCVbDAADIAACMAAAyCVfDAADICVjhCViBAADoAAD8AABUCVoJCVnRAAAsAAB0AAA6AAHeAABGCWtDCWsjCVvlAADUCWZbCWEBCWBZCV6TCV1VAAAiCV3JAAEgCV5RAAAqAAAyCWAVCV9JAAFyCV_RAAESAAAMAABGCWDhAABOAABUCWYZCWXhCWOTCWJJAADwCWLRAADuCWNVAAAiAAAyCWSJCWRVAAF0AABGCWWRCWVVAAGIAABGAAAMAABiAAH-CWrJCWiBCWdRAAAsCWhVCWgTAAAiAAC8AAB0CWqZCWlRAAAsCWpVCWoTAAAiAAC8AAB0AAH-AAA6AAHeAAAICXYTCXXVCWyDAAAiCXWHCXVjCW2lAABWCXGJCW5RAAA2CXFbCXAZCW9BAAB2CW_hAAHMAACMCXEhCXDBAACUAAD8AABUAAAuCXUbCXTRCXOZCXLBAAESCXNhAADuAACMCXShCXRBAACUAAD8AABUAAA-AAA6AAHeAAAIAAAcAAA0AAAKCiaHCdbDCaCPCYdXCXgTAADICXiLAAAYCYYjCXplCXmVAAFeCXoNAACWAABGCYBBCX0bCXxZCXuJAAB2CXwRAABMAAAMCXzhAABOAABUCX8JCX3RAAAsCX7VCX6NAADYAAC8AAB0CYANCX_VAADYAACQAAA6CYXhCYKbCYJZCYGJAACcCYIRAACeAAAMAACACYSJCYNRAAAsCYRVCYQNAADYAAC8AAB0CYWNCYVVAADYAACQAAA6AABcCYcVCYbNAADYAAHeAAHoCaBVCZWNCYnlCYifAACCCYkjAACWCYmTAAGGAADgCYpTAAGGCZFbCY4BCYzZCYuLAAAYCYwJAAB2CYyRAAEyAAAMCY3jCY2hAABOAABUAADgCZEhCZDjCZCZCY9LAAAYCY_JAACcCZBRAAE6AAAMAACAAADgAABcCZVRCZOBCZNjCZKLAAAYCZMJAAAyAAE4AADgCZUhCZRLAAAYCZTJAAAyAAE4AABcAAAuCZYLAAAYCaATCZ_jCZclAABWCZwJCZnBCZkbCZhZAAB2CZjhAABOAABUCZmRAAASAAAuCZvhCZqRAAASCZubCZtZAACcAACAAAAuAABcCZ-bCZ9RCZ4BCZ1ZAAAqCZ3hAABOAABUCZ8hCZ7ZAADuAACAAABcAAA-AAA6AAHeAAA0AAAcCdaNCcrVCbAXCaNlCaIfAAC2CaKLAAGUCaMjAAFeAABuCaPLAAGUCarbCaeBCaZZCaUTAADICaWJAAGiCaYRAABMAAAMCadjCachAABOAABUAABuCaqhCapjCaoZCajRAACeCalJAAGeCanTAADIAAAMAACAAABuAABcCa_jCa0hCavTAADICazJCayRAAAyAAGkAAAwCa-ZCa9BCa4TAADICa8JCa7RAAAyAAGkAAAwAABcAABUAABuCcETCbPlCbEfAAEQCbKbCbHLAABGCbJjAABWAABuCbOJCbNRAAAyAAAuAAAwCbrRCbSLAABGCbgBCbdbCbWZAAAqCbYfAAF2CbchCbbjAABOAABuAABUCbfJAAAyAAAwCbqhCbjJAAAyCbpbCboZCbnjAADuAABuAACAAAAwAABcCcDbCb4BCbvLAABGCb3jCb0ZCbzJAAHsAAAsCb2hAABOAABUAABuCcChCb7LAABGCcBjCcAZCb_JAAFSAAAsAACAAABuAABcAAAuCcqLCcpjCcIlAAC-CcYBCcTbCcQZCcNRAAEwCcPJAADaAAAsCcShAABOAABUCcXJCcWRAAAyAAAuAAAwCcohCchRCcgZCcdbAAEqCcfJAAAyAAAwAACACcnbCcmZCclJAAB4AAAsAACAAAAuAABcAADgAAAoCdZXCcuTAADICdYLCdXjCcylAAC-CdGRCc9BCc6ZCc3bAABMCc5JAAFOAAAwCc8hAABOAABUCdFhCdEZCdBbAACeCdDJAAFOAAAwAACAAABcCdWJCdPBCdObCdLZAADaCdNhAABOAABUAAB0CdVZCdUhCdTbAAB4AAB0AABcAACAAAAWAAHoAAAaAAAcAAAKCg7XCfYPCfXjCecBCeBTCdiLAAAoCdolCdlfAADKCdnNAADqAAAGCd2bCdzZCdsJAAB2CduRAABMCdyNCdxVAADYAADGAAAGCd1hAADoAABUCeAJCd5hAADoCd7RAAAsCd_VCd-NAADYAAAGAAB0AADsCebVCeENAADYCeWbCeLfCeIRAABECeKJAACkAADSCeRZCeOJAAB2CeQRAABMAADSCeVhCeULAABYAAAGAABwCeaJCeZRAAAsAADQAAA6AAAiCe-TCellCegfAADKCeiNAADqCekLAAAoAAAGCe9hCe8ZCepLAAAoCezbCesJAADwCeuRAADuCeyNCexVAADYAADGAAAGCe7JCe2RAAAsCe6VCe5NAADYAAAGAAB0AADsAACAAABcCfWVCfBNAADYCfRbCfQZCfPhCfKRCfHfAABECfJLAABaAAAGCfOJCfNLAAB4AAAGAADSAAGwAACACfVJCfURAAAsAADQAAA6AAAiAAFQCg6jCg5NCgwLCgDVCfelAAC-CfwhCfhTAABGCfrbCfkBAAH0CfqZCfnJAAB4CfpRAAEqAAAQAACACfvRCfuJAAAyAAAwAADQCgCBCgBZCf6JCf1bAAGiCf3RAAAyCf5TAABGAADQCgAbCf9RAABMCf_TAABGAAAQAAAwAABUAABcCgbRCgaTCgHlAAC-CgRhCgOZCgLbAADuCgNJAAAMAAAwCgQBAADoAACACgZBCgYZCgVbAABMCgXJAAAMAAAwAABUAABcAAAiCgvbCguJCgflAAC-CgpBCgkZCgjTAAHaAAAiCgohCgnTAADoAAAiAABUCgthCgsZAAB4AACAAABcAAAWAAB0Cg4fCg3lCg0VAAC2Cg2TAADKAAAaAAAeAAG8AAAKAAFQCiZTCiYVChnNChmjChBLAABGChDlAABWChlPChUBChPbChMZChJJAAB2ChLRAAEyAAFKChOhAAFMAABUChTJChSRAAAyAAAuAADsChkhChdJChYRAAAyChcbChbZAAFSAACAAAAuChjbChiRChhZAADuAACAAAFKAADsAABcAAAeAAFQCiXPCiWjCiDJChslAABWCh4BCh3LCh0ZChxbAAB2ChzRAAAMAAAuCh2hAABYAABUAAAGCiChCiBZCiALCh9bAAB4Ch_RAAAMAAAuAAAGAACAAABcCiVbCiURCiHlAABWCiPBCiOLCiLZAAHgCiNhAABYAABUAAAGCiThCiSZAADuAACAAABcAAA-AAA6AAFQAAAKAAAcAAAmAAAO"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0336
