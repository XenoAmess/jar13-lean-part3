module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1329

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1408, 1984, 448, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [129], [130], [68], [132], [258], [257], [136], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨49254, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨792, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1686, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨51856, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543376, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540757, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542294, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨546816, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53840, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545360, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨553472, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨791120, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24656, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨166, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨811, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨1539, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨1320, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨4613, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2376, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨5126, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨6246, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨27136, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨4398, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨25416, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨197376, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨655504, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨29286, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨221256, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨591264, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589960, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1307, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩,
  .edge ⟨24675, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1422, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨54368, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26208, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨4488, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨29376, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨4381, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [66]⟩⟩,
  .edge ⟨540864, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24773, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨26310, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨295104, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨2659, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨4771, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨41123, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55296, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53576, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26904, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨299619, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨45568, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51592, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45336, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51875, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53859, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41104, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40965, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4662, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨425989, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨51485, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543112, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196632, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨27021, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (3,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329984, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨608512, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨655365, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417792, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨295014, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41014, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297526, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332224, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨303184, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨399365, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨30725, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨305664, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨393413, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨594176, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨200965, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨395776, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330264, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨393296, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨327752, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨301056, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792576, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396291, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨399523, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨197891, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨241920, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201123, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨223488, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨42502, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52230, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353024, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨44118, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨922112, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3155, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨430592, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49237, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201352, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨198992, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨357000, ⟨[(0,7), (4,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨360584, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨364800, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3270, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨365608, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365099, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198184, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨196651, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨201262, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨360494, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨919046, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨47184, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352397, ⟨[(1,6), (4,6), (0,7), (4,7), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨353934, ⟨[(2,6), (4,6), (0,7), (4,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨352299, ⟨[(1,6), (2,6), (0,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨353832, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨549768, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6229, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨909, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨361379, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426147, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361888, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361221, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427680, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427526, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361734, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52384, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42656, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51717, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42270, ⟨[(2,6), (4,6), (0,7), (1,7), (0,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50510, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46128, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330283, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨330792, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨789155, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330381, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨196749, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨788997, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789664, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54355, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46083, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198286, ⟨[(2,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨330894, ⟨[(2,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [68]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789510, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2757, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨5267, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨431107, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365595, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨553987, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658112, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43712, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590597, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426038, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548918, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659968, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592230, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591110, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨431152, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360477, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5173, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨548869, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨554032, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365080, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199109, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨199011, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨393315, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨655523, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44227, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658627, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199755, ⟨[(1,6), (2,6), (0,7), (3,7), (2,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨596040, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361360, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202829, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨660483, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨661603, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨47203, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300128, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29005, ⟨[(1,6), (4,6), (0,7), (3,7), (0,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨245837, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222560, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨250211, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299336, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45355, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25931, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨225638, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨237614, ⟨[(2,6), (4,6), (0,7), (2,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨250955, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (2,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201867, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨42379, ⟨[(1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696320, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨674819, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,10), (4,10)], [66]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨248208, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426128, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396336, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨197936, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨396438, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨198038, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨52371, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549008, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329043, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨630808, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨589853, ⟨[(1,6), (4,6), (0,7), (1,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨632067, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨27651, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨632112, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨609307, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (3,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨609320, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51502, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329056, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨589870, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671824, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨199240, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨361875, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786517, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786534, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332134, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨332117, ⟨[(1,6), (4,6), (1,7), (3,7), (0,8), (4,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨545888, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791648, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791635, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201014, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨607584, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨631552, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨30864, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨673376, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨656902, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671843, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨658022, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606280, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨201104, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨632360, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨630827, ⟨[(1,6), (2,6), (0,7), (2,7), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨49997, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨607075, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨41774, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨250440, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237704, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨398531, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨328528, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨227464, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨333960, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨657056, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30774, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨41864, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656264, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BR8ZAehTAKCPAAFJAACCAFdNAAIXAACGAA6nAALjAAFGAANdAABYAAPlAACEAAVRAASHAABSAAUhAACqAACMAA5hAA4bAApLAAafAABwAAiFAAdDAAAkAAfBAAAuAAhVAABgAAC6AAoBAAlDAABkAAnVAABgAADIAACAAA3VAAsfAABwAAyFAAvBAAAuAAxDAAAyAAAAAA2BAA1DAAAoAAFCAACAAAGUAACWAACQAB2fAA9lAABeAA_bAABwABBdAAAEABdBABWRABFHAABSABVjABODABJLAABkABLVAAAoABNhAAA8AAEcABQFAAAuABULABTVAABgAAEwAAFEAACWABchABbHABajAADWAACWAABsAACQAB1jABkhABhHAADWABjRAAA8AABsAB0RABnHAABSABvDABuFABrLAAAkABtVAAAyAAEcAAFSABzLAByVAABgAAGoAAAAAACQAACWADYFAB5BAAAuACrhACWDACLHAB-RAABSACAjAADWACKbACDdAABUACFLAAAkACHVAAAyACJlAAC0AAGUAAGMACNLAAAkACPVAAAyACVRACSjAAA8ACUlAACeAAGUAAAsACgHACZjAADWACblAAC0ACfVACeLAABgAAAAAAC6ACkVACjLAABgAAAAACqRACnjAAA8ACplAACeAAC6AABIAC_DACuLAAAkACwVAAAyAC4RACzHAABSAC3bAC2dAABUAAGuAAGiAC-HAC9bAC8dAABUAACSAAGqAAAsADNHADCRAABSADGVADFLAABgAAAAADMjADLbADKdAABUAACSAAGmAAC-ADRVADQLAABgAAAAADXLADWbADVdAABUAAGsAAGiAAAAAEghAD7jADcHAADWADeRAAA8ADubADhdAABUADpDADoBADlLAABkADnVAAAoAAAsAACIADtVADsLAABgAAGwAADIAD6BAD1DADyLAABkAD0VAAAoAAAsAD5LAD4VAABgAAEUAACaAAB8AEfbAESlAD_dAABUAERBAECRAACeAEKDAEFLAABkAEHHAAC0AEJVAAAoAAAsAEMHAAC0AEQLAEPVAABgAADIAAGwAACUAEeBAEZLAEWDAABkAEYVAABgAAEwAEdVAEcDAAAoAAFCAAGUAACAAAGMAFMBAE1DAEkLAABkAEmVAAAoAEuRAEpHAABSAEtbAEsdAABUAAGuAAGiAE0HAEzbAEydAABUAACSAAGqAAAsAFBLAE4VAABgAFARAE7HAABSAE_bAE-dAABUAADIAAGiAAFKAFLHAFERAABSAFKVAFJbAFIdAABUAACSAACaAAFKAAG0AFcHAFbbAFQRAABSAFUVAFTdAABUAACSAFaDAFZjAFYdAABUAACSAACUAAFKAAB8AAGkAJHjAFgnAAFGAGofAFjlAADSAGTHAFmbAABwAF8BAFpFAAAuAFzLAFsDAABkAFuVAABgAFwRAABSAFyhAADWAAFKAF7DAF2hAADWAF4RAABSAF6VAAAoAAGyAAG-AGSFAGHDAGAVAAAyAGCRAABSAGEhAADWAGGLAAAkAAGyAGRLAGKVAABgAGMRAABSAGQXAGPdAABoAAAiAADQAAAAAAG8AGnhAGeBAGXbAABwAGZRAAA8AGdXAGcdAABoAAAiAAAwAGgbAABwAGmdAGjXAABoAGlRAAA8AAAwAAAiAAC0AHwFAHHHAGshAADWAGuRAABSAGwBAAAuAG2VAGzDAAAyAG1LAABgAAAAAHALAG5DAAAkAG_XAG-bAG9lAACuAAGgAAGmAADQAHGXAHFbAHElAACuAAGyAAGqAAAqAHZhAHKBAAAuAHMRAAA8AHSVAHPDAAAyAHRLAABgAAAAAHYXAHXDAHWLAAAkAAAsAABIAAAwAHvbAHeXAHdlAACuAAC0AHoVAHhDAAAyAHnRAHkBAAAuAHmLAABgAAAAAAAwAHuLAHrBAAAuAHtDAAAkAADQAAAqAAGiAJABAITDAH-hAH1HAADWAH3RAAA8AH9XAH6VAAAoAH8LAABkAAAsAAAwAIALAABkAICVAAAoAIMHAIFRAABSAILXAIKbAIJdAAA2AAHMAAGqAAAqAISXAIRbAIQdAAA2AAHaAAGiAAAqAI5LAIcHAIXhAADWAIZVAABgAIbRAABSAAFKAIybAInXAIgdAAA2AImhAIjRAAA8AIlVAABgAAEWAAHaAIxRAIqhAAA8AIsVAABgAIwdAIvlAACWAAC0AADIAAAwAI0VAABgAI4RAI3hAAA8AAGiAAEUAI_lAI-dAI9bAACWAACaAAACAACYAJGdAJFlAJEbAACWAAB8AAG8AAASAKBlAJSXAJLnAAC4AJNfAAC2AJRdAJQbAAA2AAGMAAG2AJ8hAJdRAJWfAADeAJYnAACqAJcdAJbbAADKAAGMAAG2AJ7HAJmbAJhfAABwAJjdAADaAJlnAABGAAG2AJ0BAJvLAJqDAABkAJsfAADcAJunAABGAAGMAJxnAABGAJzfAADcAAGMAJ2nAABGAJ6dAJ5fAADcAAGMAAAiAAAwAKARAJ_HAABSAACMAADYAACyAR6nAPXfANilAKHjAADOAKJXAAC2ALfNAKMJAAAgAKyLAKPVAAFyAKfFAKSDAACYAKYRAKVhAACqAKXHAAF8AACMAKaBAAAuAKeHAKdhAAC0AAC-AABIAKphAKiRAACqAKkHAAC0AKoBAKnDAABuAABMAAAGAKxBAKsDAABuAKwRAKvHAAF8AACMAAGaAAAGAK4RAK1hAACqAK3HAAF8AACMALMBAK7bAABwALFHAK-hAAC0ALAFAAAuALEDALDVAAAoAAGWAAAkALLVALIDAAAoALKFAAAuAAAkAAAsALeDALXHALQhAAC0ALSbAABwALWFALVVAAAyAAGWAAAGALZbAABwALdFALcVAAAyAAAsAAAGAAAAALhbAABwAMDhALkRAACqAMCHALnJAAFWAL1BALuDALrLAADkALtVAAAoAAAqALwFAAAuAL0LALzVAADiAADgAAAkAL9DAL8FAL5LAADsAL7VAAAyAAAqAAAGAMBLAMAVAADiAADQAAAAAAAwANDRAMiHAMHJAAAIAMVBAMODAMLLAAAmAMNVAAAoAAAqAMQFAAAuAMULAMTVAAAsAADgAAAkAMdDAMcFAMZLAAA4AMbVAAAyAAAqAAAGAMhLAMgVAAAsAADQAAAAAMyBAMxJAMmFAAAuAMsDAMpLAAAAAMrVAAAoAAAqAMwLAMvVAAAKAADgAAAkAACMAM8DAM7FAM6JAM3LAAB-AM5VAAAyAAAqAACMAAEiANCJANBLANAVAAAKAAFkAADoAACMANhJANUBANNVANIDAAAoANKFAAAuANMLAAAKAAAkANTLANQDAAAAANSFAAAuAADgAAAqANgFANbDANYLAAB-ANaVAAAyAAAqANfVANeLAAAKAAFaAAC-AAFYAADYANkbAABwAPUdAOZNANoJAAAaANqXAAAYANsjAAFGAN6VANvLAABOAN1FANyBAAAuAN0DAAAyAAAAAN5BAN4DAAAoAAAkAAAGAOMhAODBAN-FAAAuAOCDAOBLAAB4AAGUAAGYAOLDAOGHAAHaAOKLAOJFAAACAAAGAAGUAAC6AOYLAOTDAOQBAAB4AOSFAAACAAAGAOXFAOWBAAAuAAC6AAGYAAGUAObXAAAYAOdjAAFGAPTJAOyBAOhFAAAuAOtVAOoRAOlDAAAoAOnLAAAKAAAkAOqDAAAoAOsLAAAKAAAkAOxLAOwDAAAAAADgAAAqAPCRAO7LAO6FAO3DAAB-AO5VAAAKAAC6AACoAPBDAO-hAACqAPAHAAAIAAC0AAFcAPShAPLLAPKFAPHDAAB-APJVAAAKAAC6AACoAPRDAPQVAPPFAAAyAACoAAAqAAFcAACQAACyAPWjAAFGAACWARPNAQMJAPbdAAAcAPdlAAAgAPfXAAAWAP1FAPiBAAAuAPkjAAFGAPwDAPrRAPoLAAB-APqVAAAyAAEOAPtLAAB-APvVAAAyAAEOAP0LAPzVAAAKAAC6AAECAP3jAAFGAQLBAP-RAP7HAAAIAP9hAACqAADcAQEVAQBDAAAoAQDLAAAKAAAkAQKhAQJDAQILAAAAAAEOAADIAACQAACAAQOjAAFGAROlAQRXAAC4AQjhAQWdAQVbAAAeAAB6AQcFAQZRAACqAQbHAAC0AAByAQiBAQfRAACqAQhHAAC0AAByAAAGARNbAQmdAAAeAQ6VAQxFAQqDAAAyAQwHAQtLAAHGAQvBAAAuAAAAAACMAQ5HAQ0LAAHGAQ4BAQ3DAAAoAAAkAAAGAACMARMRARDFARCLAQ_DAAG-ARBBAAAuAAGcAAEOARLBARKDARJHARILAAAmAAEOAACMAADIAAAGAAGQAAB6AAGSAR5lARSXAAC4ARUjAADOAR4dARXbAAAeARpFARaBAAAuARiDARhJAReLAAB-ARgVAAAyAAAqAAB6ARoVARnJARmLAAAKAABmAAB6AAFgAR3JAR2BARxDARuLAAAAARwVAAAoAAAqAR1LAR0VAAAKAADgAAAkAAB8AAB6AAAEAABeAV8fATtlAR-XAAC2AS8NAS5JASahASDRAADeASTLASGVAAAKASODASJFAAB-ASLBAAAAASNjAACyAACUASQHAAC0ASSdAAAaAACKASVHAAC0ASXbAABwASZdAAAaAACKASuLASdVAAAKASnDASgFAAB-ASiBAAAAASkbAABwASmjAACyAACUASpdAAAaAStRASsHAAAIAABGAACSAS4HASxRAAAIASzbAABwAS1jAACyAS3dAAAaAACSAABGAS7jAADSAAA-AS-jAADSATsJATnHATSBATDFAAAuATJVATGLAAAKATIDAAAoAAAkATLRAAAIATNhAAFWATRLATQDAAAAAADgAAAqATaLATVVAAAKATZDATYFAAB-AACUAAFiATmDATdRAAAIATfhAAFWATldATkFATjVAAAyAAAqAACUAABYAAFeATrhATqRAADeAAAwAABGAAA-AV7NAUgdATxJAAAaAUPFAT0BAAAuAUILAT3DAAACAT5VAABOAUHjAUCHAT9RAABqAT_XAABoAUBhAAHoAACQAUGRAUFhAAA8AABGAABIAAA-AUKXAABoAUOVAUNDAAAyAAAAAAEmAUfBAUYDAUTLAAB4AUVVAAAoAUXXAABoAAEmAUaXAABoAUeVAUdLAABOAAAkAAEwAAAGAV4JAUjXAAAWAVNRAUmHAAAIAU8VAUpbAABwAUxBAUsDAAAoAUuFAAAuAUwLAAAKAAAkAU7FAU0LAAAKAU2DAAAyAU6hAU5jAAA8AACWAABGAAFSAVMhAU_jAAA8AVHBAVCFAAAuAVGDAVFLAAAAAAEmAAEwAVLDAVKbAABwAACWAAC6AABGAV3hAViVAVRbAABwAVbFAVULAAAKAVWBAAAuAVajAVZHAACMAACKAACWAVhBAVeLAAAKAVgDAAAoAAAkAAFSAVuFAVtLAVmDAAB-AVoBAAAuAVsjAVrHAACMAACKAAC6AAEmAV2DAV1HAVyjAACMAV0bAABwAACWAACKAAEwAACQAV6bAABwAAGeAACEAcGNAYnJAWAXAAAWAX4hAWjRAWEjAAA8AWUBAWHFAAAuAWNVAWKLAAAKAWMDAAAoAAAkAWPlAAHuAWTDAWSLAAAAAAEmAAEwAWWlAAHuAWiFAWdLAWaDAAB-AWcVAAAKAAC6AWhDAWgVAAAyAAEmAAECAACAAXPLAW2BAWnDAAAAAWpVAAAKAWxHAWsjAACMAWuFAAAuAWwlAAC0AAEwAW1dAW0FAAAuAABMAAByAXEjAW5HAACMAXDdAW8bAAAiAXCFAW_DAAB-AXBVAAAKAAGKAAB8AAByAXOFAXJdAXIbAAAiAAGMAXLDAAB-AXNVAAAKAAGOAACUAXlHAXSjAACMAXcBAXVFAAAuAXbDAXYVAAAoAXalAAC0AAEmAAAkAXkDAXjFAXgVAAAyAXilAAC0AAEmAACUAAFeAX3dAX2VAXtBAXqDAAAoAXsFAAAuAAAkAXvbAAAiAX1jAX0DAXzFAAAyAAB8AABmAAGMAAAsAAByAYmHAX7RAAAIAYPVAX-LAAAKAYEBAYBDAAAoAYDFAAAuAAAkAYIjAYHlAACyAACQAYObAYNDAYMFAAAyAACUAAFeAAGMAYlLAYaDAYTBAAAAAYVFAAB-AYZbAYYdAAAiAACSAAB8AYkFAYdBAAAuAYjjAYibAYhdAAAiAACSAAGmAAC-AAFKAABEAABGAcFjAaOhAaNbAZMXAYtHAAG4AYvRAAA8AY9BAY2DAYzLAABiAY1VAAAoAAAsAY4FAAAuAY8LAY7VAAAqAABMAAAkAZFLAZAVAAAqAZEDAZDFAAA0AAAGAABIAZLDAZKFAZJVAAAyAAAsAAAGAAAAAZudAZPRAAA8AZfLAZSHAABCAZYDAZVBAABKAZXFAABAAAAGAZaVAABQAZeFAZdBAAAuAABIAABMAZhHAABCAZtVAZoBAZlDAAAoAZnFAAAuAAAkAZsDAZrFAAAyAAAGAAAAAAAsAZwRAAA8AaMHAZ_LAZ4DAZ1BAADoAZ3FAADqAAAGAZ6VAADmAZ-FAZ9BAAAuAAGcAADIAaLVAaGBAaDDAAAoAaFFAAAuAAAkAaKDAaJFAAAyAAAGAAAAAAEOAAByAAB6AcEbAbBXAaoBAadDAaULAABiAaWVAAAoAaYlAACuAacHAabRAAAwAABEAABGAafFAAAuAanHAaiRAAAwAamVAalLAAAqAAAkAAFKAABGAbAHAa3LAasdAAA2Aa2FAavDAAA0AaxRAAAwAazVAAAqAa1lAACuAAG6AAAGAa5RAAAwAa_DAa-VAa9FAAAyAAAGAABEAAAAAABGAcDHAbgRAbFdAAA6AbTLAbMDAbJBAAAmAbLFAAA4AAAGAbOVAAAsAbSFAbRBAAAuAAGcAADIAbfVAbaBAbXDAAAoAbZFAAAuAAAkAbeDAbdFAAAyAAAGAAAAAAEOAbwVAbvdAboBAblDAAAoAbnlAACWAACQAbuFAbrDAAAyAbtLAABQAAAAAAAGAACSAcCLAb5DAb4dAb1BAABKAb3FAABAAAAGAACSAcBFAb8BAAAuAcAdAb_lAACWAACQAACSAAFKAABEAABGAAB6AAA-AegdAeflAdajAcLXAACuAdBFAckhAcPRAAA8AcjHAcaLAcTDAADqAcVVAADmAcXBAAAuAcZJAACMAADQAccBAAAuAceJAACMAciDAchVAAAyAAAqAAAAAAAwAdAHAczVAcoBAAAuAcqDAAAyAcwJActLAAAKAcvbAACWAABmAcybAACWAAB6Ac_LAc2BAAAuAc8DAc5JAAB-Ac7bAACWAAB6Ac-bAACWAAFgAAAqAABGAdDbAACWAdZJAdMVAdHLAAAKAdLDAdKBAAAoAAB8AAAkAdYDAdTHAdSLAdRBAAAAAAB8AAAqAdXLAdWBAAAAAAB8AAAqAADgAAB6AeeJAeNBAdeFAAAuAd2HAdrLAdiDAAAAAdkVAAAKAdqXAdnRAAAIAdpbAAA2AAGMAADgAdtRAAAIAd1DAdwVAAAoAd0XAdzbAAA2AAGMAAAqAAAkAeCDAeBbAd6VAAAoAd8LAAAAAeARAd_XAAA2AAAqAAAsAAGMAeMhAeHRAeGbAADKAAGMAeLVAeKLAAAKAAAkAABMAABGAedbAeQXAAA2AeYDAeXFAeULAAB-AeWVAAAyAAAqAACUAecLAebVAAAKAAFiAAFeAAGMAAA-AABeAAAEA1nXAm2NAelPAACGAhdfAeolAAC2AeqdAABoAfibAetJAADwAfVBAe8jAe1DAeyLAAFwAe0VAAEqAAAKAe3FAAB8Ae7VAe6LAAAqAAAkAAAMAfOVAe_DAAEqAfHHAfCRAAAwAfEFAAB8AfGLAAAqAAAkAfNhAfMRAfLnAACqAAA-AAAIAACMAfULAfRDAAFwAfTFAAB8AAAMAAAKAfhFAfcLAfZDAAA0AfbVAAAqAAAoAfgVAffDAAAyAAAAAAAKAAAGAgsRAgNFAfmHAAAwAgMjAf5hAfqBAACsAfyDAftLAAA0AfvJAADYAfxVAAAyAAAKAf0JAADYAf4LAf3VAAAqAAAoAAAAAgDLAf8DAAA0AgCnAf_BAACUAgBVAAAqAAAoAABGAgLVAgIBAgHnAACUAABGAgKDAAAyAAD2AAD4AACWAgjnAgQhAACqAgSHAAAwAgiBAgbVAgajAgXDAAFsAgZLAAAqAAAkAACWAghDAggLAgfjAAFuAACWAAD4AAD0AADyAgrjAgqJAgnhAADYAgpHAAAwAABGAAGeAACWAg2HAg1hAgwnAAFmAg0jAgzJAACMAAGeAACWAADKAhcnAhJVAhCBAhBjAg8DAAFsAg-FAACUAhALAAAqAAAkAACWAhIFAhFDAAAyAhHLAAAqAAAmAAD-AhbhAhaJAhTBAhOFAAD8AhSDAhRLAAAAAAAsAABMAhZDAhYFAhXLAAA0AAAsAAD-AAAoAAAIAADKAAD6AjHnAiIhAhhRAACqAhjHAAFmAiHJAhyBAhnFAAD8AhtVAhqDAADQAhsLAAAqAAAkAhxDAhwLAAAAAAAsAABMAh6LAh1VAAAqAh5FAh4DAAA0AAAoAAD-AiGDAiFbAh-dAAAYAiAlAAC4AiEFAiDVAAAyAAAsAAD-AAH4AAAmAAAIAiKlAAC4AjCJAijBAiOdAAAYAiQFAAD8AiaDAiTVAADQAiVLAAAAAiZHAiYRAAAwAAEEAADcAiiHAidRAAAwAihVAigLAAAqAAAkAAEMAADcAi1LAiwFAindAAAYAivHAiqRAAAwAisDAAA0AiuVAAAqAAAoAADcAi0HAizRAAAwAAEGAADcAjBHAi4RAAAwAjADAi7dAAAYAi_FAi-VAAAyAAEEAAEGAAEAAADcAjGRAjFHAAAwAADcAAFoAl7jAkSJAjthAjMRAADYAjOHAACMAjsbAjdBAjSFAAD8AjYDAjVLAAAAAjXVAADQAAAsAjcLAjbVAAAqAABMAAAkAjlLAjgVAAAqAjkDAjjFAAA0AAD-AAAoAjrDAjqFAjpVAAAyAAAsAAD-AAAmAAH4AkRHAjwRAAAwAkABAj5VAj0DAADQAj2FAAD8Aj4LAAAqAAAkAj_LAj8DAAAAAj-FAAD8AAFKAABEAkQbAkDlAACyAkPFAkKLAkHDAAA0AkJVAAAqAAAoAkOVAkNDAAAyAAEAAABEAAEGAAHOAABGAl6bAlThAk0RAkjBAkYFAACsAkeVAkbDAAC-AkdLAAAqAAAkAkiDAkhLAAFaAAAKAAAMAkrLAkmVAAAqAkqDAkpFAAA0AAAGAAAoAkzDAkuHAAAwAkyFAkxVAAAyAAAKAAAGAAAAAlSHAlDBAk8DAk5LAADoAk7VAAFkAAAKAk-FAAFqAlCLAlBVAAAqAAAMAAAkAlLLAlGVAAAqAlKDAlJFAAA0AAAGAAAoAlRDAlQFAlPVAAAyAAAKAAAGAAAAAAAIAl5HAlWRAAAwAloVAlhBAlglAlbDAAC6AldFAACiAlfLAAAqAAAkAAFoAlnFAlkDAAAyAlmLAAAqAAAAAAAGAl4LAlxFAlwlAltBAACiAlvDAAA0AAAoAAFoAl3BAl2DAl1lAAFcAAFoAAAMAAAGAAAKAABGAAB6Am1JAmaFAmTLAmKRAmBHAAAwAmJhAmEBAAD8AmGDAAA0AmIVAAAqAAAoAABGAmSbAmNBAAD8AmPDAAA0AmRVAAAqAAAoAAGMAmZVAmWBAAD8AmYDAAAyAAFeAAH0Am0BAmvVAmmHAmfRAAAwAmlbAmiDAADQAmkLAAAqAAAkAAGMAmubAmpDAADQAmthAmsLAAAqAAAkAABGAAGMAmzDAmyLAAAAAAH0AAHUAACUAAA-AtolAqxdAm6fAABoAm8nAAAYAoobAm_jAACWAnvPAnYFAnHHAnERAABSAnGhAAHyAAA8AnJJAAHQAnRVAnMDAAAyAnQRAnPhAACQAACMAAAIAnXLAnWRAnVhAACQAACMAAAIAAAKAnohAnbHAAHyAnjVAniBAnfJAAHQAnhRAACQAAAIAACUAnlJAAHQAnnRAACQAAAIAnuRAnrHAABSAntJAAHQAACMAAA8AoPFAoOJAnzBAACkAn_RAn6DAn3HAABsAn5hAACQAABGAn8HAABsAn-hAACQAABGAoFDAoCLAAH2AoEVAAAyAAH0AoNLAoMhAoLHAoKVAAEcAAAoAAH6AAA8AAFeAAA-AonBAogVAobHAoUDAAGoAoaLAoXRAAAsAoZhAAEcAAA8AAAkAofhAoeRAACQAAH6AABGAomDAolLAokJAAAAAAA-AAH0AAHUAACUAp0PApLhApKjAotHAAHyAovRAACQAo9VAoyLAABgAo4DAo1BAAC6Ao3FAAAyAAB8Ao8BAo7FAACiAAHmAAAmApFDApELApBBAAC8ApDFAAAkAAB8AAAsApJBApIFAACiAADGAAAoAAGMApzRApOHAABSApiLApZFApYJApTBAAAGApVVAABgApXDAAAkAAAoAAGiAphBApgjApdDAAC8ApfVAABgAADGAAGMAAB8ApyjAprBApmFAACiApqDAppVAAC6AAHeAAG0ApxDApwFApvVAAAyAAHeAAB8AAHgAAGMAAHOAqwjAqvJAqMhAp9BAp6RAACQAp8HAACMAAH4AqFVAqALAAGUAqEDAqDFAAAyAAB8AABmAqLDAqIRAACQAqKHAACMAAH4AAAoAqeVAqVBAqQDAAC6AqSFAACiAqULAAGUAAAkAqdFAqcHAqZLAAGUAqbDAAAyAABmAABGAAB8AquRAqtLAqmBAqjFAACiAqlDAAAAAADGAqsDAqrFAqqHAAA4AABGAAB8AAAoAAEQAAHOAAB6AAGMAqznAAC4AtnPAsGhAq3fAAC2ArfFArKjAq7BAACiAq9HAAHyAq_RAACQArFVArCDAAAyArELAABgAAAmArJDArILAAAkAAAsAAAoArWVArNHAAHyArVJArQBAAAGArSDAAAyArULAABgAAHWAAG2AreLArdJAraBAAAGArcDAAAkAAAoAAG2AAHSAr9BArqVArjLAABgArpDArmjAAC6AroJAAE0AAG2AAACAr2DArxLArujAAC8ArwJAAAAAAG2ArzHAAHyAr1RAACQAAAsAr8JAr5HAAHyAr7RAACQAAEWAAAUAsFJAsEbAsBHAAHyAsDRAACQAAHiAAB8AAASAs-JAshBAsKfAAC2AsSVAsNDAAE0AsPFAAAGAsRLAABgAAACAscLAsVFAAAGAsXDAAAAAsbRAsaHAABSAAHaAAFKAsgHAsfRAABSAAHMAAHaAsjfAAC2As3FAsqLAsnVAABgAspDAAAkAAAoAsyVAstDAAAyAsxHAswRAABSAAHkAAHaAs2RAs1HAABSAAHaAAHMAs9bAs8RAs7HAABSAAHaAAFAAAB8AtmHAtTLAtKFAtDDAAAkAtJjAtGBAACiAtIVAABgAAAoAAG2AtSBAtNVAABgAtRDAtQjAAC8AAG2AAAUAAASAtlVAtgBAtfjAtYDAAC6AtaFAACiAtebAtdfAAC2AAACAAAiAAG2AtkFAtjDAAAyAAAAAAASAAAKAAHaAABYAwOdAwLPAvYJAttnAAAYAtvfAABoAufFAtyBAAAGAuMDAt1LAAAkAt_RAt4HAABSAt-hAt7jAAHcAt9bAAHQAAGMAAC0AuJhAuCbAAHQAuEVAAAyAuIHAuHjAACMAAGMAAAsAuLVAAAyAAGyAuObAAHQAuahAuZjAuSRAAHcAuUHAACMAuYLAuXVAABgAAAoAAAmAAGMAueRAudHAABSAAC0AAHOAvBDAu2BAujVAAE0AuvhAusjAunHAACMAupRAAHcAurLAAAAAAAsAuubAAHQAAGMAu1HAuyRAABSAu0bAAHQAAHOAAC0AvAjAu7hAu6bAAHQAAB8Au_RAu-HAABSAAC0AAEGAACAAvTjAvKhAvFbAAHQAvJLAvIVAABgAADGAACYAvSLAvPRAvOHAABSAAC0AvRVAABgAAEMAACYAvXVAvWLAABgAACYAADuAvmRAvbHAABSAvlhAvenAAAYAvkjAvhfAABoAvjbAADEAACgAACyAAC0AwKhAv_VAvqfAABoAvsnAAAYAv2FAv1bAvwDAAAyAvyBAACkAv0LAABgAAAAAACgAv-BAv5LAABgAv9DAv8bAAGoAACgAACYAAG8AwJHAwCnAAAYAwIjAwFbAAHwAwHfAABoAACgAACyAAAIAAHuAwNfAABoAABeAziPAyhJAxshAxBjAwURAAHcAwWHAACMAwuLAwjBAwaDAAAAAwcFAAAGAwibAwffAAB6AwhVAABgAAEWAAA6AwtbAwmfAAB6AwsFAwpDAAAkAwrVAABgAAAoAAHiAAA6AxAbAwxfAAB6Aw5FAw0BAAAGAw4DAw3VAAAyAAAsAAAmAw_DAw-BAw9VAAE0AAAsAAHiAAACAAA6AxrbAxWFAxFBAAAGAxRDAxILAAAkAxKVAAAyAxQnAxNHAABGAxPRAACqAAAsAAHSAxVLAxUVAABgAAAoAAFcAxYfAAB6AxmDAxlBAxcVAAE0AxeLAAAAAxknAxhHAABGAxjRAACqAAAsAAHSAACAAxqLAxpVAABgAAEKAAACAACWAygHAxvRAABSAyJVAx8BAxzDAAE0Ax7bAx2FAAAGAx4LAABgAx6fAAB6AAACAADKAyIbAx_LAABgAyHjAyCnAAA-AyGFAyFDAAAyAAHkAAFAAAA8AADKAyfLAyUDAyTbAyOBAAAAAyQFAAAkAySfAAB6AAEGAADKAyejAyZFAyYBAAAGAAAoAydfAycnAAA-AAFKAAEMAAA8AAGyAAC0AzhjAzgbAzbhAzIBAy1RAysDAypVAAC-AyrLAADCAAAKAyuFAACsAywnAACqAy0LAyzVAABgAAAUAAG-AzHHAy8DAy5LAADoAy7VAAGIAAAKAy-FAAEiAzELAzBnAABGAzDVAABgAAAUAzGfAAHqAAACAAAIAzOnAzLRAACqAzNHAABGAAAIAzaFAzVDAzSLAAAkAzUVAAAyAAAKAzZLAzYVAABgAAAoAAAAAAASAzfRAzeHAABSAAC0AAHuAAAiAACyA1mnA1lfA0abAznjAAGMA0ZJA0CBAz9hAzsFAAB8AzuRAACqAz2DAzxLAAAAAzzHAAGiAz1VAAEqAAAsAz4HAAGiAz8LAz7VAAEYAABMAAAkA0BHA0ARAAB0AAA8AAC0A0UhA0FRAACqA0TFA0ODA0JLAACaA0LHAAGiA0NVAAAyAAAsA0SLA0RVAAEYAAAoAAFcAACoA0YHA0XRAAB0AAA8AAC0AACyA1EhA1DJA0wBA0hFA0gjAACUAACWA0pDA0ojA0lRAACqA0nHAACMAAA6AACWA0rRAACqA0vHA0ujAACMAACWAAA6A1CFA05DA00RAACqA04HA03jAACMAACWAAA6A1BLA08RAACqA1AHA0_jAACMAACWAAA6AABKAABaAAAiA1kHA1jJA1iRA1VBA1KFAABWA1QDA1NVAABIA1PLAAAAAABQA1ULA1TVAAAsAABcAAAkA1hFA1cDA1ZLAAA4A1bVAAAyAABQA1gLA1fVAAAsAAAoAABKAABaAADKAAAiAAC0AAAEAABYBKbNBBUlA5BPA1sfAABeA1unAACEA3eRA2hFA1yhAACeA10HAABSA2QJA13BAAAGA2DVA16DAAAyA2AbA19jAACyA1_LAABgAADoA2CLAABgAAHgA2LbA2GjAACyA2KDA2JLAAAkAADmAAAoA2PLA2ODAAAkAAAoAAHeA2gbA2fjA2UBAACoA2aVA2XDAAAyA2ZLAABgAAAAA2eDA2dLAAAkAAAKAAAoAACMAAGiA3VBA22VA2lhAACeA2nHAABSA2tJA2qDAAE0A2sLAABgAAG0A21bA20jA2xDAAHsA2zLAABgAAG0AACMAAGiA24hAACeA3MbA3DjA28dAACWA3CDA2_LAAFcA3BHAABSAAGuAADIA3FHAABSA3LLA3KDA3JJAAAAAACMAAHUAADmA3UDA3PHAABSA3TLA3SJAAAAAAGiAAHeAADGA3dbA3cjA3ZhAACeA3bdAACWAAESAACUAAB8A4kbA4LBA3yjA3jJAACyA3ldAACWA3tVA3oDAAHsA3sHA3rhAAC0AACSAAAIA3xHA3whAAC0AACSAAAIA4KhA4HJA32FAAAGA3-DA35LAAAAA37HAAC0A39VAAE0AAAsA4GVA4BHAAC0A4DLAABgA4FdAAAiAAGwAAHUA4JHAAC0AAAIAAA8A4fhA4OHAAC0A4eJA4RdAAAiA4dFA4YDA4VLAAAkA4XVAAAyAAAsA4cVA4bLAABgAAAmAAAoAAESAAAIA4jjA4idAACWAACSAAA8A5AhA4vFA4ujA4pBAACoA4rHAAC0A4tJAACyAAAIAAGMA4_BA44DA43jA40HAAC0A42JAACyAAAIAAGMA46HAAC0A4-VA49LAABgAAHmAADGAAB8AAHOA9BJA6gfA5tLA5GVAAFyA5YFA5JDAACYA5XBA5MbAAB8A5UhA5PHAAC0A5RRAADeA5TdAADUAAA2A5WdAADUAAA2AAAoA5ajAACyA5kRA5dHAAF8A5fhAADeA5jBA5iDAAAAAAEsAAEiA5shA5nHAAC0A5rBA5qDAAAAAABMAAD-AAA8A51HA5whAAC0A5yRAAF8A50jAACyAAA8A53jAACyA6NRA56hAADeA6MnA6DBA5-FAAG8A6CDA6BVAAHIAADmAAAkA6LDA6GbAACgA6KFA6JVAAAyAADmAAEiAADoAABGA6fnA6WBA6RFAAG8A6VVA6UDAAHIAAAkAAAsA6eDA6ZbAACgA6dFA6cVAAAyAAAsAAD-AAAmAAH6A7qdA7lnA68BA6lFAAASA6njAACyA6tVA6qLAAHEA6sDAAHIAAAkA6vbAAAiA63HA6yhAAC0A62DA61LAAAAAAEQAADGA67DA66LAAAAAAEQAADGA6-jAACyA7ShA7LLA7CVAAHEA7EHAAC0A7KDA7HFAAG-A7JRAACqAAD-AAAoA7NHAAC0A7PRAACqA7RbAAAiAAH4A7UbAAAiA7kHA7dVA7YLAAHEA7cDA7bFAAAyAAB8AABmA7jDA7iFA7hLAAG-AAEQAAB8AAAoAAHqA7njAACyA7pbAAAiAAGMA8gBA8XRA8IVA71hA7wDAAGgA7yFAAHCA70LAAGyAAAkA77DA74nAAHIA76HAABIAABGA8BFA7-nAAG8A8AHAABWAABGA8HLA8EHAAAsA8GnAAHGAABGAAAkA8SFA8LhAAHCA8RLA8OnAAG8A8QHAABWAABGAAEOA8WLA8VDAAAAAADIAAEOA8fHA8ahAAC0A8enA8djAACyAAA8AACSAAByA9AFA87LA80RA8rDA8mhAAHAA8oHAAA4A8qnAAG-AABGA8zVA8uhAAGyA8wHAAAsA8ynAAHGAABGAAAoA86HA83hAAC0A85jAACyAAA8AAByA8_VA8-DAAAyAAB2AAEOAAESA_1dA-mLA9TVA9GfAABOA9InAAHEA9OHA9NbA9MjAACWAAA-AAB6A9SjA9RbAACWAAB6AAA-A-BHA9uDA9XhAAC0A9jFA9afAAACA9ibA9dBAABKA9fjAACWA9hRAAA4AAA8AAB6A9tBA9mjAAFcA9sRA9pfAABqA9rbAABKAAB6AAA8AAAGA9whAAC0A-AFA9_BA94bA91jAACWA93RAAF0AAA8A9-fA97RAABqA99jAACAAAA8AAB6AAAoAAAMA-ZFA-QjA-JDA-GfAAACA-IbAACWAAB6A-PBA-MbAACWA-OfAACAAAB6AAAoA-YRA-XhA-UDAAHAA-WnAACqAAA-AACMAAAIA-lRA-gjA-fBA-eDAAFcAAAMAAAGA-khA-jnAACqAAA-AACMAAAIA_IHA-phAAC0A_HVA_CBA-1fA-uRAABqA-0jA-xDAAE2A-zFAACAAAAkAAA8A_BbA-4jAACWA-8DA-7RAAGAAAA8A_AFA-_RAAF0AAA8AAAkAAB6A_GFA_FDAAAyAAAAAAAGAAAKA_0RA_fhA_eVA_VDA_OFAAAyA_UBA_RjAAC-A_TnAACqAAA-AAAGA_dBA_cFA_ZjAACsA_bnAACqAAA-AAAkAAAAAAAKA_zjA_ibAACWA_yfA_rFA_mBAACAA_qDA_pVAAAyAAAKAAAAA_xDA_wBA_vVAAE2AAAKAAAGAAAkAAB6AACMAAAIBBTfBBSnBAlRA_6hAACqBAQLA_9VAAFyBAHFBAADAACYBAGBBADjAACABAFHAAF8AACMAAAoBAPBBAODBALHAAF8BANjAAFcAACMAAAMAAAGBAcBBAZjBAUFAACABAYDBAXVAAE2AAAKAAAkBAbHAAF8AACMBAkDBAfHAAF8BAjjBAibAAGMAAA2AACMAAAABBRHBA8LBApVAAFyBAzDBAsFAACYBAuhAAC0BAyjBAxBAAFcAAAGAAA8BA7BBA6FBA3jAACABA5bAAB8AAA2AAAMAAAoBBQVBBLBBBEjBBBDAAE2BBDFAACAAAAkBBKbBBHDAAEqBBJFAAB8AAAkAAA2BBPDBBOFAAAyAAAGAAAAAAAKAAAIAAAQAAAOBF2dBCRPBBYnAABYBBafAAAEBBuFBBtbBBeBAABaBBmDBBhLAAAkBBjVAAAyBBlJAAAiAAAKBBsVBBpLAABgBBrJAAAiAAAAAAAoAACmBCQjBCHhBCGbBBzJAAAiBB7LBB2VAABgBB6BBB5DAABKAAEwAAEkBCFDBB-HAABCBCERBCDBBCCVAAC-AAAKAAEkAAAIAACcAACmBCPRBCKHAABSBCOJBCNbAAAiAACmAACwAACQAACuBF1jBEihBCxnBCWJAAG2BCsBBClbBCaFAACUBCgDBCdVAAE6BCfLAABKAAAKBCkLBCjVAAHEAAAMAAAkBCrfBCoRAACqBCqHAAHaAAAIAAB6BCuRAACqBCwHAAHaAAAIBDnbBDUBBDBLBC2DAABKBC4JAAAiBC-RBC7FAACsBC9VAAF4AAAMBDAHAABCAAAIBDDHAABCBDTVBDMDBDHfAAEqBDJRAAC-BDLJAAAiAAAIBDSFBDPJAAAiBDRRAACsAAAIAAAkAAEmBDWJAAAiBDmFBDhLBDeRBDbDAAGCBDdVAAF4AAAoBDgHAABCAAAIBDlDBDkVAAAyAAAKAAAAAAAGBEhfBEIFBD9BBDsHAAF2BD0LBDvDAAACBDxJAADUBDzRAACsAAAIBD8VBD3DAAAyBD5JAADUBD7RAACsAAAIAAEmBEDLBEADAAACBECVAABOAAAoBEHDBEGVAAAyAAEmAAEeBEgBBEVVBESDBENHAAGGBEPJAAEoBERRAAC-AAAIBEULAABOAAAkBEfDBEeLBEZHAADoBEbJAAAABEdRAAF6AAAIAAEmAAEwAAEkAACmBFMfBFHnBEmJAAG2BE4BBEvVBEqDAAFsBEsLAABOBEuFAACUAAAkBExFAACUBE3HBE2DBE1LAAHWAAAKAAAMAACwBFGHBFBLBE8VAABOBFADBE_FAAACAAAGAAAoBFFDBFERAABqAACQAAAAAACwBFLHBFKRAABqAACQAABGBF0HBFzbBFyRBFhBBFSFAAF0BFaDBFVVAAGABFXLAABKBFZJAAAiAAAKBFcJAAAiBFgLBFfVAAAsAAAMAAAkBFjJAAAiBFrLBFqFBFnVAAAsBFpDAAA4AAAoAAAGBFxDBFwFBFvVAAAyAAAKAAAGAAAAAACQAACmAADcAACuBKabBIRPBIQjBHnhBGiJBF9RAAHcBGRBBGAFAAAGBGCfAAB6BGKDBGFHAACMBGHLAAAABGJVAAE0AAAsBGMHAACMBGQVBGPLAABgAAGwAADIBGTfAAB6BGhFBGWHAACMBGcDBGZLAAAkBGbVAAAyAAAsBGgLBGfVAABgAAAoAAAmAAESBHEBBGzRBGqDBGnVAAC-BGpLAADCAAAKBGsFAACsBGufAADABGyVBGxLAABgAACcAADIBHDHBG6DBG3LAADoBG5VAAGIAAAKBG8FAAEiBG-fAAHqBHCVBHBLAABgAACcAADIAAAIBHWRBHHnAACqBHVFBHQDBHLHAABSBHNLAAAkBHPVAAAyAAAKBHULBHTVAABgAAAoAAAAAAEkBHmHBHZfAAHqBHlFBHgDBHdLAAAkBHfVAAAyAAAKBHkLBHjVAABgAAAoAAAAAAESAAAIBIPRBHqHAABSBIOJBH7BBHuFAAAGBH0DBHxLAAAABHzVAAE0AAEcBH2fAAB6BH6LBH5VAABgAADIAADsBIFLBH-fAAB6BIEFBIBDAAAkBIDVAABgAAAoAAESBIHnAAA-BINVBIMFBILDAAAyAAEaAAEkAAEcAACwAACQAACuBJNfBIWnBIVjAAGMAACuBI8VBI7JBIoRBIhBBIcDAAEqBIeFAAB8BIgLAAEYAAAkBIjLAAEYBInDBImFAAAyAAEkAAEeBI6hBIzBBIsDAAEqBIuFAAB8BIyHBIxLAAEYAAAkAACKBI5FBI2DAAAyBI4LAAEYAAEeAAEkAACQAAAQBJMjBJFhBJEJBJBRAADABJDHAACMAACKAAAQBJLHBJKRBJJJAAB0AAAQAACQAABGAACuBKZJBJ4hBJ3jBJiBBJfRBJUFAACsBJaVBJXDAAC-BJZLAAGWAAAkBJeDBJdLAAAAAAEOAADIBJhHAACMAAByBJ2FBJtDBJqRBJnLAAHKBJpVAAAyAAEOBJsHAACMAAByBJ1LBJwHAACMBJ0RBJzVAAGWAAAoAAByAAB2AAESAACuBKYRBKXHBKKVBKDBBJ-DAABIBKAFAABWBKCLAAAsAAAkBKJFBKGDAAAyBKILAAAsAAB2AAESBKWLBKRFBKOBAABWBKQDAAA4AAAoBKVDBKUBAAAAAAESAADIAAEOAADcAACQAAAOAAA2BR7JBN2PBL5hBKkjBKhRAAHcBKjHAACMAAAwBLIVBKnLAABgBKzBBKqFAAAGBKsDAAE0BKynBKvHAABGBKxRAACqAAAwAAHYBLHDBK2FAAAyBK-fBK9nBK6HAABGBK8RAACqAAAwAACUBLGnBLFbBLCHAABGBLERAACqAAAwAAB8AACUAABiBLkDBLjLBLMFAAAkBLYbBLPfAAB6BLRBAAAABLXnBLUHAABGBLWRAACqAAAwAACUBLaBAAAABLifBLhlBLeHAADcBLgRAADeAAAwAACuAAB8AAAqBL4BBLnFAAAGBL3nBLufBLrHAABGBLtRAACqAAAwBL2dBL1lBLyHAABGBL0RAACqAAAwAACuAADIAAHUAAAoBNDLBMuRBL9HAABSBMtjBMWBBMBDAAAABMDFAAAGBMPbBMGfAAB6BMInAAA-BMKVAABgBMOdBMNlAACWAAC0AADIBMVlBMSVAABgBMUfAAGSAADGAAC0BMgbBMZfAAB6BMbnAAA-BMfdBMelAACWAAC0AAHaBMslBMjVAABgBMrDBMmFAAAkBMqdBMpfAAGSAAB8AAA2AAAoAAC0AAG4BNCjBMxnAAA-BNBlBM0fAAGSBNAdBM9BBM4DAAAABM6FAAAGBM8VAABgAAFKBM_bAACWAAHOAACSAACQAAA8BNTHBNGRAABSBNSjBNJnAAA-BNRlBNQdBNNfAAGSBNPbAACWAAHOAACSAACQAAA8BN1VBN0jBNjBBNYnAAA-BNilBNbfAAGSBNhdBNeDAAE0BNgFAAAGAAG0AAHaAAC0BNzDBNylBNrbBNonAAA-BNqdAACWAAHaBNxdBNuFAAAyBNwfAAGSAAB8AAA2AAC0AABiAAG4AAAqBRWfBQdnBPYBBORbBN8FAAB8BOCVBN_DAAEqBOBLAAEYAAAkBOKHBOFhAAGiBOJLBOIDAAAAAADgAAAqBOQRBONhAACqBOPjAAGMAAG4AAAwBOvhBOYFBOVHAAGkBOXRAACqAAAwBOaRAACqBOuHBOlDBOejAACMBOklBOhLAAAABOjVAAE4AAAqAACuBOtVBOojAACMBOslBOrLAADiAAAkAACuAADgAAAwBPFjBO-VBOzDAAFsBO1FAACUBO9LBO4lAAFMBO8RBO7HAAAsAAC0AACQAAAkBPELBPBFAACUBPDDAAAAAADgAAAqBPXHBPWRBPPVBPKDAABIBPMFAABWBPOLAAAsAAAkBPVLBPSDAAAABPUFAABWAADgAAAqAAA8AAG4BPwhBPbRAACqBPvHBPebAAGiBPmDBPlFBPiLAAG0BPkVAAAyAAAqAAEyBPuVBPtLBPqjAACMBPslAADiAACuAABiAAAoAAAwBQKjBPzbAAGMBQJFBQELBP7lBP4DAAFCBP6VAAFMAAAoBQDRBQCHBP_DAAA4BQBVAAAsAAAoAAC0AACQBQIVBQHDAAAyAABiAAAqAAEyBQcHBQbRBQWDBQVFBQQbAAB0BQSLAAA4BQUVAAAyAAAqAAEyBQaVBQZLAAAsAABiAAAoAAA8AAG4BRVjBRUlBQ5FBQwLBQjDAAFCBQpHBQmBAACABQoVAAFMAAAoBQvdBQsBAACABQuVAAFMAAAoAABYBQyBAACABQ4dBQ3VBQ2DAAAyAABiAAAqAABYBRTdBRCVBQ9LAAFMBRBBBRADAAE2AAAkAAEyBRSDBRLRBRGhAADeBRKBBRJLAAAAAAAqAAEyBRRHBRQBBRPLAAAAAAAqAAEyAAAwAADgAABYAACEAAE8BR6lBR5dBR4bBRbjAACWBR3nBRqBBRfFAAFSBRlVBRiDAAE6BRkLAAFUAAAkBRpDBRoLAAAAAAAqAADgBR2FBRxDBRuLAAFEBRwVAAAyAAAqBR1LBR0VAAFUAAAoAABiAAEyAAE8AAE-AAAEAABeAAAWCFYTBuTXBZgNBSBJAAAWBWHPBSofBSFlAABeBSHdAAAEBSJbAAE-BSnjBSMnAAE8BSaBBSPFAAEyBSVDBSSLAABiBSUVAAAoAAFUBSZLBSYVAAAqAAAyAAFEBSmFBShVBSeDAADgBSgLAAAqAAAABSlDBSkLAAAkAAFUAAE6AAFSAACWBTinBSrjAAE8BStlAACEBTJFBSwdAABYBTCVBSzDAADgBS7RBS2HAAAwBS4BAAEyBS6LAAAqAAAABTBhBS-BAAEyBTALAAAqAAAAAADeBTILBTFBAAEyBTHDAAAkAAE2AAFMBTTLBTSBBTNdAABYBTPVAAAqBTRDAABiAAAyAACABThDBTcHBTXdAABYBTbBBTaVAAAoAAFMAACABTgBBTfVAAAoAAFMAACAAAFCBUoBBURhBT4jBTnHAAG4BTpRAAA8BTvDBTsVAAAoBTuLAABiAAAsBTxFAAEyBT3bBT2LBT1VAAAqAAAyAAA4AAB0BUQbBT7FAAEyBUBLBT-VAAAqBUADAABiAAAyBULlBUERAACQBUGHAAC0BUKDBUJVAAAoAAAsAAA4BUPDBUOVAAAoAAFMAAFCAAGMBUnRBUUHAAAwBUmbBUfDBUYVAAAoBUaLAABiBUejBUdlAACuAADiAACMBUhFAAEyBUlLBUkVAAAqAAAyAAG0AAGiAACqBVwbBVThBU-jBUtHAAG4BUvRAAA8BU3VBUyLAAAqBU2DBU1FAADgAABWAAAABU9DBU8FBU7LAAAkAAAsAABWAABIBVGVBVBLAAAqBVFFBVEDAADgAAAAAACUBVSDBVRFBVKLAAAkBVQlBVNRAACQBVPHAAC0AAAsAAFMAACUAAFsBVrFBVqRBVXHAAAwBVhDBVaVAADgBVgjBVdlAACuBVfLAAAkAADiAACMBVpjBVklAACuBVoLBVnVAAAqAAE4AAAAAACMAACqBVvHBVuRAAAwAACqAAGkBWGFBWBVBV6HBV1RAAAwBV5hBV4jAAG4AAGMAACqBWAhBV9LAAAqBV_DAADgAAAAAAGiBWFDBWELAAAkAAEYAAEqAAB8BYFhBW8LBWtHBWMVAAAqBWOjAAG4BWgBBWRDAABiBWTlAAC0BWbbBWWdAAA2BWaFBWZfAAB8AAGSAAAyBWfnBWedAAHaAACWAAA-BWsnBWjlAAC0BWrfBWmdAAHaBWqDBWpFAAG0AAAGAAE0AAGSAAA-BW7RBWwjAAA8BW6nBWzlAACQBW1dAACSBW5fBW4bAAHOAACWAAGSAAA-AABSBXSRBW_jAAA8BXRnBXClAACQBXQfBXFdAACSBXJBBXIbAAHOAACWBXPDBXOFBXNVAAFKAABgAAAGAAAAAAGSAAA-BYEHBXVjAAG4BXtBBXkbBXZlAAC0BXjVBXcDAAAoBXiFBXfdAAA2BXhfAAB8AAGSAAAkAABgBXsfBXrnBXodAAHaBXqlAAC0AACWAAA-AAB6BYDDBYCFBX3bBXylAAC0BX2VBX1fAADGAAGSAABgBYBfBYAnBX_VBX8dAADIBX-lAAC0AACWAABgAAA-AAB6AAAGAAAAAABSBZbjBY4VBYdDBYKBAAAoBYcFBYNnAAHUBYXfBYQdAADIBYSlAACuBYWHBYVRAAAwAACqAABGBYbHBYaRAAAwAACqAABGAAAGBYfLAAAqBY3FBYsbBYrBBYkfAAB8BYmlAACuBYqHBYpRAAAwAADeAADcAAAABY2fBY1BBYwnAACUBY0HBYzRAAAwAACqAABGAAAAAAB6AAAkBZaLBZPBBY8DAABiBZOFBZHfBZAnAACUBZCbAAB8BZGHBZFRAAAwAACqAABGBZJnAACUBZNHBZMRAAAwAACqAABGAAAyBZZFBZYDBZTnAAHYBZXHBZWRAAAwAACqAABGAAE0AAAGAABgBZfRBZeHAAAwAACMAAHcBiolBeHdBZkbAAA2BbuPBazfBZoJAAAOBaKhBZrRAACQBZtHAADcBZ7VBZwLAAEOBZ2FBZzDAADIBZ1BAAESAAAABZ6BBZ5DAAAoAAA4AABWBaDBBZ-FAAESBaCDBaBLAAB2AAAsAAAyBaJDBaIFBaHLAAAkAAAsAABWAABIBaMjAACuBaiBBaPFAAESBaZDBaSLAAB2BaYHBaVRAAByBaXVAAAoAAGWAACMBadRBacHAAByAACMBahLBagVAAEOAAAyAAHKBamRBalHAAByAACMBayFBatVBaqDAADIBasLAAEOAAAABaxDBawLAAAkAAGWAAC-AACsBbrnBbGVBa3jAACuBa_hBa6HAABGBa8RAACQBa-JAAAQAAB0BbBJAAAQBbFRBbEHAACKAACMAADABbIJAAAQBbcRBbLhAACQBbTBBbOFAAEkBbSDBbRLAAEeAAEYAAAyBbbDBbaFBbXHAACKBbZLAAAkAAEYAAB8AAEqBbkBBbjLBbgDAAEeBbiFAAEkAAAyAAEYBbqDBbpFBboLAAAkAAEYAAB8AAEqBbtjAACuAAGMBbwjAACuBcahBbzRAACQBcZHBb2JAACwBcKBBcBLBcAnBb7VAAEcBb9FAAEkBb_DAAEaAAAyAAA-BcJfBcEFAAESBcIDBcHVAAAoAABgAAAkAAB6BcYFBcTDBcSfBcPLAADsBcRVAADIAABgAAB6BcXLBcWVAAEcAAE0AAAAAAAGAABSBdgJBc_BBcuRBcfHAAAIBctfBciFAAESBcoDBclLAAAABcnVAAAoAABgBcsLBcrVAAAKAAAyAAAkAAHqBc-nBcxFAAEkBc3DBc0LAAAABc2VAAAoAABgBc9HBc8LBc7VAAAKAAAyAAAkAABSAACqBdRRBdCHAAAIBdMDBdLFBdKfBdHVAADIBdJLAACcAABgAAHqAAEiBdQLBdPVAAAKAAGIAADoBdbDBdaFBdZfBdWVAADIBdYLAACcAABgAADAAACsBdfVBdeLAAAKAADCAAC-BeGRBdzBBdyfBdlFAAESBdxHBdsDBdpLAAAmBdrVAAAoAABgBdwLBdvVAAAsAAAyAAAkAACMAAB6BeFFBeEfBd9DBd8HBd5VAADIBd7LAAGwAABgAACMBeDHBeCLBeBVAAAsAAE0AAAAAACMAAB6AAAGAAHcBhtPBeKjAACuBfehBe1fBeOHAADcBeQbAACmBeSRAACQBekBBejJBecLBeXDAAAABeZFAAAGBebVAAAKAAAyBeeFAAAGBeiVBehDAAAoAAA4AAAsAAAiBe0FBetDBesJBepLAAAkBerVAAAMAAAsAAAiBezVBeyLBexJAAAKAAAiAABKAAGAAAF0Be7nBe4HAABGBe6RAACQAABqBfdJBfMBBe_HAACwBfFLBfCDAAAABfERAACQAABqBfLVBfIDAAAoBfKFAAAGAAACAABOBfWVBfVFBfQHAACwBfSDAAAMBfULAAAKAAHWAACUBfcDBfbLBfaFAAAkAACUAABOAAFsAAG2BhQnBgbbBfifAACmBf8FBflBAAEkBfxVBfoDAAEwBfqLAAEmBfwHBfvJBfuRAAAIAAF6AAAAAADoBf1DBf0LAAAkAABOBf7HBf6JBf5RAAAIAAC-AAEoAAGGBgIBBgDLBgADAAEeBgCVAAEmAAAyBgHDBgGVAAAoAABOAAACBgaHBgTLBgMVAAEmBgSDBgRJBgQRAAAIAACsAADUAAAyBgZDBgYJBgXRAAAIAACsAADUAAACAAF2BgvBBguJBgfFAAAGBglLBgiDAAAABgkVAAAKAAAyBgpRBgoHAAAIAABCBgtDBgsVAAAoAAF4AAGCAAAiBhDLBhCHBgzVAAEmBg7DBg2FAAAkBg6JBg5RAAAIAACsAAAiBhBfBhARBg_JAAAIAAAiAAC-AAEqAABCBhPDBhOJBhJRBhIHAAAIAABCBhNFBhMVAAAMAAF4AACsAAAiAABKBhsJBhXBBhWRBhVHAAAIAAHaAACqBhfbBhafAAB6BheRBhdHAAAIAAHaAACqBhrFBhmDBhjLAAAkBhlVAAAMAAHEBhqVBhpLAAAKAABKAAE6AACUAAG2BinnBimfBiTFBhyjAACuBh8hBh1RAACQBh7HBh4JAACwBh6bAACmAAAiAABSBh-bAACmBiSJBiLLBiCDAACcBiKHBiFRAAAIBiHBAAEkBiJVAAAKAAC-AABCBiRVBiOBAAEkBiQDAAEwAABKAABgAAAiBiVbAACmBilBBieDBiZVAAAoBidLBicJAAAAAAAiAABgBikLBijVBiiJAAAKAAAiAAAyAAAkAABaAAAEAABYBq8PBm9JBkKdBitfAAAOBivnAAAQBjdRBiyHAAAIBjILBi1VAAAKBi7BBi4DAAAABi6FAAAGAAAyBjDjBi-bAAA2BjCDBjBFAAAkAAB8AAEqBjHDBjGFAAAkAACAAAE2BjcVBjTDBjMBAAAoBjOFAAAMBjSjBjRbAAA2AAB8AACABjbFBjahBjXjAAA8BjZBAAAGAAFcAAC0AACYAAFyBkJhBj0LBjpBBjiDAAAABjoHBjljAACMBjnbAAA2AAGMAAF8BjtjBjsHAACMAAF8BjzFBjwDAAAkBjyVAAAKAAE2AACABkIVBj_FBj4BAAAGBj6DAAAMBj-HBj9jAACMAAFcAAF8BkHDBkCBAAAoBkGjBkFHAACMAAF8AACAAACYAAFyAACqBlaLBk5HBkORAAAIBkkhBkRjAACMBkjbBkUfAAB6BkcFBkXDAAAkBkZBAAAGBkbVAAAKAAE2BkiBBkfDAAAABkhVAAAKAAAyAACAAACWBkmVAAAKBkwDBkpBAAAABkrFAAAkBkvjBkunAAA-AACqAACsBk4FBkzBAAAGBk3jBk2nAAA-AACqAAC-AAAyBlZhBk8VAAAKBlCBBk_FAAAGBlBDAAAAAAAyBlQfBlFbAAB6BlPjBlMDBlJFAAAkBlLRAAA8AAF0BlORAAA8AAGAAACWBlYRBlTjAAA8BlXDBlWFAAAkAACAAAE2AABqAAC0BmuVBmBHBlqFBlfRAAAIBlljBlihAACMBlknAAA-AACqBlnBAAAGBlpDAAAMAAFcBl0jBltRAAAIBlvhAACMBlzDBlynAAA-AACqAAHABl8DBl3BAAAoBl7bBl6fAAB6AACAAACWBmAfBl_bAAB6AACWAAACBmVDBmUhBmFFAAAMBmHBAAAoBmPbBmKfAAB6BmORBmNjAAA8AACAAABqBmTjBmSRAAA8AAF0AACWAAC0BmthBmiFBmZBAAAGBmhjBmcRAAA8BmgfBmfbAAB6AABKAABqAAFcBmsfBmlbAAB6BmrBBmqjBmpRAAA8AAA4AACWAABKAAACAAC0Bm8fBm7nBm2HBmzjAAA-Bm1bAAB6AACWBm4bAAB6Bm6jAAA-AACWAAHEAABOBpffBoWdBnhBBnCFAAESBnILBnFVAAEOBnHDAAB2AAAyBnQRBnLHAAByBnPhBnOjAAA8AACyAAC0BnaDBnTVAAAoBnZhBnYHBnXnAABGAAHGAAAsAAGyBnghBnfHBnenAABGAAG-AAA4AAHABnrRBnkHAAByBnqhBnnnAACSBnpjAAA8AACyAAC0Bn7VBnyFBnvLAAEOBnxDAADIAAAABn6hBn1LAAEOBn5nBn4HAABGAABWAAG8AAHCBoPhBoKDBoFFBoALAAAkBoEHBoDnAABGAAHGAAAsBoJnBoIHAABGAABWAAG8BoOnBoNHAABGAABIAAHIBoVDBoUFBoTLAAAkAAGyAAHCAAGgBocnBobjBoabAAGMAAAiAACyBpGBBpFjBoyhBoxbBoiHAAHqBoqVBolDAAAoBonFAAB8BopLAAEQAAG-BowLBotDAABmBovFAAB8AAAyAAHEAAAiBo6LBo5HBo4RBo3bAAH4AAAiAACqAAC0BpEVBpDHBo-DAAAoBpCFBpBRAAD-AACqAAG-AAC0AAHEAACyBpeFBpdjBpYVBpXbBpQHBpNDAADGBpPLAAEQAAAABpWhBpTDAADGBpVLAAEQAAAAAAC0AAAiBpcLBpbDAAAkAAHIAAHEAACyAAASBqTLBqMHBqLjBp2RBplnAAH6BpvBBpoDAAAmBpubBprFAAD-BptVAAAsAAAyAACgBp1FBpyVAAAsBp0DAAAkAAHIAAG8BqKhBp5nAABGBqDBBp8DAADoBqCbBp_FAAEiBqBVAADmAAAyAACgBqJFBqGDAAAkBqIVAADmAAHIAAG8AADeAACyBqShBqRRBqQjAAA8AACyAAF8AAC0Bq7VBqqFBqpjBqgRBqZhAAA8BqfHBqcBAAD-BqeDAABMAAAAAAC0BqoHBqnhBqkBAAEiBqmDAAEsAAAAAADeAAF8AACyBq6DBqtBAAAoBq5bBqyhBqxdAAA2AADUBq4HBq3RBq2dAAA2AADUAADeAAC0AAB8AACYAAFyBuSfBuRnBsiRBrdbBrChAAHOBrUFBrFBAAB8BrNDBrMHBrJVAADGBrLLAAHmAABgAAC0BrPjAAGMBrTHBrSJAAAIAACyAAC0BrWjAAGMBrcBBrbHBraJAAAIAACyAAC0AACoBr3BBrkhBrhjAAA8BrjdAACSAACWBr2HBrnJAAAIBr1dBrqFAAESBrwDBrtVAAAoBrvLAAAmAABgBr0LBrzVAAAsAAAyAAAkAAAiAAC0BsRjBr6hAAA8Br-JBr9HAAAIAAC0BsQFBsJDBsCVAAHUBsIHBsHLBsGdAAGwAAAiAABgAAC0BsPLBsOHBsNVAAAsAAE0AAC0AAAAAAAGBshJBsgdBsZVBsWHAAAIBsYhAACSAAC0BsfDBscHAAAIBsehAACSAAC0AAHsAACWAACyBtgFBstBBsmbAAB8BsojAACUBsshBsrdAAESAACWAACeBtNVBtMhBs5bBsyDAADGBs4HBs1LAAHeBs3JAAGiAAAAAABSBtDjBtCHBs9LAADmBs_DAAHUBtBJAACMAAAAAABSBtLdBtGDAADIBtKLBtJHAAGuAABSAAFcAACWAACeBtfhBteHBtZJBtSbAAGiBtUjAACMBtYDBtXLAAG0AABgAAHsBtdDBtcLAAG0AABgAAE0AABSAACeBuQhBuPHBt0JBtlbAAGiBtnjAACMBtzBBtuVBtrDAAAoBttLAAAKAAAkBtyDBtxLAAAAAABgAAAyAACoBuOBBuDVBt8bBt5LAAHeBt7DAAAoAAAkBuCjBt_DAAAoBuBLAADmAAAkAACyBuNDBuIbBuHLAAHgAABgBuMjBuLLAADoAABgAACyAAAyAAAGAABSAACeAACEAABeB9FNB2UlBzvdBwcPBuZnAABYBubfAAAEBvnbBu-hBufHAAC0BuhJAAAiBujRAADKBuxBBumFAABaBusDBupLAABKBurVAAAoAAAsBuwLBuvVAABQAAAyAAA4Bu9FBu4DBu1LAAAkBu3VAABcAAAsBu8VBu7LAABQAAAAAABIAABWBvAJAAAiBvUBBvDFAABaBvNDBvGLAABKBvMRBvJHAAA6BvLjAACWAACMAACqBvTRBvQHAAA6BvSjAACWAACMAACqBvkFBvdDBvcRBvZHAAA6BvbjAACWAACMAACqBvfjAACWBvjRBviHAAA6AACMAACqBvmjAACWAACUBwbjBvqJAACyBwCBBvxhBvuHAAC0BvwRAAA8AAB0BwBRBv0FAACoBv6DBv3LAAFcBv5VAAAoAAEYBwALBv_HBv-VAAAsAAAyAAGiAACaAACqBwIhBwFHAAC0BwHRAAA8AAB0BwaFBwZRBwSDBwRHBwOLAAAkBwQVAABMAAEYAAGiBwYLBwXHBwWVAAAsAAEqAAGiAAAAAACqAAB8AAGMBxeJBwfjAACyBwhbAAAiBwnhBwkRAAHuBwmHAAC0AABSBw7BBw2nBwrFAAASBwxDBwuLAAAABwwVAAAoAABgBw1LBw0VAAAKAAAyAAAkBw6RBw5HAAAIAABGAACqBxPRBw-HAAAIBxKDBxJFBxELBxDfAAACAAHqBxInBxHVAAAUAABgAABGAAEiBxOLBxNVAAAKAAGIAADoBxZDBxYFBxXnBxULAAG-BxWVAAAUAABgAACqAACsBxdVBxcLAAAKAADCAAC-ByUhBxhHAAC0ByTRBx6VBxlLAAGyBxxDBxojAAA8BxuFBxrfAAEMBxtnAAFKAAA-BxwBAAAoAAAGBxzbAADKBx5BBx4FBx3fAAEGAAB6AAAkAAAAByIBBx9bAADKByHLByAjAAA8ByGnByDFAAFAByFDAAHkAAAyAAA-AABgBySDByLbAADKByRFByQLByPfAAACAAB6AABgAAAGAAE0AABSBzAjByXbAACWBytFBysfByfDBycLAAACByeVAAEKAABgByhBAACAByrVByqLBylnAAHSBypHByoRAAAsAACqAABGAAAAAAE0AAB6By_BBy0DByxLAAFcByzVAAAoAABgBy-LBy9VBy4nAAHSBy8HBy7RAAAsAACqAABGAAAyAAAkAAAGBzuRBztHBzWLBzFbAAA6BzVfBzOFBzJDAAACBzLBAAHiBzNVAAAsAAE0BzUBBzRDAAAmBzTVAAAsAAAyAAAGAAB6BziBBzZbAAA6BzhfBzcFAAHiBzgDBzfVAAAoAABgAAAkAAB6BzsDBzrFBzmbAAA6BzqfBzpVAAEWAABgAAB6AAAGAAAAAACMAAHcBzzPBzyfAABeAABoB0nJB0aRBz3hAAHuB0DVBz6HAAAIB0CnBz9jAACyB0BbB0AfAACgAABoAAHwAAAYB0ZfB0YnB0PFB0IBAAG8B0OLB0LDAACYB0NbAACgAAGoAABgB0RbAACgB0XDB0WBB0VLAAAAAABgAACkAAAyAAAYAABoB0mHB0dhAAC0B0lnB0gjAACyB0kfB0jbAACgAADEAABoAAAYAABSB2TnB2SfB1jFB1CDB0xjB0uVAADuB0wLAACYAABgB07hB00LAACYB04RB03VAAEMAABgB06HAAC0AABSB1BbB0-LAACYB1AVAADGAABgAAHQB1OBB1FjAACAB1LhB1IRAAEGB1KHAAC0AABSB1NbAAB8AAHQB1iVB1XhB1SHAAC0B1WRB1VbAAHOAAHQAABSB1bjB1abAAGMAAHQB1hHB1gRB1fLAAAsAAAAAAHcAACMAAE0B2RBB14DB13bB1shB1pRAAHOB1rHAAC0AABSB1ujAAGMB12RB11HB1yLAAAmB10VAAAoAABgAACMAAHcAAHQB2QLB2HRB1-hB19VAAGyAAAyB2GbB2FVB2CHAAAsB2EjAAGMAACMAAAyAAHQB2PHB2KhAAC0B2OjB2NbAAGMAAHQAAHcAABSAAAkAAAGAABoAAAYB5MdB5LnB2YPAABYB36hB3DJB2cHAAHaB2wLB2fVAAAKB2lBB2iFAAASB2kDAAAAAAAyB2njAAG2B2vDB2uFB2rbAAAiB2tfAAACAAC2AACiAAC6B26FB2zBAAASB25VB22DAAAUB24jAAG2AAC8AABgB3CDB29jAAG2B3BBB3AVAAAoAABgAACiAAAkB3hBB3gfB3NFB3IbAAB8B3KRAAFAB3MHAAHaAABSB3bLB3UVB3RRAAHMB3THAAHaAABSB3aDB3XHAAHaB3ZRAAHkAABSAAAyB3fVB3eDAAAoAAAkAABgAAC2B35fB3yVB3pLB3mHAAHaB3oRAAHMAABSB3xFB3wDB3tRAAFKB3vHAAHaAABSAAAAAAAGB34DB33FB32LAAACAABgAAAGAAE0AAC2B5KfB4jFB4GBB3_JAAASB4BbAAB8B4FHB4ERAAHiAACQAAHyB4aVB4PDB4KJAAAUB4OHB4NRAAEWAACQAAHyB4VLB4UHB4TRAAAsAACQAAHyB4ZjB4YJAAG2AAAAAAC8B4iLB4dDAAACB4hjB4gJAAG2AAE0AAC6AABgB45jB4uVB4nLAAHSB4pJAAG2B4tBB4sDAAAoAAAkAAAGB44HB4xJAAG2B43BB42DB41LAAHWAABgAAAyAAAGAAHyB5JBB5IHB5HRB5CVB4_DAAAoB5BLAAAsAAAkB5GDB5FLAAAmAABgAAAyAACQAAHyAACiAAC2AAC4B9EfB9DnB7YbB6NPB5SjAAGMB5UJAAB6B54hB5nVB5YRAAHOB5aLAAEQB5iBB5dDAAAoB5fFAAB8B5hHAABGAAA4B5mFB5lDAADGAAAAAACiB5xBB5qFAAB8B5sHAABGB5wLB5vDAABmAAAyAAGUB53DB52FB51LAAAkAAGUAACiAAC6B6IBB6BVB58DAAAoB6ARB5_HAAH4AACMAACQB6HLB6EDAABmB6GFAAB8AAAyAAGUB6MRB6LHAAH4AACMAACQB63hB6QRAAHOB62HB6jLB6UjAAGMB6cBB6XDAAHgB6ZFAAB8B6bVAAHeAAAyB6iFB6fDAAG0B6hVAAHeAAC6AACiB6tFB6mBAAB8B6ojAAGMB6sDB6rVAADGAABgAAC8B6vJAAGiB61BB60VB6zDAAAoAAAkAABgAAAGAABSB65jAAGMB7XHB7WRB7JVB7CDB6_BAAAoB7BFAADGAACiB7ELAAAsB7IBB7HFAAB8AAAkAAC8B7VLB7QDB7NBAAAmB7PFAAHmAACiB7UBB7TFAAB8AAAyAAC6AABgAACQAAHyB9CjB8TPB70FB7dBAACUB7lVB7gDAAHUB7iLAAH0B7kJAAA-AAAAB7rHB7ohAABGB7qRAAH6AACQB7zDB7uLAAAkB7yRB7xhAAA8AAEcAAAsAAGoB72JAAA-B8SBB8HRB8CDB77LAAFeB79hAAA8B7_HAAH6B8BVAAAoAAEcB8GLB8FVAAH0AAAyAAH2B8NDB8MHB8LhAABGAACQAABsB8RHB8QhAABGAACQAABsAACkB8rFB8chB8XRAAA8B8bHB8aJAACMAAHQAABSB8qHB8jVB8iJB8hRAAAIAACQAAHQB8lBAACUB8pJB8oRAAAIAACQAAHQAAHyB89HB88JB81VB8wLAAAKB8yRAAAIB80hAACMAACQB87DB84RAAAIB86hAACMAACQAAAyAAHQB9BRB9AhAAA8AAHyAABSAACWAAAYAABoCFXPCCgfCA3nB-EjB9LJAAA-B9nFB9OBAACUB9UVB9RDAAHUB9TLAAH0AAAAB9eHB9XbAAGMB9dDB9ahAABGB9cLAAAkAAAqAADQB9mRB9hbAAGMB9lDB9kLAAAkAAAqAADQAAAwB9vLB9qVAAH0B9uBB9tDAAFeAAAyAAD8B95RB9ybAAGMB94BB93DB92VAAAoAAAqAAA0AAD8B-DHB98hAABGB-CBB-BDB-AVAAAoAAAqAAA0AAD8AAAwB_uJB-HbAAB6B-vhB-KHAABGB-uRB-dVB-OLAAAKB-WFB-RBAAAGB-TDAAAMB-VlAAFoAAFcB-YlAAFoB-cBB-bDAAAoAAA0AACiB-lBB-gFAAAGB-kDB-jLAAAAAAAqAAAyB-nlAAFoB-tDB-sFB-rLAAAkAAAqAACiAAC6AAAwB_PRB-yHAAAIB_CBB-7LB-2DAAAAB-4FAAAGB-6VAAAKAAAyB_BVB--DAAAoB_AFAAAGAAA0AAAqB_KDB_JFB_GLAAAkB_IVAAAMAAAqAAFqB_OLB_NVAAAKAAFkAADoB_hBB_aLB_TDAAAAB_ZHB_WFAAAGB_YVAAAKAAAyAAAwB_gVB_dDAAAoB_fFAAAGAAA0AAAqB_tFB_oVB_lDAAAMB_nLAAAKAAFaB_sDB_rLAAAkAAAqAAC-AACsCAUhB_xHAABGCATRCAEBB_1bAAHOCADlB_4FAAEGB_-LB_7VAABEB_9DAAEAAAAyCACDCABVAAAoAAAqAAA0AACyCAMVCAHLAABECALDCAKFAAFKAAD8AAAACASDCARFCAQLAAAkAAAqAAD8AADQAAAwCA2RCA1HCAYbAAH4CAoBCAhLCAcDAAAmCAeFAAD-CAgVAAAsAAAyCAnVCAkDAAAoCAmFAAD-AAA0AAAqCA0FCAvDCAsLAAAkCAuVAABMAAAqCAzLCAyVAAAsAADQAAAAAAD8AACMAADYCB3hCB2lCA_JCA8RAAFoCA-HAADcAAAwCBfBCBOLCBDHAADcCBNRCBGDAAEACBMdCBJFAAEGCBLVAAEEAAAyAAAYAAAwCBUFCBRHAADcCBTRAAEGAAAwCBedCBXHAADcCBdRCBcDCBbVAAAoAAAqAAA0AAAwAAAYCB1dCB0FCBrDCBkHAADcCBqRCBnVAAEMCBpLAAAkAAAqAAAwCBzVCByLCBvHAADcCBxRAAEEAAAwAAAAAADQAAD8AAAYAAC4CCfRCCeHCB7JAAAICCRBCCKLCB_DAAAmCCBbAAH4CCJdCCIlCCFFAAD-CCHVAAAsAAAyAAC4AAAYCCQVCCNFAAD-CCPDAAAoAAA0AAAqCCdFCCYVCCVDAABMCCXLAAAsAAAACCcDCCbLAAAkAAAqAADQAAD8AAFmAACqCFWlCFVdCEebCDVRCDMHCCnnAAD6CC7VCCqhAADKCCsJAAAICC0BCCvDAAAoCCxFAAD-CCzLAAAsAAA0CC6FCC3DAABMCC5LAAAsAAAAAAD8CDDBCC-FAAD-CDCDCDBLAAAmAAAqAAAyCDFjAACWCDLDCDKFCDJLAAAkAAAqAACUAAFsCDOhAADKCDUnCDRjAACWCDTJAAGeAACMAAFmCD1FCDgnCDZjAACWCDbJAAGeCDfhCDeHAABGAAAwAADYCD0hCDzHCDkBAADyCDsVCDnDAAD0CDpLAAD4CDrjAACWAAFuCDujAACWCDyDCDxLAAAkAAAqAAFsAAAwAACqCEdHCD4jAACWCEMhCEDLCD8VAAD4CEABCD_DAAD2AAAyCECnAABGAACUCELDCEGnAABGCEKBCEJVAAAoAAAqAACUAAA0CEcBCEVDCEUJCERLAAAACETVAAAoAAAqAADYCEbLCEaJCEZVAAAKAAAyAADYAAA0AACsAAAwCFUJCEtBCEiFAAAGCEoLCElVAAAKCEnDAAAAAAAyCEsDCErVAAAoAAAqAAA0CFHjCE2VCExLAAAKCE1DCE0FAAAMAAB8AAFwCFGDCE_HCE6hAACMCE8RAAAICE-nAAA-AACqCFFRCFEFCFDLAAAkAAAqAAB8AAAwAAEqCFPDCFOFCFLVAAAMCFNLAAAkAAAqAAB8CFTLCFSVAAAKAAEqAAFwAADwAABoAAC2AACGCZ4PCSBnCOAfCH3NCFedAAAECFglAABeCGmjCFjJAAA-CF1BCFmbAAGMCF0XCFtDCFqLAAFeCFsVAAFiAAAKCFvFAACUCFzLCFyVAAAqAAAyAAB-AAA2CGlFCGOHCGDDCF6hAABGCGARCF9VAABMCF_LAAAkAAAKCGCbAAGMAADKCGFbAAGMCGNVCGMLCGJRAAAsCGLXAAAqAAA2AAAAAAAoCGaLCGZRCGSDAAAkCGYVCGVXAAAqCGXbAAGMAAA2AAAoAAAICGkDCGjVCGeXAADgCGiRCGhbAAGMAAA2AAAIAAAKAAAAAAAuCH2XCHBFCHAbCGrJAAB6CG5VCGuDAADgCG0HCGxLAAAqCGzBAAB8AAAACG2LAAAqCG4BAAB8AAAACG_LCG8DAAAkCG-BAAB8AAAoAAAKAACWCHfhCHEHAABGCHSVCHHLAAAqCHRBCHMDCHLbAAFgAACWCHQJCHPbAAB6AACWAAB-AAAuCHeBCHdDCHYJCHXbAAB6AACWCHcLCHbbAABmAACWAAAKAAAyAAAuCH1RCHiHAAAwCHsLCHrBCHqJCHnDAAAACHpVAAAqAAAyAACMAAAuCH0DCHzVCHyBCHxJAADQAACMAAAuAADmAADqAAA8AACuCLXJCH6jAAA-CJyhCH9bAAB6CJBXCIAHAABGCIkRCIVVCIELAABECIODCIHFAAFKCINBCIKdAACSCIMlAACQAACWAAAuCIQdAACSCIUBCITFAAAGAABAAABKCIXdAACSCIfBCIaFAAAGCIeDCIdLAAAAAABQAAAyCIjDCIilAACQAACWAAAoCJAdCIzLCIoVAAEOCIuBCIrDAAAACItFAAAGAAAyCIyDCIxFAAAkAAAuAAAoCI7DCI6VCI3FAADICI5BAAGcAAAuAAAsCI_BCI-FAAAGAAA4AAAmAAA6CJbBCJEHAABGCJOLCJNRCJIDAAAACJKVAABECJMFAAAGAAAyAAAwCJadCJRFAAAGCJZDCJYRCJXVCJWlAAG6AACuAAAqAAAwAAA0AAA2CJnDCJmFCJfHAABGCJlRCJiVAAFKCJkLAAAkAAAqAAAwAAAuCJxLCJwVCJvlCJsHAABGCJuRAABEAAAwAACuAAAoAABiCJ0bAAB6CK2XCKVdCKURCJ5HAAByCKHLCJ8VAAEOCKCBCJ_DAAAACKBFAAAGAAAyCKGDCKFFAAAkAAAuAAAoCKPDCKOVCKLFAADICKNBAAGcAAAuAADmCKTBCKSFAAAGAADqAADoAAA8CK1RCKmLCKlHCKaVAAAsCKgBCKdDAAAACKfFAAAGAAAyCKkDCKjFAAAkAAAuAAAoAABCCK0HCKvDCKuVCKrFAABMCKtBAABIAAAuAABQCKzBCKyFAAAGAABAAABKAABCAAA8CLWHCLVRCLIBCLBLCK8DAAAACK-FAAAGCLAVAAAsAAAyCLHVCLEDAABICLGFAAAGAAA0AAAqCLQDCLPFCLMLAAAkCLOVAABMAAAqAAAuCLULCLTVAAAsAAAoAABiAAA8AAG4CN_XCMIhCLbHAABGCMHRCL0VCLfLAABECLrDCLiFAAFKCLqBCLljAAC-CLnbAAGmCLpdAACSAAAiAAAuCLzBCLyFCLvbAAB8CLxdAACSAAAiAAB-AAAACMGLCMBBCL-jCL5bAAGMCL7DAAFeCL9FAACUAAAyCMAlAACQAACyCMFDCMEFAAAkAAAuAAAoAAAKAAAICNeRCMzLCMeHCMNdAAByCMPVAAAsCMZBCMYbCMTjAAGMCMVDAABmCMXFAAB8AAAyAAAiCMdDCMcFAAAkAAAuAAAoCMyjCMpBCMiDAAFeCMkFAACUCMoVCMnlAAEmAAC0AAAyCMxFCMsDAAAkCMwVCMvlAAEmAAC0AAAoAAAuAACMCNNBCNAjCM3FAACUCM9dCM8DCM7VAAGOAAAKAAB-CM_bAAGMAAAiCNMHCNDdAAByCNLbCNGFAAB8CNKDCNJVAAGKAAAKAAB-AAAiAACMCNdDCNcVCNVHCNSdAAByCNUFAABMAAAuCNbjCNaFCNZlAAEwAAC0AAAuAACMAAAKAAAACN-jCNvBCNulCNjFAACACNpLCNmDAAECCNoVAAEmAAAyCNtDCNsVAAC6AAAKAAB-AAHuCN9FCN4VCN3lCN0DAAEwCN2LAAEmAAAAAAHuCN8LCN7DAAAkAAAoAAAKAAAuAAA8AAAWCQQlCODNAACECPfdCOIJCOHbAAGeAABwCPeXCO1RCOMhAACQCOiVCOXFCOQDAAEwCOSHAACKCOWjCOVbAACWAABwAACMCOZLAAEmCOhDCOgBCOdjAAC6COfHAACKAACMAAAuAAB-CO0bCOrFCOmBAAFSCOqLCOpDAAAkAAAoAAAKCOzLCOyBCOvjAACWCOxHAACKAACMAAAuAAAKAABwCPdHCPIVCO5hAABGCPHjCPABCO9DAAC6CO_bAACWAABwCPGFCPDDAAEwCPFLAAEmAAAAAAAuAAA8CPcbCPVBCPMFAAFSCPULCPTDCPQhAABGCPSjAACWAAA8AAAyAAAKCPbDCPaFCPZLAAAkAAAKAAAuAAAoAABwAAAIAAAWCQPJCPyFCPjBAAAGCPrDCPqXCPnVAAEwCPpLAAAkAABOAABoCPxLCPwVCPvXAAEmAABoAAAoAAB4CQOBCP7LCP6XCP3VAAEmCP5DAAAAAAAyAABoCQNDCQMVCP_jAAA-CQFHCQCRAABICQEhAABGAAA8CQLRCQKXCQJhAACQAAHoAABoAABqAABOAAACAAAuAAAaCSAXCRDNCRCjCQVJAAA-CQbHCQYhAABGCQaRAAAwAADeCQxBCQqLCQfDAAFeCQpRCQohCQjdAABYCQlFAACUCQnVAAAqAAAyAAFWAAAICQwVCQtDAAFiCQvFAACUAAB-AAAKCRBFCQ8VCQ7RCQ6hCQ3LAAAqCQ5DAADgAAAAAAFWAAAICRALCQ_DAAAkAAAoAAAKAAAuAADSCRHJCRGjAAA-AADSCRnhCRULCRLHAABGCRTRCRSbCRRjCRQdAACSAAAaAACyAABwAAAICRmVCRdDCRcdCRZRAACSCRbHAABGAAAIAAAaCRlFCRkBCRjbCRijAACUAACyAABwAAAAAAB-AAAKCR_RCRwLCRvHCRubCRtdAACKAAAaAABwAAC0CR-VCR3DCR2HCR1dAACKAAAaAAC0CR9FCR8BCR7jAACUAACyAAAAAAB-AAAKAADeAAC2CUlfCSuNCSFlAABeCStXCSsjCSJdAAAECSrbCSaFCSNJAAB6CSPBAAB8CSVDCSSLAAAkCSUVAADgAAAKCSZLCSYVAAAqAAAoAAAACSqBCSjDCSeVAAFgCSgJAAB6CSiLAABmAAAKCSlJAAB6CSpLCSoVAAAqAAAyAAB-AAAuAAAeAADOAAC4CTyJCTxjCSylAAGSCTwXCTfhCS2bAAB6CTedCTLVCS6RAAGQCTEFCS9BAAAGCS_DAADICTBHAACMCTDLAAEOAAAmCTGLAAEOCTKDCTJBAAGcAAAuAAG-CTVFCTOHAACMCTULCTRBAAAGCTTDAAAkAAAoAAHGCTdDCTYHAACMCTcLCTbBAAAAAAAuAAHGAAAyAAAeCTtdCToFCTjBAAAGCTnRCTmHAAByAAC0AACqCTsRCTrHAAByAAC0AACqCTvbAAB6AAAeAAC4AAFGCUkdCUjlCUiXCUNFCUMjCT5BAACACUHRCUCVCT9hAACQCT_DAADICUBLAAEOAAAACUGDCUFLAAAkAAAKAAAoCULHCUKhAADcAACqAAAIAAFGCUhBCUgjCUVDCUSLAAECCUUVAAC6AAAKCUbRCUaLCUZVAAEOAAAyAAB-CUfLCUeVAAEOAAAyAAB-AAFGAAAuAAAWAAAgAAAcCWblCWabCUrdCUqjAACWAAFGCVnNCVmXCVljCUwJAACyCVSBCVDRCU0hAACQCU8LCU3DAAFcCU5VAAAqCU7FAACoAAAyCU-FAACoCVCDCVBVAAC6AAAKAAB-CVLLCVGDAAFcCVKhCVJHAAC0AAAIAACqCVNFAACoCVRDCVQVAAC6AAAKAAB-CVkFCVZVCVWLAAAqCVYDAADgAAAACVfRCVeDCVdLAAAkAAAKAAAoCVjDCViLAAAkAAAKAAAoAAAuAAFGAAAYCWZJCWYXCWXjCWKVCV5hCVuLAAGUCV0DCVxFAAGYCVzBAAC6AAAuCV4BCV3FAAAGAAACAAB4CWDBCV8DAAC6CWCHCV_LAAGUCWBFAAAGAAACAAHaCWJFCWGDAAGYCWILAAGUAAB4AAAuCWWLCWRFCWOBAAAGCWQDAAAkAAAoCWVBCWUDAAAAAAAyAAAuAABOAAFGAAAYAAAaAABwCZ3jCZ2XCYhNCYgbCX_hCXARCWjJAADYCWxBCWmFAAFYCWsDCWpVAAC-CWrLAAFaAAAKCWwLCWvVAAAqAAAyAAB-CW5VCW0LAAAqCW4DCW3FAADgAAAuAAAACW_DCW-FCW9LAAAkAAAKAAAuAAAoCXiHCXTBCXKDCXFJAACMCXHLAADoCXJVAAFkAAAKCXMFAAEiCXOJAACMCXSLCXRVAAAqAAAyAAB-CXVJAACMCXhFCXcDCXZLAAAkCXbVAADgAAAKCXgLCXfVAAAqAAAoAAAAAAAuCX-JCXxBCXqDCXnLAAAACXpVAADQAAAsCXsFAAAGCXwLCXvVAAAqAAAyAAA4CX5DCX4FCX1LAAAkCX3VAADgAAAsAAAuCX9LCX8VAAAqAAAoAAAmAAAICYfRCYCHAAAwCYeJCYRBCYKDCYHLAAAACYJVAADQAADiCYMFAAAGCYQLCYPVAAAqAAAyAADsCYZDCYYFCYVLAAAkCYXVAADgAADiAAAuCYdLCYcVAAAqAAAoAADkAAFWAACqAABwCZ1JCZQLCZLRCY4BCYnDAAAACYvHCYubCYrFAAAGCYtVAAAsAAAyAABwCY3hCY2bCYzFAAAGCY1VAAGWAAAyAABwAAC0CZKbCZBHCY8VAAAsCZADCY_FAAAkAAAuAAAoCZJhCZIFCZFDAAAkCZHVAAGWAAAoAAAuAAC0AABwCZPhCZOHAACMAAF8AACqCZ0VCZlFCZchCZVBAAAGCZbDCZYRAAGaCZaHAACMAAF8AABuCZkRCZjHCZgBAAAGCZiDAABMAABuAAC0AACqCZzDCZuRCZtBCZqHAABICZshAAC-AAC0AAAuCZyhCZxHAACMAAF8AACqAACYAAFyAAAgAAC2AADOCj2JCefNCa2jCZ9lAACyCatXCaEhCaBRAADYCaDHAACMAABSCakRCaHHAAAwCadbCaQBCaPnCaMdAAAiCaOfAAGMAADcAABGCaWLCaVnCaUfAAGMAADcAABGCacDCabfCaanAAGMAABGAADcAABkCajfCaidCahnAAG2AABGAADaAABwCasfCarnCaodAAG2CaqbAAGMAADKAACqAADeCa1nCa0fCaxdAAG2CazbAAGMAAA2AAC2AAC4CeenCdXfCcQFCbBBCa8dAAASCa-lAAG8CbAbAAB8AACWCbvDCbKLCbFlAACYCbHdAAACCbJbAACaAACWCboHCbTbCbSVCbPRAAEUCbRhAAGiAAA8AABgCbfXCbWRAAAwCbehCbdVCbadAADICbclAAC0AACWAABgAAA8CbndCbihAAHaCbmRCblVAAEWAABgAAA8AAA2CbuhCbtVCbsRAAFKAABSAABgAADWCcFhCcELCcDVCb6HCb1XAAAqCb3bAAGiCb5dAAHaAAA2CcCRCb9XAAAqCb_bAAGqCcBdAAHMAAA2AABSAAAoAABkCcPHCcORCcJXAAAwCcNVCcMLAAAsAABkAAAoAAA8AADWCc6HCcphCcUbAAGiCcmXCcdVCcYLAAAqCccBCcbDAADQAAAkAAAuCclDCcgRAAAwCckBCcjLAAAAAABgAAAuAAAyCcolAAC0AACuCc5BCc4RCczVCcuXAAAwCcwDAABICcyLAAAsAAAkCc3DCc2LAAAAAABgAAAyAAA8AAAuCdWhCdVRCdUBCdPVCdGLCdBXAAAqCdDbAAGqCdFlAAGyAACuCdODCdJXAADQCdLbAAGmCdNlAAGgAACuAAAkCdTDCdSLAAAAAABgAAAyAAAuAABSAADWCedlCduHCdbhAAC0CdlBCdkbCdfdAAAiCdjXCdiRAAAwAAA8AABoAABwCdtbCdsRCdpXAAAwCdrdAAAiAABoAAA8AABwCecbCeHBCdyFAAG8Cd-DCd1LAAAACd9VCd8RCd5XAADQCd7dAAAiAABoAABSAABgCeGVCeFRCeEhCeDLAAGyAAAkAADWAABSAAAyCebFCeSLCeLDAAG-CeRhCeQRCePVAAGyAAAoAABSAADWCeaDCeZVCeYRCeXhAAFKAADWAABSAABgAABkAAAuAABwAADSAAFGCj1XCjEnCiJfCgoFCfhhCe2BCenHAAGkCepbAAB8Ce1RCeyVCetDAAFKCevjAACUCexdAACSAABUCe0dAACSAABUAABSCfODCfDLCe6HAAG0CfCRCe9VAAFKCe_bAACaCfBdAACSAABUAABSCfNVCfGRAAFKCfMHCfJbAAGiCfLdAADIAABUAABSAABgCfgLCffVCfYRCfTHAAAsCfVbAAGqCfXdAACSAABUCfeHCfbbAAGiCfddAAGuAABUAABSAAAoAABkCgHjCfkbAAGMCfylCfnBAACACftLCfqVAAGUCfsDAAFCAAAoCfxDCfwVAAEwAABgAABkCgGdCf1BAACUCgFRCf-DCf9HCf6LAAGwCf8VAADIAABgAAC0CgELCgDHCgCVAAAsAAAoAAC0AABkAACeAABUCgnHCgmRCgXbCgMBAAB8CgSDCgPLAACaCgRVAAEUAABgCgWLCgVVAAAsAAAoAABkCgldCgeDCgbVAADICgdLAAGwAABgCggBAACICgkLCgjVAAAsAAAoAABkAABUAAA8AADWCiIBChXhChEDCg3HCg0VCgvLAAAACgxbAAGiCgzdAAGsAABUCg2LAAAAAABgChDRChAVCg7jAAC-Cg9bAAGmCg_dAACSAABUChCLAAAAAABgAABSChWLChVVChORChJHAAAsChLbAAGqChNdAACSAABUChUHChRbAAGiChTdAAGuAABUAABSAAAyAAAkChtDChkHChhVChcRAABIChgjChflAAC6AACeAAA8ChjLAAAAAABgChsjChrlChoVAAC6ChqLAAAAAABgAAC0AADWCh5HCh4LCh3VChyRAAAsCh2jCh1lAAGUAACeAAA8AAAyAAAkCiHRCiGjCh9bAAGMCiFdCiELCiDVCiClAAGUAAC0AAAyAAAkAABUAADWAABSAAAuCjDlCjCbCjBdCimBCiPjAACWCihhCiSRAACQCigHCiZDCiWLAAAACiYVAAGoAABgCibFAAFSCifLCieVAAEcAAAyAAAkAABSCilHCikRAABsAAA8AADWCiuRCiphAACQCirHAABsCitjAACWAADWCjAHCixjAACWCi5DCi4FCi1LAAFECi3VAAEwAABgAAAuCi_LCi-VCi9hAAEcAAA8AAAoAABkAABSAAAEAABwAABeCj0jCjzdCjylCjtRCjKhAACQCjMbAACWCjcLCjPVAAGUCjbfCjWFCjTBAACACjVDAAFCAAAoCjaBCjZDAAAAAAAyAAAuAABwCjsfCjlFCjgBAACACjkDCjjVAADIAABgAABkCjrDCjqBCjpVAAC6AABgAAAuAAAkAABwCjxHCjwhAACMAACqAABSAACEAABYAAFGAACGAACC"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1329
