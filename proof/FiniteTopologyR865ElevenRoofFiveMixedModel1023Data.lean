module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1023

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1344, 960, 1472, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 552, 560, 1025, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [65], [132], [130], [68], [258], [136], [257], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨49260, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295002, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295104, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540864, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨921, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨786540, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787289, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787817, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨771, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨297225, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788745, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4361, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52374, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55296, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1285, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨5270, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨1449, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨2505, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨172, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨40970, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27136, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨41737, ⟨[(0,6), (4,6), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27654, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨27696, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1542, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51465, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300118, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3158, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨46086, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25545, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨24656, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨54358, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46128, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨49242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50009, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45568, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨821, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨2662, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41126, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27033, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨53862, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4774, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨543756, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5132, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨197888, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨594435, ⟨[(0,6), (1,6), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655520, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨546816, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589989, ⟨[(0,6), (2,6), (2,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨630787, ⟨[(0,6), (1,6), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨5178, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨696326, ⟨[(1,6), (2,6), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨543242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589833, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655372, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548874, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543376, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549008, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52384, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329984, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨393312, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨396288, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327781, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨196613, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨52282, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327881, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨393420, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨398022, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (4,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨332483, ⟨[(0,6), (1,6), (3,7), (4,7), (1,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨393302, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327763, ⟨[(0,6), (1,6), (1,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨47184, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352259, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨417798, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨426144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360613, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41104, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430598, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨425996, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨422412, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨42656, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397916, ⟨[(2,6), (4,6), (1,7), (3,7), (1,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨303184, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨1706, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨299600, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43712, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352309, ⟨[(0,6), (2,6), (1,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨368693, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨2762, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨360457, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4668, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨365109, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417840, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨659717, ⟨[(0,6), (2,6), (0,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨790885, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659763, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297996, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545107, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨790867, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196659, ⟨[(0,6), (1,6), (1,7), (2,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨201273, ⟨[(0,6), (4,6), (1,7), (2,7), (1,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨791120, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332377, ⟨[(0,6), (4,6), (1,7), (3,7), (1,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨330757, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨197424, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨328528, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨332122, ⟨[(1,6), (4,6), (1,7), (3,7), (0,8), (4,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨856320, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201018, ⟨[(1,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨332224, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42508, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4618, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨301056, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45315, ⟨[(0,6), (1,6), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨298144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨200972, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨594176, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330243, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51722, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198147, ⟨[(0,6), (1,6), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨332140, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨4517, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨398528, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨332997, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨29894, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨857093, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨922624, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791648, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24678, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨791638, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51856, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨553990, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792576, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196777, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨431104, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54368, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197546, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨394832, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨248122, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29376, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨51603, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26208, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨248214, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332905, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨329056, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨426134, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201737, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨360595, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨660480, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594949, ⟨[(0,6), (2,6), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨221283, ⟨[(0,6), (1,6), (2,7), (3,7), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨25955, ⟨[(0,6), (1,6), (2,7), (3,7), (0,8), (2,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨361360, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1692, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨53605, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671840, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨250208, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨661600, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199008, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨47206, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2405, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨26883, ⟨[(0,6), (1,6), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨197382, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨333833, ⟨[(0,6), (4,6), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨30730, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨330921, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789664, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330803, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨1331, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨297363, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201120, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨305664, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨201110, ⟨[(1,6), (2,6), (1,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨4499, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [65]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352409, ⟨[(0,6), (4,6), (1,7), (4,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨395689, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨24778, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨427530, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427664, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656649, ⟨[(0,6), (4,6), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨419328, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨422922, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51878, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨398426, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (4,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨51621, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540762, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786522, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591116, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201379, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨632070, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨607574, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨606291, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨6252, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨202857, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨361878, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591264, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42403, ⟨[(0,6), (1,6), (2,7), (4,7), (0,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589971, ⟨[(0,6), (1,6), (1,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨549030, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361382, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591523, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788901, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395525, ⟨[(0,6), (2,6), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨2387, ⟨[(0,6), (1,6), (1,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨297616, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656277, ⟨[(0,6), (2,6), (1,7), (4,7), (0,8), (1,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590736, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198998, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨395782, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨549797, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41893, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353797, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨353024, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨418565, ⟨[(0,6), (2,6), (0,8), (1,8), (1,9), (3,9), (2,10), (3,10)], [65]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426042, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199763, ⟨[(0,6), (1,6), (1,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨361888, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430640, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44230, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353542, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨199116, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨369408, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330293, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨395824, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨6234, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨201875, ⟨[(0,6), (1,6), (1,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨297532, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543292, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361226, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656787, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨362133, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨298134, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789654, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789136, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657040, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655510, ⟨[(1,6), (2,6), (1,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨674816, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨224409, ⟨[(0,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨248841, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353584, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨655418, ⟨[(1,6), (4,6), (1,7), (2,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658026, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590602, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199267, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨364800, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨356873, ⟨[(0,6), (4,6), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨553472, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3276, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨53840, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨356618, ⟨[(1,6), (4,6), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨53587, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨250467, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (1,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199881, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨696368, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26933, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨45365, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨660016, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨422560, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨399372, ⟨[(2,6), (4,6), (3,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨328550, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨50537, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658624, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨356752, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨357433, ⟨[(0,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨41020, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658522, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365619, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨631552, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨632325, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨198297, ⟨[(0,6), (4,6), (1,7), (4,7), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨353961, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨30864, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨333971, ⟨[(0,6), (1,6), (1,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨607056, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨607829, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (1,8), (2,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨50780, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296540, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542300, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329315, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨607584, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨592236, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50794, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨697856, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨673360, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨656906, ⟨[(1,6), (4,6), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394954, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [66]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Bf0ZArblAKgXAAFfAAD0AAHnAAEcAEhHACIPAALNAABSAAvVAAOLAAAmAAQFAABqAAmDAAdBAAUhAAFaAAWJAAAOAAYTAADyAAaRAAAeAAcjAACOAADkAAfjAACOAAhJAAAOAAlbAAkdAAFcAAFKAAIOAAojAACOAAubAAtJAAsdAAIyAAFKAAAAAAB6ABXTAAyDAADyAA0JAAAqABEFAA3jAAIYAA5LAAAwAA_hAA-bAA9dAAA0AAFKAAIOABDBABCRAAAeAABsAADaABKhABHBAAFaABJRAACKAAAkABSBABNRAAAeABRbABQdAAA0AAGQAAGOABWbABVdAAA0AAGSAAB2ABvRABaBAAAeABchAACKABmFABfjAAIYABlDABiJAAAOABkLAAAwAAA8AAECABuDABpJAAAOABtbABsdAAFcAAI4AAIsAAA-AB7hAByBAAFaAB6FAB1LAAAwAB5JAB4DAAAOAAAYAAA8AAAkACHjAB-FAAIYACGDACBJAAAOACFdACEbAAFcAAIqAAI2AAA-AABsAC-jACLFAAIYACThACOBAAFaACQRAACKACSVAACOAAAkACVVAACOACtLACgTACZJAAHSACfbACcdAAA0ACeNAACMAAAEAACsACobACjNAACMACndACmDAAFcAAA-AAAEACsRACrBAAAeAAIsAAIqAC3DACwTAADyAC2RAC1bAC0BAAAeAAB0AAC0AAGaAC9bAC8BAC7RAAAeAAGaAAB0AABgAEgLADzJADKNADDDAAHUADFFAAGUADHTAABUADJVAABQAAA-ADydADTDADOVAAB4ADQTAADyADSbAAFcAAJIADZTADWFAADIADYbAAA0AAB6ADnVADiBADdhAAFaADfFAABqADhRAAAeAAFYADkbAAA6ADmFAABqAAB6ADthADqBAAFaADsRAACKAAAYADxBADwRAAAeAABsAAECAAAEAELhAD-NAD3FAAGUAD5VAABQAD9DAD8TAADyAAHoAAHqAEKdAEJbAECDAAFcAEETAAA0AEGBAAFaAEIRAACKAAAYAACsAAAEAEfbAEWDAEPTAADyAERdAAFcAEVNAEUVAABQAAHoAAAEAEeFAEZVAABqAEdBAEcRAAAeAABsAAGeAAHqAACsAABwAIZPAEkNAABSAHIDAGXFAFCTAEzBAEqJAAAqAEsjAAG0AEuRAAAYAEwVAAA-AEyhAAD-AABsAE1VAAA-AE3jAAG0AE5LAABmAFBRAFAdAE9bAAA0AE_JAAAqAAIOAAFKAAF6AFaVAFPBAFGJAAAoAFIRAAAkAFKhAADiAFObAFNdAAA4AAI2AAIqAFRJAAAoAFVRAFUhAACKAAB-AFZbAFYdAAA4AABYAAA2AFuRAFhJAFeBAAFuAFghAACKAAB-AFnjAFkBAAGoAFmhAACKAAB-AFtLAFqBAAEGAFshAACKAAB-AAA8AGAJAF5BAFyhAAI0AF4bAF1dAAIyAF3LAAAAAAJCAAIqAF_bAF8dAAIyAF-LAAAAAAIcAAA2AGQdAGJjAGEbAACmAGIBAGHhAACSAAIqAAA2AGPbAGOhAGNBAACkAAF6AABsAAJIAGWjAGVBAGUhAACSAAI2AABYAAJKAHHjAGaVAACOAGoTAGhhAGeBAAD-AGgRAACKAAAkAGnRAGkJAAAqAGmBAAAYAAB-AAGKAG2JAGvhAGsBAAI0AGuRAACKAAAkAG1bAG0RAGzBAAFuAAB-AAGKAADwAHGdAG_RAG-bAG7hAACKAG9BAAFWAAB-AADwAHFBAHEbAHDhAACkAAGKAADwAAAkAAI6AACAAIYbAH1dAHMTAAA0AHeVAHXRAHQhAACKAHSLAAAmAHUjAACOAHWJAAIyAAH0AHZJAAIyAHbjAACOAHdLAAAmAAH0AHqRAHhJAAIyAHpjAHoFAHlBAAGoAHnhAACKAAB-AAA-AAJMAH0jAHzBAHyFAHvJAAIyAHxhAACSAAH4AAA-AAAYAAJMAIXJAH4TAAAqAIEVAH7jAACOAIDFAIABAH_LAAAmAAFKAICLAAAmAAFKAACAAIORAINjAIMFAIJBAAGoAILhAACKAAB-AAA-AAJMAIWhAIVBAIUFAITjAACSAAJMAAA-AAAYAAH4AABWAAAyAJ5DAJeLAIvJAIiNAIfFAAAAAIhjAACMAACAAIudAIlFAAAAAItjAIoVAACOAIqTAAHSAIsbAADMAADwAACAAAAEAI7TAI2NAIzFAABeAI1jAACMAACAAI6dAI5bAAA0AACsAAAEAJTVAI-NAABQAJSdAJJRAJChAACKAJIBAJFFAAAkAJHbAAFWAACsAAB-AJRbAJQBAJNFAAA4AJPhAACkAAGwAAAQAACsAAAEAJdjAJcFAJXNAACMAJbdAJabAACmAACsAAAEAAFGAAHoAJ4FAJ3jAJiTAAG0AJkVAACOAJwRAJvJAJoNAACeAJudAJrBAAGoAJtbAACmAAC0AAAEAAA8AJ2bAJ1BAJ0hAACSAAGaAAAsAAC0AABwAAAwAKfJAKSLAKDTAJ-NAABUAKCdAKBbAAA0AAAyAAAEAKRbAKKVAKHNAABQAKJdAAA6AAAEAKQjAKNNAACMAKPdAADMAAAEAAJMAAAyAKebAKdjAKWVAACOAKcTAKZdAAA0AKbNAABUAAAEAAC6AABwAAAyAAAOAbKNAO5PAL2JAKlTAAAqALJDAKofAAAIAKqnAAAMAKsHAAAOAK-FAKvjAACeAKxVAAAoAK3BAK0hAACgAK2RAAFuAABsAK9RAK8dAK7bAABKAAJIAAHsAAF6ALCVALBjAAEIAACAALIjALHbALGdAABKAABoAADwAACAALLnAAAMALNfAAAIALxHALgVALVhALSBAACWALURAADuAAAYALXFAABqALZjAAEIALfbALeBALdRAAAeAAFYAACSAAB6ALwFALjjAACYALphALmBAACWALoRAADuAAAYALvbALuBALtRAAAeAABsAAECAAJIAAA-AL1dAL0bAABKAAAyAAB8AM-LAL5VAAAmAL7jAACMAL9nAAAMAMZHAMAFAAAwAMCfAAAIAMIhAMFBAACWAMHRAADuAAAkAMSDAMLTAADyAMRbAMQBAMPRAAAeAABsAACSAAJIAMYbAMXBAMWRAAAeAABsAACSAAB6AM9FAMcfAAAIAMuTAMnBAMgDAABmAMiRAAEGAMmbAMldAAEqAAHsAAAyAMtdAMshAMrRAADuAAF6AAB-AAHsAM8DAM1BAM0bAMzdAAEUAAHsAAJIAM7RAM6dAM5bAAEUAAJIAAHsAAF6AAJMAACAANAnAAAMAN2HANDfAAAIANZVANGjAAEIANIFAABqANYDANLTAADyANXbANShANPBAACWANRRAADuAABcANWBANVRAAAeAADkAACSAAIOAAAAAN1TANcDAADyANwbANnBANgdAAEqANihAACWANmjANlFAACYAAAAAAHsANvFANqjAACYANuRANtdAAEqAAHsAAFkAAAAAN0FANzjAACYAAIOAAAAAAA8AN4fAAAIAOqDAONTAOEFAN9jAACaAN_VAAA-AODdAOCbAAEqAAIOAAHsAOMjAOHVAAEIAOLdAOKbAAEqAAIkAABoAACAAOpVAOmFAOZhAOSBAAEKAOURAADuAOYbAOXdAAEMAABAAAA2AOhbAOcjAAEIAOgBAOfRAAAkAADkAAB-AOlRAOkBAAAkAAB-AAIqAOojAAEIAACAAAA8AO4bAOzTAOyjAOvVAAEIAOxdAAEqAACUAAH0AO3VAO2jAAEIAAH0AAA8AAAyAUPJAQATAO9fAAC8AO_nAADeAPlLAPCVAAA8APEjAACMAPUHAPHFAADIAPPhAPKDAADyAPObAPNdAABKAAHsAAB6APTBAPSRAAAeAABsAACSAPkFAPdBAPYDAAAAAPcbAPbdAABKAAHsAAAyAPjdAPihAPhRAADmAAF6AAB-AAHsAACAAPzHAPyjAPpDAADyAPrFAAC2APxbAPuVAAEmAPwdAABKAACIAABgAABwAP_FAP-jAP3DAACeAP9bAP6VAAEmAP8dAABKAACIAAAyAABwAAAwARWDAQZHAQEnAAGIAQGfAAAGAQQLAQJjAACMAQLVAAB4AQPbAQOdAABKAAHsAAJIAQUVAQTjAAGCAABwAQYbAQXdAABKAACIAAC0AQxLAQcFAAAAAQunAQfVAAESAQnBAQihAACgAQkRAADYAQmjAACMAABsAQtRAQqhAADqAQsjAACMAACSAAAkAQwjAACMAACAARRnAQ2VAQ1FAAEWAAAwARARAQ5hAADqAQ7BAADYAQ_FAQ-jAACeAAEeAAAwARQBARJbAREhAACgARIFARHjAACeAABsAAAwARPFARMhAACgAROjAACeAABsAAAwAAAsARVFARUjAACeAABwAAAwATIVAR5nARajAAEQARqRARdhAADqARfLAAESARlFARiHAABqARkBAAAkAAEeARpHARoBAAAeAACSAAAwAR4BARtLAAESARzFARwhAAEOARyHAABqAAEkAR3HAR2hAAB-AAFYAAAwAAAYAS5HASiLASNfAR-bAABOASERASBhAAE0ASDdAAEiAAA0ASMBASHhAADGASJjAACMASLFAABqAAFYAAAYASThASQBAAEyASSRAAE0AAAYASdbASWjAACMASYFAABqAScBASbRAAAeAAFYAACSAShBASgRAAAeAAIqAAB2ASkFAABqASubASnfAAC4ASrBASqdAABKAAGAAStdAABKAAGAAS4fASzBASyjAAEgAABwAS3RAS2hAAH8AAB0AAAYAABgATHdATALAS9fAAEiAS_bAABKAAAyATGjATDfAAEgATFbAABKAAAyAABwAAB8ATqLATpFATMjAACMATYHATThATQBAACQATSRAAEEAAAYATXBATWRAAAeAABsAAECATonATfRATchAADqATeBAADQAAECATnBATkbATjhAACQAABsATmhAACQAABsAAAYAAJMAAA-AUOHAUNFAUAjATvfAACwAT5RATyhAAD6AT0BAAAeAT4bAT3dAABKAACIAAC0AT_bAT-BAT9dAABKAACIAAAYAAC0AUMnAUHRAUEhAADqAUGBAAAeAAECAULBAUKhAAB-AABsAAAYAABwAAA-AAC6AXpnAVQVAUTjAAEQAU3hAUWRAADqAUeBAUZFAAEOAUbHAAB-AUdLAAESAAAwAUoHAUhFAABqAUjLAAESAUnDAUmTAADyAABcAAAAAU2TAUvbAUsdAAIAAUufAABaAABAAU1DAUyLAAESAU0FAAA-AAAwAAAOAAAQAU5LAAESAVFFAU8HAABqAVEDAU_TAAA-AVDBAVCRAAAkAADkAAEeAAAOAVPDAVOHAVJTAADyAVNBAVMRAAAeAADkAACSAAAwAAAAAWiLAVnHAVUFAAASAVahAVXRAADqAVZBAAB-AAAkAVcjAACMAViDAVhBAVgRAAAeAABsAACSAVmRAVlBAAAeAACSAABsAWDRAVqhAADqAVsjAACMAV-TAV9DAVwBAAAYAV2bAVzdAAIAAV1fAABaAAHwAV8dAV7FAV6fAABkAACsAACSAAHuAAAOAWCBAWBFAADQAAFGAAIuAWZTAWYDAWHjAACMAWLBAWKhAABuAABsAWRbAWOdAAIAAWQfAABaAABAAWXdAWWFAWVfAABkAACsAAAkAABiAAAOAWhBAWgFAWdjAACMAWfhAACQAABsAAFGAAAQAXoTAXHRAWmhAADqAWwHAWpDAADyAWvFAWsjAACAAWuBAAAeAADaAAAAAXGDAW9bAW0BAAAYAW8jAW7FAW4fAABaAW6dAACmAACIAAAwAAEeAW_BAAAYAXFfAXEjAXDFAACuAAAwAAEeAACsAAAOAXdDAXKHAADyAXcBAXTbAXOhAABuAXQfAABaAXSdAAIAAACIAXbfAXaFAXXhAABuAXZjAACuAABsAAAwAACsAAAsAXnBAXmHAXlFAXihAAB-AXkjAACAAABsAAAAAAAOAAFkAAA8AZjHAYqTAXtDAADyAYlFAX-fAXxjAACwAXzVAABqAX5RAX2hAAH8AX4BAAAeAAGeAX9BAX8hAADGAABsAAHeAYSBAYBVAABqAYLjAYKbAYFhAACSAYHLAACMAYJRAAAeAAGaAACsAYRLAYOhAACQAYQRAAAeAABsAABwAYkbAYVVAABqAYdjAYYLAACMAYcRAYbdAACyAACIAAFkAYjRAYiLAYhhAAEEAAGeAABwAAHeAACsAYpLAYojAACMAAHqAAAAAZeVAY9fAYujAAEgAYwFAABqAY4BAY3LAY0hAADGAY2dAAEiAACEAABwAY8RAY7hAAH8AACSAAGuAZddAZQhAZBFAABqAZJjAZELAACMAZGBAAE4AZIRAABsAABcAZPLAZMBAAEyAZORAAE0AAGuAABwAZcRAZTBAAAeAZbDAZWFAABqAZajAZZLAACMAAB0AACSAAGeAAGwAACEAZiLAZhjAACMAAHoAAA8AbJDAagTAaBLAZ-FAZvbAZqdAAEUAZsVAAA-AZujAACMAAHsAZ5hAZyRAAIaAZ0BAACQAZ4dAZ3fAABkAACsAABiAZ9fAZ8dAABkAACGAACsAaAjAACMAACAAafFAaejAaFVAAA-AaTbAaMRAaJfAABaAaLdAACmAACIAaOfAABaAaSBAaRdAACmAACIAAAsAaddAaYRAaXfAACuAACsAacBAabfAACuAACsAAAsAAA6AABwAAAwAbIdAa3LAakjAACMAa2VAatRAasFAapBAAAkAarhAAE0AAB-AACAAa1BAa0FAaxbAAEUAazfAAEiAACsAACAAAAQAAHoAbHVAbGjAbFFAbARAa9hAABsAa_BAAAkAAB-AbCbAACmAbEfAAEgAACsAAAwAABwAAA8AACEAAAOAj2VAe_TAcOjAbPnAAEQAbRfAAEgAbpHAbcPAbVDAADyAbXLAAAmAbZFAABqAbbJAAAqAAAAAbodAbfbAAF8AbhDAADyAbjFAABqAbnJAbmLAAA8AABgAACsAAAEAcBPAb6DAbtFAAA-AbvLAAAmAb1BAbyhAAECAb0RAAAYAAJEAb5RAb4hAABsAAB-AAFUAb8JAAAqAcAdAb_bAAF8AAAyAABWAcNdAcEbAAF8AcMDAcHFAAA-AcLLAcKJAAA8AACsAAAwAAAyAAAEAdSFAcRDAAA-AcTHAABqAc7JAcWPAAAqAcmbAcZLAAA8AclnAcghAcdRAADqAcfBAAEOAAAuAckBAcjRAAAkAAFQAAEeAABwAc6dAcxBAcqLAAA8AcwnActhAAEOAcvRAAAkAAFQAABwAczLAAA8Ac5hAc4RAc3nAADqAABwAAAuAAEeAAF0AdLnAdChAc_RAADqAdBBAAEOAAGqAdKPAdFLAAAmAdJBAdIRAAAkAAFQAADaAAAOAdRdAdQLAdPPAAAmAAAOAAH0AAGGAeCLAdVPAAAmAdXJAAA8AdrDAdaHAADyAdqnAdhRAdehAADqAdgBAAAYAACSAdpBAdmbAdlhAABuAAHMAdohAABuAAHMAAAuAACAAeBnAd6RAdvhAADqAd1bAd0HAdzBAAAeAACSAAAOAd5HAd4BAAAeAACSAAAOAeAHAd_BAd-hAAB-AAGyAAGqAAAOAAHqAegRAeXnAeGhAADqAeWBAeJDAAAYAeLHAAAeAeRbAeQJAePPAAAqAAAwAAAAAeVJAeUPAAAqAAAwAAAAAACSAefHAeaDAADyAeePAedJAAAqAAAAAABwAACAAeuHAejDAADyAetJAemPAAAqAesnAerBAeqhAAB-AAFQAAFUAABwAAAAAe-PAexJAAAqAe9DAe8nAe7BAe4bAe3hAABuAAFQAe6hAABuAAFQAAFUAACAAAAAAAAwAhhRAf6nAfDhAADqAfFjAAEQAfhFAfQPAfJLAAAmAfPJAfMDAAAoAfOBAAAkAAH6AABUAfSHAABqAfgDAfZbAfWfAABGAfYdAAEaAAAEAffJAfcBAAAkAfeLAAAAAAEeAABUAADEAftLAfkPAAAmAfsJAfrBAfoDAAFkAfqHAAAeAADEAACSAABUAf5DAfyHAfxBAAAeAACSAf4PAf3JAf2BAAFuAACSAABUAAAwAABeAgaPAf9LAAAmAgLDAgKJAgBFAAAoAgDHAAAOAgJjAgGhAABsAgIBAAFuAAB-AACAAABUAgPHAgOFAABqAABeAgZdAgYjAgThAABsAgXFAgWBAAAkAAB-AABeAAH2AAB8AhgdAhFHAgeFAABqAgwDAgnbAgihAAIGAgkjAAF-AgmBAAAeAACSAgvfAgqhAAH8AgsBAAAeAgujAAEgAACSAAC-AhELAhDJAg6bAg1hAAHyAg3jAADMAg5BAAAeAACSAhCfAg9hAAH8Ag_BAAAeAhBjAAEgAACSAAC-AABUAABeAhfDAhUFAhNbAhKhAAHKAhMBAAAkAAB-AhTfAhQhAAH8AhSBAAAkAAB-AAC-AhejAhXfAAEgAhdJAhcLAhbbAADMAAC-AAAwAABUAACAAADEAAAKAj1JAi4DAh9PAhmLAAAmAhoFAAAoAh0jAhrnAAEQAhtHAAAOAhvfAAEgAhzBAhyhAAHWAAJEAAFUAh2HAAAOAh8hAh7BAh6nAAGeAACAAAFUAAFQAiTHAiIjAiBfAAEgAiDnAAEQAiHdAiGbAAF-AAC-AAAEAiKLAAB4AiSnAiNFAABqAiRBAiQhAAB-AAFQAAFUAABwAi3BAiijAiXnAAEQAiZfAAEgAihdAigbAidFAACmAifLAADMAAAwAAC-AAAEAiqFAilLAAAAAipnAiohAAEOAAFQAABwAi2LAivfAiuhAAIoAAHMAi1dAi0bAizhAACkAAHMAAC-AAAEAAAwAAAuAjaHAi7FAABqAjZLAjIjAi_nAAEQAjBfAAEgAjDPAAAmAjHdAjGbAADMAAC-AAAEAjYBAjXhAjSbAjNPAAAmAjPfAABOAjRdAAIiAAAEAjUfAADGAjWPAAAmAAC-AAFYAAAYAABeAj0PAjnnAjejAAEQAjmBAjhLAAAmAjlFAjkhAAEOAAFQAABeAAAYAjpLAAAmAjzdAjyhAjxFAjwjAjvBAACSAAAYAAH2AABeAAH4AAB8AADEAABUApOTAmtRAkwhAj7nAADqAkXPAj-JAAAqAkKDAkJLAkCfAAH8AkEjAAFoAkGHAADyAkIFAABmAACAAABQAkQHAkPLAkOFAAAwAABEAABQAkWdAkVLAkUjAAFoAAImAABQAAGGAkvdAkkHAkbbAAG8AkjjAkefAAH8AkgDAADyAkiFAAD6AAHIAAIeAkujAktFAkobAAG8AkqDAAFYAksfAAH8AAAyAAICAAIeAAAKAlUPAkzJAAAqAlDDAlCLAk3FAABmAk5HAADyAk_jAk8nAABwAk-BAAAYAAB-AlBBAAAYAACSAABQAlTLAlSFAlHHAAAwAlNnAlKjAABwAlMBAAEGAAHCAlRdAlQBAAEGAAB-AAGGAABEAABQAl-HAlXDAADyAltFAlkjAlbfAACwAljdAlebAACyAlgBAAAeAlinAACAAAB2AAAEAlsnAlrLAloJAADIAlqBAAAeAAHCAABQAAIeAl9JAl8LAl3jAlyfAAHGAl2dAl1bAADMAAHIAAAEAl7nAl6BAAAeAACSAAIeAABQAABEAmanAmZFAmYLAmHJAmEjAAIUAmGBAABcAAIMAmXDAmObAmLfAABaAmNdAAIAAAAEAmQBAAAYAmWdAmVfAmUjAACuAAIMAACsAABKAAAOAABQAAICAmsdAmrjAmqFAmhDAmgBAAAYAAB-AmpBAmkbAAG-AmoJAmnLAABcAABQAAAOAAB-AAICAAIeAAAKApNLAngPAmxJAAAqAnHDAm0FAABmAm-jAm9BAm4hAAGMAm6HAADyAm8nAABwAAGKAAAkAnAHAADyAnGnAnFBAnEhAABuAABsAAAkAACAAnfFAnWjAnLHAAAwAnTdAnObAAIWAnSBAnRfAACoAAAyAAGqAnVfAACoAABWAneBAnZHAAAwAndnAnchAAB0AABsAAImAAGqAABEAoIHAnjDAADyAn3JAnujAnnFAADIAnpfAAHGAntdAnsbAADMAAHIAAAEAnwFAADIAn2nAn1BAn0hAAB-AABsAAAkAAIeAoHFAoGBAoBjAn8fAACwAoAdAn_bAACyAACsAAAEAoFnAoEhAAB-AABsAAIeAAGqAABEAo0nAodJAoMjAAIUAocBAobFAoahAoRDAAAAAoXbAoUfAABaAoWdAADAAAAEAoZfAADKAAAyAABsAAICAAAuAozDAoyBAopbAoihAABuAooFAolfAABaAondAAIAAAAEAAICAorhAABuAoxFAowfAovjAACuAABsAACsAAICAAAuAAAOApMdApLjApKFApBJApABAo7bAADMAo9DAAAAAo_fAAHGAAAyAAAuApJDApIBApFbAACmApHfAACuAACsAAAuAAAOAAICAAIeAAAKAABQAraJArZLAqcPApxDApgjApVFAAAAApXHAAAOApZnAABwApbfAACoApfbApedAADMAABoAADwApiFAAAAApkHAAAOApwnAprhApoRAADqApqBAAGeAAAkApvBApuRAAFuAABsAACSAACAAqbFAp0HAAAwAqMnAp9RAp4hAADqAp6jAABwAp8BAAEGAAECAqLBAqEbAqBfAACsAqDdAACGAAEAAqKfAqHhAAB0AqJjAABwAABsAAAyAAAYAqadAqZjAqUhAqRBAACSAqTRAAFoAAAYAqWbAADMAqYfAACoAAAyAAJMAAB8AAA-ArUHAqxjAqoDAqhfAAHAAqjnAAH0AqndAqmbAADMAAC-AAAEAqwFAqrfAACwAqvdAqubAADMAAC-AAAEAAA-ArTnAq8hAq1RAADqAq3BAAB-Aq7DAq6FAAAAAAAkAAAYArMDArFbArAFAAAAArEBArDRAAAeAABsAACSArHFAAAAArLBArKRAAAeAABsAACSArSFArRBArQRAAAeAABsAAECAAA-AAIeArYDArXFAAAAAAICAADEAABQAABUA_ZPA1WJArfTAAAqAvNDAriHAAAOAs2FArlVAAAoAsDRAroBAAFuArujArrnAAHqArthAAFsAAB-AsCXAr3dArybAAIyAr0nAAByAr2fAAAiAAJIAsBbAr6fAACsAsAhAr9LAAAAAr_NAABSAACMAADGAAF8AACOAstXAsUbAsHdAAIyAsJLAAAAAsLNAABSAsTjAsOnAAHqAsShAsRBAACSAAAWAAE0AACMAsohAsbnAsYdAAByAsajAAHqAAF8AsjjAseBAACSAsgNAABSAsiLAAAAAAAWAslNAABSAsnLAAAAAACMAssfAsrdAAAiAAG8AAHOAs1jAswnAAHqAs0BAszhAACSAACKAAAcAACOAt6XAtlnAs6dAAByAtMjAs9LAABwAs_VAAE8AtBNAABSAtHBAtGbAtFfAACsAAACAAEuAtLfAtKbAACsAAEuAAACAtaBAtPRAAFuAtZfAtSbAACsAtYVAtVLAAAmAtXNAABSAACMAAF8AACwAtkfAtdbAACsAtjVAtgLAAAmAtiNAABSAACMAAF8AACwAtnNAABSAt5LAtqVAAAmAtyBAttRAAFuAtxjAtwhAADaAAGKAACAAt4hAt3jAt2RAAFoAAAkAACAAAB-AAASAuYVAuJRAt-BAAFuAuEnAuBjAAE8AuDhAAD8AACSAuIjAuHhAABsAAB-AACAAuRBAuQhAuNjAAHWAuPnAAGeAACAAACKAuXfAuWnAuVjAAE8AAGoAAAcAAAaAvMfAuxnAumBAudbAACsAuldAugNAAAEAukLAujjAABwAACOAABQAAA0AuwjAupLAABwAuvNAusdAAAEAuubAACsAAA0AABQAACOAu_RAu-jAu1BAAFuAu9hAu8dAu5NAAAEAu7LAAFoAAASAABoAAB-AACAAvLBAvKjAvJhAvIdAvFNAAAEAvHLAADaAAASAABoAACKAACAAAAcAADUAzDXAwwdAvRNAABSAv9VAvULAAAmAvWnAAByAvuHAvjBAvaRAAAeAvijAvdhAAE4AvfbAAIyAvhfAAAiAAHOAACMAvlFAABqAvthAvobAAIyAvsjAvrRAABsAAAYAACMAACQAvwfAAAiAv2hAv1jAv0bAAIyAAAyAACMAv8RAv7BAv6FAAAkAAASAAB-AAHcAwTRAwAnAAByAwMHAwDBAAAeAwLFAwGLAAAwAwKhAwJjAAD6AACMAAJAAAA-AwOfAAAiAwSjAwRbAAIyAAAyAAF2AwnhAwWnAAByAwmFAwZfAAAiAwhHAwgBAwdjAACSAwfLAAAwAACMAAAYAwljAwkBAACSAAAYAAF2AAA-AwpfAAAiAwvHAwuFAwtbAAIyAAHOAAA-AAHcAxgVAwzLAAAmAw1NAABSAxfjAxGhAw9HAw6BAAE4Aw8RAABsAAAYAw_nAAE8AxFFAxCBAACSAxERAABsAAAYAAASAxOHAxJFAABqAxNRAxMBAAAeAACQAAIaAxYbAxRnAAE8AxXBAxWFAxVRAAAkAAH4AAASAAB-AxeRAxdBAxcFAAAkAAEUAACkAAG8AACMAygbAxjNAABSAyFLAyEFAxnHAAAwAx3jAxwBAxrRAAEGAxthAACSAxvfAACsAAHcAxynAABwAx2hAx1RAAFoAAAYAAB-Ax9BAx6RAAEGAx8fAACsAAF2AyDhAyCRAyBfAACsAAF2AAAYAAECAAA-AyXRAyWjAyVFAyOBAyLHAAAeAyNfAACsAAJGAyUhAyRHAAD6AyTfAACsAAJGAAJAAAA-AACMAyfhAyeBAydjAycFAACSAAA-AACMAAAYAAE0AzCjAy1hAy0FAyrHAymLAAAwAyoRAAD6AyqBAACSAAAYAyxLAyuRAAFoAywBAACSAAAYAyzNAABSAAEuAAA-AzBRAzABAy5HAAAeAy_FAy8LAAEGAy-NAABSAAEuAAA-AACkAAG8AAF8A0nVAzyRAzHLAAAmAzfFAzKHAABqAzQnAzNBAAAkAzPhAAD8AAD-AzedAzTBAAAkAzdhAzaNAzXbAABKAzZfAAAEAAAyAzcjAABsAACMAAB-AAB8AzxjAzinAAE8AzoHAzlBAAAeAznhAABsAAD-AzwdAzvNAzsfAAAEAzubAABKAAAyAAASAAB8AAG0A0QbAz1LAAAmA0PhA0OBA0DjAz6nAAE8Az8HAAE4A0CdAz_NAABKA0BFAACSAAASAAB8A0NFA0GnAAE-A0MNA0JdAABKA0LHAABqAAB8AACMAAG0AAAYAACKA0mhA0lBA0YHA0VFAABqA0XjAAE4AAG0A0kdA0jfA0cLAAAmA0eNAAAEA0iFA0hjAACSAACMAABeAAAyAAA0AAAYAACKA1VjA1UFA1PRA0wLA0tBAAEGA0vhAAFoAAD-A1CbA03nA00BAADOA02hAAD8AAD-A09HA06BAAAeA08hAAD6AAD-A1BdA1ANAABKAABQAAB8A1IHA1FBAAAeA1HhAAD6AAD-A1OdA1NfA1MNAAAEAABQAAAyAAA0A1ThA1SBAACSAAAYAACKAAA-AACOA6iNA2pLA1aXAABSA1cVAAAmA2ojA1tFA1gnAABwA1iHAAAwA1oBA1lRAAEGA1nhAACSAACKA1sRA1rhAAFoAAB-AAAcA2JdA1wnAAAKA16hA1zfAAAEA15HA12BAAEeA14RAAFoAAAkAADUA2IBA2HRA2CTA1_HAAAeA2BfAAAEAADUA2EfAAAEA2GHAAAeAADUAACKAADiA2ThA2QHA2NBAAEeA2PRAAFoAAAkA2SnAABwAABoA2nBA2mRA2XHAAAeA2fDA2aTAAAYA2ebA2dfAAD2AADUAAA0A2lTA2kbA2jfAABaAADUAAA4AAA-AACKAADiAACOA2rXAABSA5pTA4ODA2vHAADyA3XnA2ydAAAKA3EVA25BA22hAABuA24RAAAYAACKA2_fA28bAABaA2-jAAE8AADMA3DRA3ChAAD8AADGAAAaA3ORA3NbA3IfAABaA3KBAAAYA3MhAAD8AADGAAA6A3SBA3RhAABuAACKA3WfA3VbAABaAAA6AAAaA3vBA3iVA3bFAAA-A3hjA3eRAAAYA3ghAAECAACKAACAA3ujA3lRAAAYA3pFA3ohAACSAACKA3tdA3sfAAAEAADUAABoAACOA35FA3yVAAA-A34RA33jA32hAAFYAAB-AACOAAAcA4FfA4ERA39dAAAEA4DVA4ChA4BjAABsAACAAAB-AABoAAAcA4NjA4MRA4LhA4KVAABsAADUAAB-AAAaAACAA5AbA4RdAAEqA4nVA4mFA4VHAABqA4XfAABaA4fBA4ejA4bRAAAkA4dhAACSAACKAAHAA4lRA4khA4jjAABsAAHAAADGAAAaAAAAA4_jA40BA4zFA4wRA4tHAAAeA4vfAABaAACUA4yhAACSAACKAAAAA4-RA49hA48FA45HAAD6A47fAABaAACUAAAAAAFiAAFkAACOA5YdA5DfAAAEA5XHA5GnAAAKA5WFA5JVAABqA5VjA5QBA5NRAAAeA5PhAACSAACKA5UhA5TRAAD6AAFkAAB2AACOAAAAAAAyA5oVA5njA5iBA5hFA5eHAABqA5gnAAE8AACCAAAAA5mhA5lRAABsAAFWAACkAADMAAA6A6hjA6gVA6FFA52RA5vnAAE8A5xHAABqA5zBAAAkA51hAABsAAB-A54HAABqA6AfA57nAAE8A5_hA5-BAACSAAAcAACKA6EBA6DhAACSAACKAAAaA6TRA6IhAABsA6SBA6LHAAAeA6RfA6OdAAAEA6QnAAE8AAHaAAHYAAHQA6fBA6ehA6XHAAE4A6dfA6adAAAEA6cnAAE8AAHaAAHYAACKAABcAAA8AAHSA9CLA6lVAAAmA7xTA7GDA6pHAADyA6rFAABmA67jA60BA6vhAAGMA6xRAAAYA6znAABwAAGKA62nAABwA66hA65RAAFoAAAkAAB-A7FXA7EnA6_dAAByA7DfA7CbAABaAABKAACwAACAAACOA7kHA7JFAAAwA7jXA7ebA7NdAAA0A7XBA7QRAAAeA7WjA7ThAAEeA7VnAABwAAGQAACeA7dhA7cRA7bjAAFoAACeAAAkAACgA7idA7hfAAAiAAC4AABKAABEA7wnA7vfA7sXA7pdAAAiA7rbAABaAABKA7ujAABwAACOAAAGAAGIA9BjA8SFA7_RA72HAAAwA74nAABwA7-DA77BAAEGA79hAAFoAAB-AAGIA8RhA8CHAAAwA8EBAACSA8QDA8JfA8InAABwAAAUA8PXA8ObA8NnAABwAAAUAAA2AAAaAAAYAADmA8uHA8ZhA8WBAAEeA8YRAAFoAAAkA8tRA8sXA8jdA8iDA8fbAAFcA8hfAAAiAAC4AAA-A8lBAAAeA8rbA8qDA8pnAABwAAI4AAA-AABKAABUAADmA9AfA8xnAABwA8_DA84RA83dA82XAAAiAABUAAI-A8-hA89XA88dAAAiAAI-AABUAADmAAA-AAI8AAEmA_YjA91VA9YFA9HHAABqA9JnAAE8A9XDA9MTAAA-A9SRA9PBAAAkA9RhAABsAAB-A9WhA9VBAACSAAAUAADmAAGIA90DA9fTA9cHAADyA9enAAE8AAASA9zXA9inAAE8A9yHA9tRA9mBAAAeA9qbA9phAABsAACQA9shAABsAACQA9xhA9wBAAE4AABcAADmAAASAABUAAAAA_XTA-2DA95HAADyA-ZRA-GbA99BAAAYA-DhA-AnAAD8A-CFAAFYAAASA-FfAABaAADGA-SFA-JBAAAYA-LhAAFYA-RfA-QXA-PdAAAiAABKAABQAAC4A-YfA-XXA-WdAAAiAABKAABQAAC4A-1XA-mdA-dnAAByA-lBA-kFA-hbAAA0A-jfAAAiAAC4AAASAAAWA-0hA-vBA-ubA-rFAACSA-tfAABaAAACAABKA-zfA-ybAABaAABKAAIcAAE0AABQA_WFA_JBA--HA-7RAAAeA-9hAACSAAE0A_IfA_HnA_CbAABaA_GXA_FdAAAiAABKAABQAAGIAAAGA_VhA_OHA_NRAAD6AAFkA_UfA_TnA_SRAAD8AAFkAAGIAAAGAACgAAAAAAA8AACMBTHfBLwnBEPHBBuDA_fTAADyBAfdA_iXAAAiA_4JA_lNAABWA_zVA_oFAABqA_qLAAB4A_wBA_tRAAAeA_vhAAB-AACKA_yjAAE8AACMA_3jA_2LAAH0AABQAACOBAOVA_7FAABqBAFRA_-BAAAeBAAhAAD8BAELBADNAAEiAABUAAHQBANhBAIBAAB-BAMLBALNAAEiAABUAABcAACKBAejBARFAACABAZBBAUbAAAyBAYNBAXLAAFKAAA8AABUBAdLBAcNAAFKAABUAAA8AACOBAhbAAAyBBHjBAkVAAE8BA2LBAvhBAoJAAH0BAqFAACABAuNBAtXAAFOAAA0AABKBA1RBAyFAACABA0BAAAeAAG6AAG8BBAhBA5RAAD8BA_JBA8BAAB-BA-FAACAAAAkAAA8BBGRBBDBAAAeBBFFAACAAAG6AAG8BBtVBBaRBBLFAABqBBRJBBOBAAAeBBQhAAD8AACSBBZLBBUBAAAeBBYNBBXXAABQAAA0AABKAADMBBmJBBdFAABqBBlXBBkBBBhLAAB4BBjNAAHUAACMAAG-AAA0BBshBBpFAABqBBrBAAB-AAG-AAG8AAF8BC0FBBxVAABqBBzjAACABCzXBB2dAAAiBCWTBCJLBB6JAADIBCCRBB9BAAAeBB_hAAD8BCBNAAGUAACgBCIhBCFNAAGUBCHbAABaAABKAABsBCLbAABaBCRhBCQJBCPNAABUAACMAADMBCVJBCUNAABUAACMAADMBCmhBCdLBCaRAAD8BCcBAAB-AAAYBClJBCgBAAB-BCkNBCjRAAD8AAAYAACMAAA8BCsLBCrBBCqRAAAeAABsAAECBCyJBCxBBCwRAAAeAABsAAECAAA8AACOBDmjBC3VAAE8BDlTBDWXBC7dAAAiBC9bAABaBDLLBDEhBDBBAAB-BDDRAAD8AAAkBDKBBDHJAAIUBDJNAAFOAABKAACkBDRBBDORAAAeBDQhAAB-AAHKBDVhBDURAAD8AAAkAACkBDeRBDZbAABaBDbhAAD8BDdBAAAeAADiBDkBBDhbAABaBDjhAAB-AACKAAAkAAA-BD4XBDpdAAAiBD3bBDsTAABaBDyhBDvBAAB-BDxRAAD8AAAYBD2BBD1RAAAeAAFYAACSAACmBEOTBEJRBD8bAABaBEIdBEDNBEABAAAeBEChAAD8AACSBEFBAAAeBEHhAAD8AACSAACmBENBBEMhAAB-AACKAAGoAAG0BHbjBESVAAE8BGOLBFFJBEWTAAIUBEuXBEZNAAFOBEbdAAAiBErDBEkBBEfRAADSBEhbAAIOBEjhAADaAAG8BEmbAAIOBEqRBEphAAD8AACWAABIBEtbAAIOAAF0BE-DBE1BBEyRAADSBE0hAADaAACKBE3FAAAABE9NBE6dAAFKBE8bAAIOAAA0AAICBFENBFBdAAFKBFDbAAIOAAA0AADEBFpNBFIdAAFKBFoDBFZRBFMhAAD8BFSBBFPFAADOBFRTAAAYAAFGBFYbBFVFAAB6BFXTAABaAAFGAAFwBFbXAAFOBFjBBFihBFfTAABuBFhFAACSAAFGAACKBFnbBFmFAAB6AAAkAABiAAAOBF9XBFsdAAAiBF8bBF7DBF2BBFxRAAD2BFzTAABaBF1FAAB6AAFGBF4TAABaBF6FAAB6AAFGAAAOAABKBGNTBGMDBGHBBGCbAABaBGERAAAYBGGhAABuAACKBGLRBGKhAAD8AACWAAAuAAAOAABUBG8TBGvXBGSdAAAiBGUbAABaBGmBBGfDBGYRAAAYBGahAABuBGeJBGdNAABUAAE0AAHyBGlFBGkJBGjNAABUAAF0AAAOAAAwBGqhBGpRAAD8AAAsBGuJBGtNAABUAACWAAFwBG3BBG2FBGzRAADOBG1hAACSAACKAAAwBG7RBG6hAAD8AAFeAAAsBHaDBHLBBHKFBHBRAADOBHDhAACSBHJXBHGdAAAiBHIbAAB6AAG8AACKAAAwBHZRBHWXBHPdAAAiBHRhAAD8BHVbBHUFAAB6AAAwAAIwBHYhAAD8AAFeAAAsAAC6BKHNBIiXBHfdAAAiBH3bBHiJAACiBH2DBHlTAABaBHrVBHoFAABGBHqLAABQAAAwBHxBBHwLBHvFAAFSAAFGAAA8BH1LBH0FAAFSAAFGAAA8AAAOBINLBH6VAABQBIMTBIJDBICBBH_RAAAYBIBhAABuAABsBIEFAABeBIIhBIHRAAD8AAAkAACSBILJAABUAAAOAAF8BIhJBIQTAABUBIgVBIfFBIahBIVBAAE-BIXDAABEBIZRAAD8AAAYBIeBBIdRAAAkAAG8AAEeAAAwAAF8AADMBKGVBJPTBImbAABaBI8BBIxDBIqRAAAYBIsFAAA-BIwLBIvhAABuAACKAAAwBI7JBI0dAAIEBI6FBI3RAAAkBI5hAAE-AACKAACmAAAOBJKLBI_dAAEiBJHDBJCFAAA-BJGRBJFhAAD8AACSAAGoBJJJAAA8AAAOBJOhBJNRAAD8AAFyAAEeBJtRBJgFBJbDBJUbAABGBJadBJXJAABMBJZLAAEiAAHSAAA0BJdBAAAkBJfhAAD8AAD-BJsLBJrDBJkdAAEiBJqbBJnBAAD2BJphAAD8AACSAAA0AAG0AAAwBJ7BBJ6hBJxFAAE-BJ5DBJ4LBJ1bAAB2BJ3dAAEiAAA0AAAwAAG0AACKBKFLBKEDBKDFBKAbAABGBKCdAAEiAAA0AAGoAAAYAAFyAACOBLFXBKKdAAAiBK2bBKhhBKOTAABaBKYDBKXFBKSVAABGBKWJBKVLAAAAAACMAAEmAACYBKgVBKfFBKcBAAE-BKeRAAD8AAAYAACYAAJOBK1LBKsJBKrFBKmVAABOBKqBBKpRAAISAABsAACWAACYBKuTAABaBK0DBKzBBKyRAAD2AADmAACWAAAOAACMBLEDBLDLBK-TBK9FBK8JAAAAAABKAACYBLCJBLBFAAAAAACYAABKAACMAAF0BLvVBLuFBLdBBLSTBLLbAABaBLNDAAA-BLRJBLQLAAA8AACMAAAOBLcDBLVbAABGBLbJBLYRAAAkBLahAAE-AACKAABUAADEBLpDBLgbAABGBLoRBLnLBLkJAAAABLmTAAA-AABUAACMAAAuBLthBLsRAAD8AAAuAACWAACYAACOBOgHBOfNBMoXBL1dAAAiBMVJBL4DAAHUBMALBL7FAAGUBL9TAABUBL_VAABQAAA-BMCbAACiBMUFBMFVAABqBMHTAABUBMPhBMOjBMLBAACSBMNRAAD6AAAYAABwBMTBBMSRAAAeAAGaAACkAAGgBMnbBMYDAAAyBMgFBMbVAABqBMdLAAGUBMfTAABaAAA8BMmLBMjTAABaBMlVAABQAAA-AAAAAACGBNmTBNHVBMsFAABqBMuDAADyBM2LBMxJAAA8BMzdAAEiBM1bAABaAACGBNABBM_JBM6RAAAeBM8bAABaBM-dAAIEAAGgAAAABNGJBNDbAABaBNFdAAIEAAGgAAAABNlLBNKDAADyBNUFBNNJAADIBNPdAAACBNTjBNSbAABaAACGAACOBNkjBNjJBNeRBNZBAAAeBNbdAAIEBNdbAABaAAA4BNgbAABaBNidAAIEAAA4AAHkAACOAAFgBOeJBONVBN8DBNrLAAB4BNtFAABqBN1BBNwRAAAeBNybAAAyBN0dAABWAAA0BN7RBN4bAAAyBN6dAABWAAA0AAGmBN-FAABqBOGBBOFjBOCRAAAeBOEhAAE4AACKAAG0BOMRBOLhBOKjAABsAAG0AAD-AAAYBOVDBOQdAABWBOUjBOTbAAAyAAA0AACOBOdFBOcLBOZdAAACBObbAAIkAAA0AAFgAAA-AAHmAAAMBTGNBRPJBP6LBO7XBOmdAAAiBOobAACiBO6DBOrFAAAABOtVAABQBO5jBO0hBOxBAADaBOzRAAFQAAAkBO4BBO3RAAGqAAGKAAB-AACAAACCBPhdBO-VAAEiBPURBPBTAAIEBPLDBPEBAAIIBPGFAAAABPKhBPJjAAFMAACAAAB-BPTjBPOhAAFMBPSBBPRFAAFIAAA-AAB-AACOBPgBBPfjBPehBPZDAADaBPbTAAIEBPdFAACSAAA-AACKAACOAAAcBPpVBPkTAAA8BPoDBPnbAABOAAA0AAB8BP5jBP4FBPtDAAAABP3TBP0BBPxRAABcBPzbAABaAACCBP2bAABaAACCAAB8AABoAACOBQaXBP9TAABUBQRDBQQFBQBVAABEBQJBBQERAAGqBQIhBQHjAACSAABwAAGaBQPhBQOjBQNRAAGyAAAsAABwAAB-AAAwBQZVBQYFBQVbAACiBQXdAAAiAACCAAAwAAC6BROVBRNFBQ2BBQnDBQgRAAAkBQiTAAA-BQkbAABGBQmdAABMAAA0BQxdBQqRAAAkBQsTAAIEBQwhBQvjAACSAABwAACKBQ1TBQ0bAABaAACCAAB8BRADBQ_RBQ6TAAA-BQ8bAABGBQ-dAABMAAA0AAAcBRMRBRLhBRGdBRFjAABsAABwBRKTBRJbAABaAACCAAB8AAB-AAAcAAAwAAFgBSdLBR4XBR3DBRUdAAAiBRkTBRXFAABeBRbBBRabAABaAACGBRjhBReVAABQBRiRBRhbAABaAACGAAAkAAB-BRmVAABQBR2jBRvRBRuFBRrBAAFUBRtbAAFSAACGAAFGBR1hBR0FBRzBAACSAAAQAAFGAAGwAAHoAAAOBScTBSbDBSAVBR9dAAEiBR_bAABaAACGBSMBBSLjBSERAAAYBSKhBSHdAAIKBSJFAACSAABoAACKAACOBSaRBSVdBSQFAABkBSUhBSTjAAFMAACAAAB-BSZjBSYbAABaAACGAACOAAAcAAAOAAHmBS5TBS4DBSrBBSqFBSjVAAA-BSpXBSmbAABaBSodAAAiAACGAAFgAAAwBS3FBSuVAAA-BS2XBS1hBSybAABaBS0dAAAiAACGAAB-AAFgAAAwAAAOBTFVBTEDBTDXBTCFBS_bAABGBTBdAAAiAACGAAAwAAHmAAAOAAA8AAAMBZnHBVQnBUJjBTMVAAE8BTgLBTVJBTQDAAH0BTSTAAIUBTUFAACAAAA-BTfNBTYXAAFOBTeTBTbDAADyBTdFAACAAAHiAAGsAAAIBUIXBUBhBTyTBTlDAADyBTnFAACABTxbBTqdAAA0BTwNBTtBAAB-BTvJAABUAAAAAAAEAABgBT0FAACABUADBT_bBT4dAAByBT-NBT7BAAB-BT9JAAHUAAA8AAAEAAC0AAA-BUHRBUEBAAAeBUGFAACAAACqAAHEAAD4BUrXBUqNBUXDBUOdAAByBUQTAADyBUSJAAHUBUWLBUVVAABQAAF4AACoBUbFBUaLAAGUAACoBUpJBUeTAABUBUkhBUjLBUiVAABQAAA-AACoBUoRBUnBAAAeAACSAAFYAAE2AAAIBU3TBU2VBUvDAADyBUxFAABqBU1JBU0LAAA8AACoAAE2AACOBVPJBVOVBU7FAABqBVNDBVMNBU_dAAGGBVFRBVCBAAAeBVELAAB4AACoBVLbBVKBBVJLAAB4AACoAAGoAAA0AAAIAAG0AACOAAGsBZmNBXlJBWoLBVdXBVWDAAHUBVYTAABUBVaFAAGUBVcVAABQAAA-BVvTBVgVAAA8BViFAADIBVujBVphBVmBAADcBVoRAADkAAAkBVtBBVsRAAAeAACKAADiAACOBWnbBWCDBVzVAAB4BWBjBV2FAAAABV8BBV5hAADaBV7RAAAeAACKBWARBV_hAADsAADiAAAkAACOBWWVBWNRBWGBAAAeBWIFAABqBWMhBWLjAABsAAG0AAD-BWVBBWQFAABqBWUhBWTjAAE4AAG0AACKAAAYBWmjBWfBBWeFBWbRAAAeBWdhAACSAACKAAA-BWlFBWkRBWjhAAD6AAD-AAAYAAA-AACOAAFqBXSXBWrDAAHUBXLbBXKjBWvTAABUBW9hBW2BBWzFAACSBW1VAAE4AAA-BW8RBW5FAAD6BW7VAABsAAA-AAAYBXFBBXARAAAeBXEVBXDFAABqAAGiAAGaBXJFBXIVAABqAAGkAAB0AABwBXRFBXOVAABqBXQTAABUAAC0AABgBXkVBXVFAABqBXdBBXcjBXZRAAAeBXbhAAE4AACKAABwBXjhBXijBXhRAABsAAGmAABwAAB0AAD4BY1TBXoDAADyBYSFBYBLBX2BBXtXAAGUBXvVAABqBX1jBXyRAAAeBX0hAACSAACKAACOBYAhBX5XAAGUBX_RBX8VAABqBX-jAAD6AACOAAFmAAE6BYDVAABqBYRjBYMhBYLXBYIBAACSBYKRAAD6AAFkAAD4BYQBBYPRAAAeAAGaAAE6AABwBY0LBYzjBYmVBYdhBYYXAABQBYaBAAE4BYcRAABsAAFmBYlBBYkbBYhXAABQBYjRAAAeAACKAACsAAE6BYyXBYthBYqBAAGWBYsRAAFQAAAkBYxBBYwRAAAeAAGYAAE6AAHiAAE2AAAABZlXBZMLBY5VAABQBZLjBZChBY9FAAGUBY_BAAGWBZBRAAFQAAAkBZKRBZFBAAAeBZJDBZIFAAGUAAHgAAE6AAFEAAF4BZkjBZZhBZYVBZRFAABqBZXbBZUBAAE4BZWRAABsAABcAACsAAA8BZjRBZcBAAAeBZiFBZhDBZgVAABqAAA8AAE6AAB0AAFEAABwAAGsAAAIBfzNBdEXBbZLBagJBZtTAABUBaFDBZwFAAAABaEjBZznAAFOBZ7hBZ2VAABQBZ4BAADaBZ6RAAFQAAAkBaDBBZ-RAAGqBaCbBaBVAABQAAGKAAHOAAB-AACwBaHVAABQBafjBaURBaLnAAFOBaTbBaOhAAFQBaSBBaRFAAFUAAA-AAB-AAAyBaebBaXnAAFOBadhBacBBabFAACSAAA-AAAYAAHcAAAyAAF2BasnBajjAAFOBarDBaoTBanFAABeAACwBaqVAABQAAF4AAAOBbYDBbDTBawFAABeBbCjBa5hBa0BAAH6Ba2VAABQBa4RAAFQAAAkBbBBBbAbBa9RAAAYBa_VAABQAAGKAACsAAB-AACABbFVAABQBbXjBbQhBbPbBbOFBbLBAACSBbNRAAFQAAAQAAFGAACsBbWRBbVBBbUFAAFUAAFGAAB-AAFEAAF4AAAOBcPJBcOjBb5hBbuVBbfnAAE8BbjDBbiFAABEAAAwBbtbBbsFBbnBAACSBbpTAABUBbrRAABsAAAYAAAwAAAyBbwTAABUBb4FBb3DBb0RAAGyBb2BAACSAAAsAAC6AAAwBcNBBb8TAABUBcERBb_DAAGqBcDVBcCFAAAkAAAwAAC6BcMVBcLDBcKbBcJFAABEAAAwAAHOAAHcAAHEAADGAACoBdDjBdCbBcthBcgVBcfFBcWnAAE8BceDBcZTAAA-BcbBAACSBcdRAABsAAAQAAAOAAAwBcsTBcrDBcmBBclFAACSAAAwBcqRBcpFAAFYAAAwAAAsAAAOAAA8BdBBBc6TBc5DBcydAAA0Bc0RAAAYBc4VBc3FAAA-AAAwAAHEAAAOBdAVBc_RBc-FAAAkAAAwAAFEAAA8AADGAACsAACoBecTBeLLBd0BBdjDBdUVBdLJAAA8BdNFAAA-BdTjBdQhAAECBdSRAAAYAACKAACwBdijBdbJBdYRAAAYBdahAADaAACKBdhFBdehAACSBdgRAAAYAACKAADUAACOBdzJBdmVAAA8BdyjBdpnAAIUBdxFBdsRAABcBdwbBdvhAACSAACKAAAyAADUAACOAAAOBeKRBeJhBeAjBd5JAADkBd7VAABsBd_DBd-FAAFYAADUAAAOBeIFBeHVBeEJAAA8BeGDAAA-AAAOAACOAACwAADGAAAaBebVBeajBeVBBeUFBeRhAACSBeTRAAAkAACKAAAwBeZRBeYhAABsAADGAAAaAACoAAD4BfyJBfdVBe-RBevjBeihAABsBeuBBepDBemLAAFkBeoFAAAkAAAwBetbBesdAABKAAEAAAAyAADGBe9FBeyBAAAkBe8hBe7bBe2dAABKBe6DBe5LAAAAAACoAAEAAAFqAADGAACwBfcBBfbbBfQDBfJFBfELAAAABfIjBfHhAACSAACKAACoBfPjBfOLBfNhAADaAACKAAAwAACwBfahBfVjBfUdAABKAAEABfZFBfYdAABKAAEAAACwAACKAAFqAAAaBfxLBfiDBfhFAAAAAADUBfwjBfvbBfoBBfndAABKAAEABfuRBfthBfsdAABKAAEAAADGAAAYAAAyAACOAAD4AAGsAAAICUOlCARPBskfBmFHBf6NAAAIBiqXBhTTBf-JAAGsBgUVBgBLAAD4BgRDBgEjAACOBgGbAAAyBgOBBgJRAAAYBgLhAADGBgNdAAEAAABKBgQdAAEAAABKBgTFAADUAAAABg0RBgXBAAAaBgZbAAFqBglDBgchAACKBgijBgfFAACwBghdAAEAAABKBgkdAAEAAABKBgtFBgojAACwBgqLAAAwBgshAACKAADaBgzLBgwjAACoBgyhAACKAACSAAAABhEjBg3FAACwBhDBBg6hAADGBg8bAAFqBhCdBg_DAAEABhBLAACoAAAAAABKAAAkBhShBhHBAADGBhNDBhKbAAAyBhMdAAEAAABKBhRLBhQFAAAwAAAkAAFkAABsBhlLBhWVAAD4BhYjAACoBheBBhbRAAAaBhdhAADGAABsBhgFAAAwBhkhBhjRAACKAAAkAACSBh9BBhoRAAAaBhqhAADGBh0jBhtFAACwBhvVAACOBhzJBhyDAAAOAAA-AAA8Bh8JBh7VBh4DAAAOBh6FAADUAAFYAABsAADkBiPDBiAJAAAOBiOVBiDjAACOBiNnBiGFAADUBiMRBiJbAAAyBiLhAACKAACSAABcAAIUAAA8BifVBiSjAACOBiaJBiVFAADUBiZhBiYRAACKAAAYAACSBieRBidhAACKAADaAAAYBipJBioFBijjAACwBinhBimRAACKAAAYAAECAAA-AAA8BkWLBjhJBiujAACoBiwbAACsBjGhBizBAADGBi7TBi2VAAA8Bi4RAAFEBi6FAAAwAAAkBi9DAAAOBjFdBjERBjBVAAHEBjDFAAAwAAA-AAAYAAA0BjUVBjJTAAA8BjLDAAAOBjRBBjORAAAsBjQFAAAwAAFYBjTFAAAwAACSBjWFAAAwBjgnBjZDAAAOBjfTBjeBBjdRAAAQAABsAACSAAA-AAE8BjjjAACoBj5hBjmBAADGBj4TBjxRBjqVAAHEBjsDAAHcBjubAAHOBjwFAAAwAABEBj3DBj0VAAC6Bj2FAAAwAAAkAAGqAABUBkFVBkETBj9FAAAwBj_DAAC6BkDRBkCBAAAsAACSAAGyAABUBkVnBkSDBkJbAAAyBkLFAAAwBkRBBkQTBkPRAAAYAABsAABUAACSBkUFAAAwAABEAAE8BlQJBlFnBkaDAAAOBkwTBkvVBkejAAF4BkmhBkhRAAFEBkjBAAB-BklFAAFGAAFUBkobAACsBkqFAAFGBkuBBktRAAAQAAFQAACSAABQBlEFBkzjAACABk9hBk2BAAB-Bk4bAACsBk8RBk7VAAGKAABQAAAYBlDBBlCVBlBRAAAkAAFQAABQAAH6AABeBlPjBlIDAAAOBlMTBlLVAAF4AABQBlOFAACwAABeAAFOBmETBltDBlsVBlVjAAF2BlhRBlYbAAAyBlgnBlbhAAHcBldBAAAYBlfFAAA-AACSAAFOBlrnBlkbAAAyBlqhBlnBAAB-BlpFAAA-AAFUAAFQAAFOAABQBmDFBlwjAACwBmCnBl7hBl0BAAB-Bl6RBl3bAAHOBl5VAAGKAABQAAGqBmBVBmABBl_RAAAkAAFQAADaAABQAAFOAAAAAABUBqdnBmINAAAIBoKJBm7TBmMXAAGsBmmLBmPjAABwBmbhBmSRAAFEBmaBBmVFAAB0BmXDAAE6BmZVAAA8AABqAAAeBmdVAAA8BmlFBmgbAACsBmkBBmjRAABcAABsAAE4AABqBm6VBmpjAAF4BmzhBmsRAAFEBmyBBmvDAAE6BmxFAAHgAAGUAAAeBm5FBm4BBm3RAAAkAAFQAAGWAAGUAABQBoJDBngFBm_LAAAABnBjAAE2BnPVBnEXAAHiBnKhBnHBAAE6BnJRAAGYAAAeBnOBBnNRAAAkAAFQAAGWBnZhBnSBAAE6BnUbAACsBnYXBnXRAACKAAAeAABQBnfXBneBBndRAAFmAABsAAE4AABQBnyLBnxVBnkjAABwBnqhBnnBAAE6BnpRAAGaAAAeBnsXAAD4BnwBBnvRAAFkAAD6AACSAABqBn-BBn1hAAE6Bn9XBn4RAAFmBn8VBn7jAACOAAD6AABqAAGUBoIXBoHVBoCjAACOBoGRBoFhAACKAACSAAAeAABqAAGUAADyBpILBofXBoOVAAD4BoeFBoXBBoShAAB0BoUjAABwBoWRAAGmAABsBoZjAABwBodRBochAACKAAE4AAAeAABqBpHDBoobBojFAABgBonVBomTAAC0AABUAABqBoqjAABwBpGTBo5hBoyBBovFAAB0BoxVAAGkAABqBo4RBo1VAAGaBo3FAAGiAABqAAAeBpBBBo8RAAAYBpAFBo_VAAA-AABsAAD6BpFFBpEVAAA-AAE4AACSAABUAAHUBqUXBqDTBpMbAAFqBpyDBpfVBpQjAACOBpYBBpTFAAA-BpVRAAAYBpXhAAD-AAD6BpaFAAA-BpeRBpdhAACKAACSAAAeBppRBpiBAAAYBpoFBplhAACKBpnjAAG0AAE4AABqBpxBBpwFBpthAAD-BpvjAAG0AABsAABqAAAeBqCVBp1jAACOBqBFBp8BBp5RAAAkBp7hAADiAADsBqAhBp_RAACKAAAeAADaAAAAAAB4BqTVBqSFBqHjAACOBqNhBqKBAADiBqMRAACKAAAeBqRBBqQRAAAkAADkAADcAADIAAA8BqcDBqbTBqaFBqZVAAA-AABQAAGUAABUAAHUBrljBrEXBq5TBqiJAAGsBqkVAACOBq4FBqnDAAG0BqpNAAAIBq3dBqyRBqtbAAA0BqvBAAGoBqxLAACoAAB4Bq2BBq1LAACoAAB4AAAeAAGGAABqBq7VAACOBrDDBrCFBq_JAAE2BrBLAACoAAA8AABqAADyBrGNAAAIBraDBrXFBrKJAAE2BrWTBrRhBrORAAFYBrQBAACSAAAeBrTLAACoBrVVAAA-AABQAABUBrZLAACoAAGUBrkdBrjTBriJBrfLAACoBrhVAAF4AABQAAHUAADyAAByBsjVBsQLBrpXAAD4BrxhBrsRAAHEBrwBBrvFAACqAACAAAAeBsBTBsAFBr1DAAA-Br3bAAC0Br_dBr6NAAAEBr-BBr9JAAA8AAHUAAB-AAByAACABsPDBsOFBsFbAABgBsNdBsINAAAEBsMBBsLJAAAAAABUAAB-AAA0AACAAADyBscJBsTNAAAIBsbXBsWTAAGsBsaDBsZFAAHiAACAAADyAAFOBsiDBshTBsgFAAA-AACAAAIUAAH0AAE8Bz8nBxNHBsoNAAAMBugJBtTLBs4TBstVAAA8BsvDAAAOBsxXAAHmBszFAAAwBs3bBs2dAACGAAAiAABGBs6DAAAOBtIBBs9FAAAwBtHVBtAXAAFgBtChAAB-BtGbBtFdAACGAAAiAABaAAA-BtKFAAAwBtSVBtNXAAFgBtRbBtQdAACGAAAiAABaAAA-Bt5XBtWTAAHmBtYDAAAOBt0VBtpBBtcRAAAcBtidBtfjAACOBthbAACGAABaBtoFBtlhAAB-BtnjAACAAAFMAABkBtrjAACOBtzRBtuhAACKBtydBtxFAABoAACSAAIKAAAYBt4dBt3bAACGAABaAAEiBt7DAAAOBufdBuQTBuPVBuAjAAHoBuIRBuDhAAGwBuFFAAFGBuHBAAAQAACSBuKFAAFGBuOBBuNbAACGAAFSAAFUAABQBueFBubBBuUhAAB-BuaVBuXRAAAkBuZbAACGAABaAABQBudbAACGAABaAABeAAAiBv2LBvXXBukVAAFgBumFAAAwBu-BBu1DBuqRAAAcBushAAB-BuydBuvTAAB8BuxbAACCAABaBu0jAABwAABsBu3RAAAcBu9TBu8bBu7dAAA0AABMAABGAAA-BvODBvFdBvCTAAB8BvEbAACCAABaBvNRBvMTBvJhAACKBvLjAABwAACSAAIEAAAkBvWRBvVTBvUbBvTdAAA0AABMAABGAAA-AAAkBv1TBviDBvbVAAC6BvdFAAAwBvhbBvgdAACCAAAiAACiBvkFAAAwBv0VBvtBBvohAAB-BvqjAABwBvsRAAAsAAGyBvzRBvwhAAGaBvyjAABwAACSAAGqAABEAABUBw2XBwRdBwKVBv7jAACOBv9FAABoBwJDBwATAAB8BwEBBwDbAACCAABaBwIRBwHbAACCAABaAABcAAAABwQTBwNDAAB8BwPbAAA0AABOAAA8Bw1VBwgRBwVBAAAcBwXjAACOBwZhAACKBwfDBweTBwdFAAA-AACSAAIEAADaBw0TBwrDBwkjAACOBwqhBwnBAAB-BwpFAAA-AAFIAAFMBwzBBwyFBwvhAAB-BwxjAACAAAFMAAAAAAIIAAIEAAEiBxMdBxLbBw6DAACCBxKFBxJVBw-jAACABxEhBxBBAAB-BxDRAAGKAAGqBxIBBxHRAAAkAAFQAADaAABQAAAAAACiAAAiBxPNAAAMBzHXByKTBxTJAAHmBxlVBxeDBxXFAAA-BxZLAAFgBxddBxcbAAA0AAIkAAACBxkdBxhjAACOBxjbAAA0AAAyAABWBx3DBx2FBxvBBxqRAAAYBxshAAD-BxujAAG0AABsBxxjAAG0Bx1RBx0hAACKAAE4AAAeAABqByJLByIFByBBBx8RAAGmByAbBx_dAAA0AABWAAAyByHRByGbByFdAAA0AABWAAAyAAAeAABqAAB4ByqVByNLAAFgBypDBygFByRjAACOByTJAAHkByZRByYbByXdAAA4AAIEAABaByfBByedBydbAAA4AABaAAIEAAAeByoJByndBykjAACOBymbAACGAABaAAACAADIAADyBzGFBzFDBy-LBy1BBywJAAAABy0bByzdAAGgAAIEAABaBy3JAAAABy9RBy8bBy7dAAGgAAIEAABaAAAeBzEJBzDdBzCbAACGAABaAAEiAAA8AADyAABqBz7dBzcJBzLbAACGBzbDBzUFBzPLAAAABzTTBzSVAAA-AABQAABaBzaVBzZLBzYTAAA8AABaAAGUAABqAAAyBz6DBzzLBzybBzhFAAGgBzxVBzwTBzphBzmBAACkBzoRAAGaAAAeBzrjAABwBzvBBzuRAAAYAAD6AACSAABUAABqAACiBz5FBz4TBz3VAAA-AABQAABUAAGUAAHUAAAiB7eHB4TjB1oNB0rXB0CVAACOB0EFAACYB0WBB0LDB0IhAACWB0KRAAAuAAD8B0VbB0ORAAAuB0QLAACMB0UJB0TTAABUAAA-AAAAAABGB0iTB0ZDAADEB0hbB0cJAABUB0gRB0fhAACKAAE-AAAkAABGB0qbB0pDB0mJAAAOB0oLAACMAAA8AAA-AABaB1ndB08bB0vDAAF0B0xLAACMB03TB00JAABKB02FAACYAAAAB05FAACYB07JAABKAAAAB1ShB0_LAACMB1JJB1ITB1DDAAAOB1FBAACWB1HRAADmAAD2AABaB1LFAACYB1RVB1OBAACWB1QRAABsAAISAABOB1mTB1dDB1WVAAJOB1YFAACYB1cBB1bRAAAYAAD8AAE-B1fFAACYB1lVB1iJAAEmB1kLAACMAAAAAABGAABaAAAiB3OXB1rVAACOB2jTB2GRB15BB1wLAAFyB1yDAAAYB10FAAGoB14bB13dAAA0AAEiAABGB17hAACKB2FFB1-DAAG0B2ALAAAwB2EbB2DdAAA0AAEiAAB2AAE-B2UFB2JLAAAwB2LDAAG0B2TdB2ObAAA0B2SBB2RhAACSAAD8AAD2AAEiB2aDB2ZBB2YhAAD-AAD8AAAkB2ibB2ddAAA0B2hJB2gLAAHSAAEiAABMAABGB3NbB24BB2rLB2ohAAEeB2qRAAFyAAD8B23dB2wDB2vJAAAOAAA8B22FB2zRAAGoB21hAACSAAD8AAA-AAEiB3EDB27JAAAOB3DdB2-FAACmB3CRB3BhAACKAAE-AAAkAAIEB3MRB3LFB3ILAAAwB3KhAACKAABuAAA-AAAYAABaB4SdB37bB3mLB3TJAADMB3lTB3WVAAF8B3YFAAAwB3ehB3bBAAEeB3dRAAG8AAAkB3kBB3jDB3iRAAAYAAD8AABEAAE-AABUB36VB3pTAAF8B3tDB3sJAAAOAABUB31BB30FB3xhAACSB3zRAAAkAAD8AABeB35RB34hAABsAABuAAAYAABQB4RJB3-DAAAOB4QTB4LVB4GBB4DLAAA8B4FFAAFGAAFSB4ILAAA8B4KFAAFGAAFSB4PFB4OLAAAwAABQAABGAABaAACiAAAiB7dVB5iLB41TB4YDAAC6B4oBB4bRAAAsB4fXB4ehAAFeAAD8B4ndB4mhB4jbAAIwB4lFAAAwAAB6AAD8AAAiB4qFAAAwB40RB4zhB4uXAACKB4ydB4xbAAG8AAB6AAAiAACSAADOB5DXB48BB45RAAAsB47hAAFeAAD8B4-FAAAwB5CRB5BhAACKAACSAADOB5hdB5gbB5PBB5MhB5JJAAFwB5LNAACWAABUB5ORAAAsAAD8B5XDB5SFAAAwB5UJAAAOB5WNAAF0AABUB5fRB5ehB5bJAAHyB5dNAAE0AABUAABuAAAYAABaAAAiB6sJB6JNB52XB5nTAABUB5pDAAAOB5vBB5sRAAAuB5uhAACWAAD8B51bB50RB5zhAACKAABuAAAYAABaB6IdB55bAABKB57DAAAOB6BBB6ATB5_FAAFGAAB6AABaB6HRB6GTB6FFAAFGAAB6AABaAAD2AAAiB6rdB6MDAAAOB6cRB6bXB6UBB6RbAABiB6TFAAAkAAB6B6WhAACKB6aTB6ZFAAFGAACSAABuAAFOB6qhB6lBB6gbAAFwB6kFB6jTAAFGAABaAAB6B6pFB6oTAAFGAAAYAADOAAD8AAFKB7cTB7FXB62DB6xNAADEB61dB60bAAA0AAIOAAFKB7ABB6_FB66NAAICB6-dB69bAAA0AAIOAAFKAAAAB7ERB7DhAACKAADaAADSB7bNB7adB7LDB7KbAAF0AAIOB7TBB7SbB7PRAABIB7RhAACWAAD8AAIOB7ZRB7YbB7XhAAG8AADaAAIOAADSAAAiAAFOAAIUAAE8B-ADB87FB8KjB75XB7kTAAG0B7qRB7nBAAGoB7phAACKAAB-B74bB7tdAACmB7zNB7yBB7xhAACSAAD8AAAeB73BB72hAACSAAD8AAAeAABaB8JdB78bAACmB8ITB8DhB8ABAACSB8CRAAFYAAAeB8HBB8GRAAAYAAD8AAB-AABaAAAiB86VB8NTAAA-B8dXB8WRB8RBAAAkB8VbB8UhAACKAAB-AABaB8cbB8bhB8aBAADiAAAeAAD8AABaB85dB84bB8rLB8mBB8jhAACkB8lRAAAkAAD8B8qRB8phAAHKAAB-AAAeB8zhB8uBAACkB8yJB8xNAABKAAFOAAIUB83BB82RAAAkAAD8AAB-AABaAAAiAAE8B9_VB9-jB8_XAACOB99dB9eTB9PhB9KLB9FJAAA8B9HBAAECB9JRAABsAAAeB9MBAAECB9ORAABsAAAeB9ZLB9SJAAA8B9YBB9VNAACMB9XRAAAYAAD8AAB-B9dRB9cBAAAYAAB-AAD8B9sLB9rbB9mhB9jJAADMB9lNAACMAABUB9oJAADMB9qNAACMAABUAABaB98JB91RB9whAABsB90NB9zbAABKAABaAAGUB97BB96hB95NAACgAAGUAAD8AAAeAADIAAAiAACAAABqCAQTB_RdB_QbB-rjB-GVAAF8B-aRB-PJB-KhAAG8B-OFB-NBAAG-AAB-AABqB-ZFB-SXAAA0B-UBAAG-B-YLB-XNAACMAAHUAAB4AABqB-qFB-lJB-eLAADMB-kBB-hNAABKB-jXAAA0AABQAAAeB-pBB-ohAACSAAD8AAAeAABqB_PVB--LB-1hB-wRAAG8B-0BB-zFAAG6AACAAAAeB-9RB-4JAAA8B-8BB-7FAAAkAACAAAB-AAD8B_GhB_BRAAG8B_FFB_EBAAG6AAAeAACAB_OJB_NFB_KNAABKB_MXAAA0AAFOAACAAAH0AAE8AAAyCAPXB_6JB_lVB_WjAACOB_kFB_dBB_aLAAA8B_cNAABUAAFKB_jbB_gNAABUB_iLAAA8AAFKAAAyAACAB_5FB_wRB_phAACKB_vBB_sLAABcB_uNAABUAAEiAAB-B_4BB_3hB_0LAAHQB_2NAABUAAEiAAD8AAAeAABqCAONCABVB_-jAACOCAALAABQAAH0CANFCAMLCAHBCAGjAACMAAE8CALRCAKhAACKAAB-AAAeAAB4AABqAABWAAAiAADyCKVJCFKNCCrLCAWjAACMCB6VCAZTAAA8CA7DCAcFAAAACAqBCAfhAACgCAnHCAifAAAGCAknAAGICAmRAAFkAAD8CApRAAFkAAD6CA2HCAtfAAAGCAvnAAGICA1bCAyXAABQCA0dAABKAAAiAABaCA6RCA5hAAE0AACSAAAeCB5HCBaRCA_XAABQCBPdCBChAAE0CBIBCBFfAAIcCBHbAABKAABaCBKbAABKCBOFCBNfAAACAABaAACSCBZnCBSBAAAWCBUFAAASCBYbCBXfAAC4AAAiAAA0AAByCBubCBjFCBefAAC4CBgXAABQCBidAABKAAAiCBtBCBshCBnfAAC4CBpXAABQCBrdAABKAAAiAAFYAAAYCB4BCBzhCByfAADGAABaCB3nCB2FAAASAAFYAAD8AAAYAADyCCYFCB9DAAAACCTTCCAXAABUCCSnCCDHAAASCCJRCCGhAADmCCIBAABcAAE4CCRBCCObCCNhAACQAABsCCQhAACQAABsAAAeAAE8CCXHCCWnAAASAAE8AADyCCqHCCpnCCcDAAGICCoTCCjRCCghAADmCCiBAAAUAACSCCnBCCmhAAB-AABsAAAkAAA-AAE8AABqCFJVCD-TCCvjAAEmCDfFCDEHCCzfAAI8CDDnCC2DAAA-CC-RCC5hAADmCC7XAABUCC9dAAI-AAAiCDAdAAI-CDCXAABUAAAiAABwCDahCDHRAADmCDJXAABUCDTdCDSBCDNbAABKCDPDAAA-CDRnAAI4AABwAAAeCDVDAAA-CDZbCDYfAAC4AAAiAAFcCDeBCDdRAAAkAAFoAAEeCDzRCDihAADmCDyHCDxBCDmDAAAYCDufCDpXAAAaCDrbAAA2CDtnAAAUAABwCDwnAAAUAABwAACSAAAwCD9HCD8nCD3DAAGICD7BCD6hAAB-AAFoAAEGAABwAAAwCEqDCENHCECnAAGICEEfAAAGCEIXCEHjAACOAABwCEMdCELbAABKAABaAAAiCEpFCEQXAABECEWbCETdAABKCEVfAAC4AAAiCEodCEfBCEahAACgCEcRAAAkCEejAACeAAFoCEnRCEijAACeCEmhCElnAAGQAABwAAEeAAAeAAA0AAAwCFIHCFHFCE4jCEvXAACOCExnAACACE3dCE0fAACwCE2bAABKAABaAAByCFABCE_nCE8hAAB-CE-RAAAkAAFoAABwCFGhCFFRCFEnAAGKAABwAAAYAAGMAABmAADyAAAmCJELCJDXCGGTCFPjAAHSCFRVAAA8CFtFCFgRCFVBAABcCFXhAACKCFfHCFafAAHYCFedCFdnAAHaAAE8AAAEAAE4CFshCFjBAAHQCFrHCFmfAAHYCFqdCFpnAAHaAAE8AAAEAAAeAABsCF9RCF8HCF1fCFyBAAAaCF0hAACKAACSCF7nCF4hAACKCF6BAAAcAACSAAE8AABqCGFnCGEHCGDBCGChAAB-AABsAAAkAABqAAE8CHiDCGxbCGadCGLVAAA6CGNjAADMCGTBCGQhAACkCGSRAAFWAABsCGVFAAAACGZHCGYnAACCAAE8AABqCGwfCGdHAAAyCGvnCGgFAAAACGuVCGjjAACOCGpBCGmhAAB2CGoRAAFkAAD6CGtRCGshAACKAACSAAAeAABqAAAKAAAECHhdCHMVCG1jAACOCHBBCG4RAAFkCG6hAAFiCG8FAAAACHAHCG_fAACUAABaAAD6CHDFAAAACHHRCHGhAACKAACSCHLHCHKfAACUAABaAAAeCHOFAAAACHgHCHffCHYBCHTRAAAaCHVhAADGCHXjAAHAAABsCHajAAHACHeRCHdhAACKAACSAAAkAABaAABqAAEqCJCHCIbnCIEBCH7FCHwfCHpjAACACHrRAAAaCHthAAB-CHvVAADUAABsCHyRAAAcCH6dCH1VAABoCH3hAAB-CH5jAACAAABsAAAECIDVCH-RAAAcCIAjAACOCIChAAB-AAFYAAA-CISVCIHjAACOCIRRCIOFCILdAABoCINfAADUAAAECIQhAACKAACSAAAYCIaFCIVjAACACIZRCIYhAACKAAECAAAYAAA-CJBdCIwVCInRCIkBCIhfAAAaCIjbAAA6AABaCImhAACKAABuCIpbAAA6CIvfCIuBCIthAADGAAD8AAAYAABaCI8BCI3fCI0RAAAaCI2hAADGAAD8CI7bCI6jAADMAAE8AABaCJAhCI_RAACKAAAYAABuAAAKAADyAABSCKUXCKTVCJIjAACOCKEFCJpdCJghCJNBAADiCJPRAACKCJfHCJYDCJTTAAA-CJVbAAA4CJXfAADUAABaCJeTCJbbAAA0CJdfAADUAAD2AAAYAAAeCJkHCJjnAABoAABwCJoBCJnRAAAkAAFoAAEeCKDnCJ6hCJtBAADiCJvRAACKCJ1TCJ0fCJzHAADUAAAeAAAECJ5HCJ4fAADUAAAEAAAeCKCfCJ9HAADUCKBBCKARAAAkAAFoAAEeAAAEAAAKCKSnCKRHCKMBCKJRAAAcCKLhAAB-AAFoCKQRCKPhAACKAACSAAEGAAAwAABwAAAmAABSCUNTCQgDCMrXCLIVCKbjAACOCKdFAAA-CKjRCKghAACKCKiBAAAYAACSCLDLCKybCKtHCKodAAA0CKqfAAAyCKsNAABQAAAECKxBCKwhAAD-AAD6AAAeCK-nCK5HCK2dAAB8CK4NAABQAABKCK9BCK8hAAD-AAD6AAAeCLCBCLBhAAD-AAD8AADOCLHBCLGhAAD-AAFoAAEGCL-RCLhbCLMhAACKCLOBAAAYCLcHCLRdAAA0CLTfAAAyCLbLCLaNCLXFAABeCLZjAACMAACSAAAEAAAmCLgFCLfjAAG0AAE4AABqCL9LCLkhAACKCLmBAAAYCLyjCLpFAAG0CLxnCLsNAACMCLwdCLvHAAB8AABqAABKAAE-CL8nCL7HCL2dAAB8CL6NCL5FAAASAACSAABKAAE4AAE8AAAmCMqLCMTFCMCjAAG0CMSnCMNHCMGdAAB8CMINAAASCMMfCMLbAAAyAABKAAAECMRBCMQhAAD-AABsAAAeAAE8CMpHCMknCMXdAAB8CMjBCMahAAB-CMeNCMdjAACMAABsCMibCMhfAAAyAAAEAABKAAAkCMoBCMnhAAD-AAD8AAAkAABqAAAmCO_dCOQVCNRbCMwjAAF8CM-hCMzRAAG8CM1BAACkCM9HCM4FAAA-CM8LCM7NAAEuAABSAAEGAAAeCNAFAAA-CNKHCNFLCNENAAEuAABSCNJRCNIBAAAYAACSAAFoCNQLCNPRCNOBAAAYAACSAAD6AAAwCOPNCNuLCNdRCNWhAAE0CNYBAAAYCNajAACMCNcFAAA-AACSCNfjAACMCNhFAAA-CNpBCNkhAAJACNoHCNnfAAJGAACsAAD6CNtHCNsfAAJGAACsAAAeCNwFAAA-COOHCN_jCN6BCN1hAAECCN3RAAAYCN5fAAF2AACsCN-RCN9fAAF2AACsAAEGCOHBCOGnCODhAAB-COFRAAAYAAFoAABwCONRCOMhCOLfAAHcAACsAACSAAEGAAAwAABSCO-LCO9NCOUjAACMCOuhCOnHCOebCOZRAAG8CObBAACkCOdFAAEUAAAkCOmnCOhBAAB-COjFAAASCOlRAAH4AAAkAAE8COtFCOqRAAIaCOsBAACQAAAeAABqCO4HCO3nCOyFAAASCO2BCO1RAAAYAABsAACSAAE8CO8BCO7RAAAYAABsAAE4AABSAAAmCQfNCP0VCPfRCPMhCPLfCPGHAAHcCPIFAAA-CPKbAAHOAAIyAAAiCPenCPPFAAA-CPdfCPWHCPTjAAF2CPVBAAAYAACSCPYBAAAYCPcjCPbLAACMAAAwAACSAAAiAAByCPznCPoHCPnfCPkjAAF2CPmbAAAyAAIyAAAiCPyBCPrFAAA-CPxLCPuhAAJACPwjAACMAAD6AAAwAAAeAAByCQeLCQdnCQGHCQFfCQAhCP7RAAHcCP9BAAB-CP_FAAASAAAkCQCjAACMCQEbAAAyAAIyAAAiCQSBCQRFCQKhAACQCQQbCQNjAACMCQPRAAAYAABsAAIyAABqCQcRCQVjAACMCQbhCQabCQZfAAHOAAAiAAIyAAE4AAAeAAByAAAmAABSCUMHCS5FCR2XCRZVCQmfAADUCRCnCQ1RCQqBAAAcCQsjAACACQuhAACKCQwdAABoCQ0NCQzLAAASAADaAAAECQ3jAACACRBBCQ6hAAB-CQ8dAABoCRANCQ_LAAASAAFoAAAEAAFuCROBCRFjAACOCRNLCRINAABQCRMdCRLbAAA0AACsAAAEAABwCRYbCRRdAAA0CRXNCRULAABQCRWjAACOAABwAAAEAACsCRpRCRiBCRdfAAAaCRfnAAAcCRhjAAGoAAE8CRkhAACKCRojCRnnAACAAAGeAAHWCR1BCRwnCRtjAACACRvhAAB-AABsCR0jCRzhAACSAAD8AAE8AAFuCSMnCSLNCR6LAAASCSKVCSDBCR-hAAB-CSAjAACACSCRAAAkAAFoCSJRCSGjAACACSIhAAGKAADaAAFuAAAmAABSCS4dCSnjCSaBCSRfAACwCSZbCSUVAAF8CSYLCSXNAACMAABSAAAmAACsCSmRCSdfAACwCSlbCSgVAAF8CSkLCSjNAACMAABSAAAmAACsAAFuCS3LCS2VCS1NCSwBCStfAAACCSvbAAEuAACsCSybAAEuCS0fAAACAACsAABSAAE8AABwAAByCULVCTuRCTFXCS-jAACOCTEnCTBBAAAcCTDhAACKAACSAAHqCTfbCTMhCTJfAAHOCTLdAAG8AAAiCTanCTTjCTSNCTRLAACMAAAAAABSCTZBCTYNCTXLAAAWAAAAAABSAACSCTedCTdjAAF8AAHqAAByCTtdCTsLCTrNCTkjAACMCTqnCTnhAAE0CTpBAAAWAACSAAHqAABSAAAAAAIyCUKBCUFjCTyXAACOCT-dCT1bAAF8CT9fCT4hAADGCT8LCT7NAACMAABSAAAAAACsCUEbCUDnCUCfAAJIAAAiAAByAAIyCUJnCUIhAAB-AAFsAAHqAAFuAAAoAAAOAAAqC1KXCkhNCb2VCWfTCUUJAABUCUWLAABQCVUPCUdHCUaDAADECUcFAAICAAAACVBjCUgnAAIeCU4hCUpDCUkFAAA-CUmBAAECCUoRAABsAAAeCUxbCUwFCUtBAACSCUvRAABsAAAeAAAACU3FCU0BAACSCU2RAABsAAAeAAAACVARCU_BCU8DAAAYCU-FAAAkAAAAAAB-AADqCVLDCVEFAAA-CVKfCVHdAAAECVJbAAC-AADMAACwCVTfCVSnCVPdAAAECVRbAAC-AADMAAH0AAHACWADCVXFAAA-CV_HCVonCVbdAAB8CVdjAAJMCVjhCVibCVhfAAAyAACoAADMCVnBCVmRAAAYAAFoAACSCV4RCVrBAAAYCVzbCVufAAAyCVyhCVxjAABsAABwAAB0CV3fCV2dAAEAAACGAACsCV-hCV9jCV8BAAECAAEGAABwAADqAAAwCWSjCWRFCWQHCWFnAACACWLhCWIBAACSCWKRAABsAAFuCWPRCWOBAAAkAAGeAADqAAAOAAAACWeFCWdHCWcnCWbfCWYbAADwCWadAABoAADMAACoAABwAAAOAAAACZBRCWiLAABQCYQPCXpHCW-nCWndAAAKCWpjAAIeCWrFAAICCW1JCWuDAAAOCWwBAAAuCW0bCWzfAACsAACuAACmCW3BAAAuCW9bCW8DCW7fAAAyAAHGAAAAAADMCXWJCXBDAAAOCXDBAAAuCXNbCXMhCXHFAAICCXJfAACsCXLjAABsAACuAABuCXVhCXQFAAICCXUfCXTdAAAEAAIAAABaAABuCXojCXZBAAAuCXbFAAICCXdhAABsCXnDCXibCXhfAAAyAADKCXmfCXldAAAEAADAAABaAAAAAAIUCYPDCX8JCXtFAABECXvBAAGqCX1jCXynAAIeCX0hAABsAAB-CX7fCX4dAAAECX6bAACsAACyAACwCYGjCYFFCYAnAAIeCYCBAAAkCYEhAABsAAB-AADICYOFCYNfCYKdAAAECYMbAAHIAADMAAHGAADIAADyCZAJCYrDCYUFAABECYejCYXBAAGqCYdHCYanAAImCYchAABsAAB0AAAwCYqHCYjdCYifAABWAACoCYpbCYmBAAGqCYofAAAyAACoAAIWAAAwCY_FCY2jCY1HCYwnAACACYyBAAAkCY0hAABsAABuAADyCY4BAAAkCY-hCY9HCY8nAAGKAABwAADyAAGMAABmAAAqCa_hCacPCZzHCZYnCZHdAAAKCZJjAAIeCZLFAAICCZVDCZOBAAB-CZUbCZRJAAAOCZTLAABQAABcAAG-CZXBAAB-AAAYCZaFAAICCZcLAABQCZuJCZfDAAAOCZpbCZoBCZjdAABKCZlfAACsCZnjAAIMAACuAAAYCZtfCZsdAAAEAAIAAABaCZyjCZxBAAIMAABcAAIUCabDCaGFCZ3JAABECZ5LAABQCZ_jCZ8nAAIeCZ-BAACSAAAeCaFfCaCdAAAECaEbAAHIAADMAAHGCaQjCaJnAAIeCaLLAABQCaPJCaOBAAHCAAAeAADICaafCaTdAAAECaZbCaYBCaXnAAB2AACAAAAeAACyAACwAADyCa-JCavDCagLAABQCaiFAABECauHCapnCamdAAGGCaoBAAB-AAEGCatjCasBAAHCAAEGAABwAAAwCaxLAABQCa9FCa8HCa3jCa2BAACSAAAYCa7nCa6BAAB-AAAYAABwAADyAABmAAAqCb1nCbaPCbDdAAAKCbPHCbGjAAIeCbIFAAICCbObCbNDCbMfAAAyAAH8AAFYAAG8CbZbCbSjAAIeCbYfCbXDCbWFAAHIAAD6AADyAAH8AAG8Cb0JCbpDCbkHCbfdAAGGCbhLAABQCbjjAAImAAFoCbmLAABQCboFAABEAAAwCbrLAABQCbzfCbyjCbxHCbwFAACAAABmAADyAAFoAAH8AAAqAADqCguTCeNRCb6JAABUCc4DCcXHCb-PAADECcMnCcLLCcCdAAB8CcEhAAH4CcGFAABeCcIjAAH2CcKBAAAYAACSAAAmCcWjCcPBAAAYCcVLCcSFAABeCcUhAAFQAAEOAAAmAAEQCc3FCcaLAABeCcsjCcdBAAAYCcfhAAFYCclbCckfCcjPAAC-AAAmAADGCcrPCcqfCcpdAAAEAAIiAABOAAAmCc2nCc1fCc0PCcxdAAAECczbAAC-AADMAAAmAAEgAAEQAABqCd0PCdfHCc8BAAAuCdSjCdLFCdALAAAwCdIfCdDdAAAECdFbAAC-CdHhAAHMAACkCdKhAAHMAAIoCdRLCdOnAABwCdQhAAFQAAEOAAAACdenCddfCdWdAAAECdYbAAC-CdcFCdbLAAAwAADMAACmAAEgAAEQCdrjCdqLCdjnAABwCdpFCdmBAAFUCdohAAFQAAB-AABqAAB4CdzfCdynCdvdAAAECdxbAAC-AAF-AAEQAAEgCeMLCeLFCeAjCd_HCd6hAAFQCd8BAAFUCd-nAACAAAGeAAAOCeKnCeJHCeIfCeFBAAFUCeHhAAJEAAHWAAEgAAAOAAEQAAAoAAAmCf1nCfWPCeRdAAAKCetHCeUDAADECegFCeXjAACACeffCeaJAABUCecLAAAwCeebAAC-AADMAAEgCeobCejfAAC-CenhCemBAAB-AAAkAAH8CeshCerBAAB-AAAkAAHKCfVFCfEDCexLAABeCezJAABUCe9bCe2fAAC-Ce8hCe7BCe6jAACSAAEgAAAeAAH8CfDhCfCjCfBBAACSAAAeAADMAAHyCfObCfHfAAC-CfNhCfMBCfLjAACSAAEgAAAeAAH8CfUhCfTjCfSBAACSAAAeAAF-AAIGAABqCf0LCfnDCfkHCfbdAAB8CfdjAAH2CfjhCfgFAABeCfiBAAB-AAAkAABsCfmFAABeAABqCfpJAABUCfzFCfyHCftjAACACfxhCfwBAAB-AAFuAABsAAAOAAAoAAAmCgthCgsjCgRFCgGLCf7DAABeCgDHCf-PAAAwCgAJAABUCgCBAACSAAFuCgFBAACSAAAeCgQPCgJJAABUCgLBAACSCgPDCgOHAADEAAAeAAFkAAAmCgjPCgiHCgVDAADECgdbCgYJAABUCgcBCgbLAAEeAAAAAAAkCghfCggdAAAEAAEaAABGAABqCgrLCgmJAABUCgqDCgpBAAH6AAAkAAAoAAAmAAEQAADqCjgjCidFChuLChRRChEHCg1PAAAwChDJCg4DAAAACg6nAACACg8BAAFUChAbCg_hAAFQAABuChChAAFQAABuAAAqChQDChHJAAAAChPPChKnAABwChMBAAFUChOhAAFQAAB-AAAqAADyChbnChUHAACAChaDChXPAABwChZJAAAAAAAqAADyChthCheBAACSChsDChrHChmbChjJAAAAChlPAAAwAAAqChoJAAAAChqPAAAwAAAqAAAeAAAYAADqCicPCibJCiIDChznAAHqCh7RCh2HAAAOCh4BAAGqCh6hAAGyAAB-CiHhCiCbCh_HAAAOCiBBAACSAAAeCiEHAAAOCiGBAACSAAAeAADqCiaHCiLnAACACiVRCiOBAAAuCiSbCiRhAAHMAABuCiUhAAHMAABuCiZhCiYBAACSAAAYAADqAADyAAA8AAAmCjfDCjeHCi3JCionCijdAAGGCilLAAH0CinPAAAOAAAmCiyhCirPAAAOCixLCiuBAADaCiwRAAFQAAAkAAAmCi2RCi1BAAGqAAEOAADqCjdPCjObCi7dAAF0CjFBCjELCi_hAAEeCjBRAAAuCjDnAABwAADqAAA8CjNLCjInAABwCjMhCjLRAAFQAAAkAAEOAAA8CjcLCjRnAABwCjXhCjUBAAEeCjWRAAFQAAAkCjbRCjaBAAAuAAEOAADqAAA8AAAqAABqAAA-CkgnCkffCkIHCjxPCjmdAAAECjwbCjpDAAAyCjvFCjsLAAAwCjuJAACsAAA8AAA-AAF8Cj5DCj4JCj1dAABWCj3bAAAyAAF8AAAqCkHFCkGLCkBBCj-RAAFUCkAhAAB-AABsCkFhCkERAAJEAAAYAAECAAAmAAA-CkWPCkLdAAAECkVbCkUDCkTFCkQJAACsCkSLAABgAAA8AABqAADyAAF8CkeDCkdLCkcFCkbJAAAAAAAqAABqAAAmAADyAAEgAAEQCwzPCreJCoFnCmMHCknDAAAOClRTCkqdAACECk8LCktVAAA8CkvjAABwCkxFAAAwCk3RCk2bCk1fAACsAAEgAACmCk7hCk6BAAB-AAAkAABsClQjCk_VAAHoClJRClCBAAAQClEFAACAClIbClHfAACsAAEiAAEUClLFAACAClPBClOhAAB-AAE0AAAkAACMClxLClUFAAAwClWjAABwClwVCljbCladAAA6ClgRCldBAAAsClffAACsAACuClifAACsAACuClrRClqfClnBAAAsClpdAACIAACmAABaClvfCludAACIAACmAABaAAA-Cl1FCl0jAACAAACMCmFbCl8hCl5fAACsCl7dAACGAABkCmERCmDBCmAdAABiCmCfAACsAABkAACQAAIaCmLdCmKVCmJjAAHsAACMAAA-AAEUCnGTCmTVCmQLAAA8CmSjAAHoAACMCm1fCmWdAACECmkhCmZRAAGwCmjBCmcDAAGeCmiFCmfjAACSCmhLAAB0AACMAABqAAAeCm0FCmtjCmoLAABwCmsBCmrRAAGuAAE0AAEyCmzLCmyBCmxRAABcAABsAAE4AACMAABqCnFjCnEFCm9BCm6RAAGuCm8hAACSAAH8Cm_LAABwCnDhCnCdAACEAAEiAADGAABqAAEgCoEDCnNFCnKLAAAACnMjAAHqAACMCn1fCniBCnRbAACsCnhVCnajCnVRAAHeCnXLAABwCnZhAAGeAAEECngLCndRAAFkCnfdAACIAACyAACMAABqCn0VCnrjCnmLAABwCnqhCnpRAABsAAAeAACQCntbAACsCnzhCnyLCnxRAAGaAAAeAACMAACSAABqCoDjCoCVCn9RCn6BAAHeCn8hAABsAADGCoBhCoABAAGeAAAeAAH8AABqAACwAADyCqfVCpOLCoJTAAA8CorRCoWDCoNBAAFkCoPHAAAOCoRFAAAACoVhCoUjAABsAACAAAB-CoqHCoZBAAAsCojbCocfAACsCoeFAAAwCoihCohjAABsAACuAABuCophCoofCondAACIAAIAAABaAABuAADyCpNhCpEHCovDAAAOCo5bCo4BCozfAACsCo1jAAEeCo3FAAAwAACuAAAYCpDBCo8jAAEeCo-FAAAwCpCfCpBdAACIAACmAABaAAAYCpMDCpHFAAAACpLjCpKBAADaAAAeAACAAADyAADqCqKHCpvRCpaTCpTBAAAQCpVFAAFGCpZjCpYhAABsAACQAACMCpcDAAAOCpujCprBCpmbCphdAABiCpjFAAAkCplfAACsAABkCpqdCppfAABAAABaAAIACpthAABsAABuAACMCqJhCqIjCp3TCp0BAAIuCp2FAAFGAADQCp5DAAAOCqHBCqCbCp9dAAHuCp_FAACSCqBfAACsAABkCqGdCqFfAAHwAABaAAIAAAAYAACMAADqCqeFCqZhCqYjCqTDCqQRAABsCqSBAACSAAAeCqVBAACSCqXRAABsAAAeAACMCqdRCqcBAAAkAAB-AADqAAASCrdjCq6hCq5LCquFCqlDAAAACqnHAAAwCqtTCqqBAACSCqsRAADkAAAeAADyCq4HCqxDAAAOCq3TCq0BAAEeCq2RAADkAAAkAAA-AABqAAESCrcRCrVBCrMHCq_TAAAQCrHbCrCDAAAOCrGLCrFFAAAwAAA-AAESCrLdCrKfAABAAABaAAIACrUFCrTLCrQDAAAACrSTAABcAADyAAESAABqCrbFCraHCrZLAAAwAAESAAB-AAEOAADqAAEQCvuTCuZDCsoVCsHLCrkHAAC6CrmFAAA-Cr0jCrpnAABwCrvRCrsBAAAYCruhAABsAAB-CrzhCryBAAECAAAeAADqCsGfCr9RCr4bAAC0Cr6BAAAYCr8dAACIAABKCsFhCsEBCsBbAAC0CsDdAACIAABKAAAeAAD6AACwCsJFAAA-CsnjCscHCsNnAAJMCsXRCsQBAAAYCsUbCsThAABsAACQCsWhAABsAACQCsbhCsaBAAECAADQAADqCsihCsfBAAECCshRAABsAAAeCsmBCslRAAAYAAEEAACQAACMCt4nCs5HCssdAAB8Cs0LCsvjAABwCszfCsybAAAyAABKAAEgCs4fCs3bAAAyAABKAAEiCtRLCtQFCtHbCs-fAABgCtEBCtBRAAAYCtDhAAB0AAH8CtGjAABwAAEgCtPfCtMBCtLdAAGAAABKCtOdAAGAAABKAAC4AABqCtnfCtihCtZbCtWBAAB2CtYRAAIqAAAeCthjCtgFCtdBAACSCtfRAAFYAAAeAABqAACMCtmBCtlRAAAYAAE0AAEyCt3bCtyRCtrBAAAYCtxhCtwjCtvFAAFYAABqAACMAADGCt2hCt1dAAA0AAEiAAE0AABOCuYjCuJRCt8BAAAYCuILCuDFCuAHAAAwCuChAAFYAAB-CuHhCuGHAAEkAABqAAEOAAESCuXhCuWLCuRFCuOHAAAwCuQBAACSAAAeCuVHCuUBAAEeAAAkAABqAAESAADqAAEQCvXHCvALCuhnCueFAAAwCugjAABwAACeCu9VCu0RCulBAAAsCutbCuoFAAAwCushCurjAABsAACeAACgCuzhCuwFAAAwCuyjAABsAACeAACgCu8hCu7BCu4FAAAwCu6jAAEeAACeAADYAADqCu_FAAAwAAEWCvWFCvFnCvEjAACAAACMCvVVCvOBCvJRAAAkCvNhCvMjAACSAACMAADqCvUhCvTRCvSjAABsAACMAADYAACgAAESAAAACvtnCvsfCvjLCvgVCvdbAAC0CvfdAACIAABKCvijAABwAAGCCvrjCvqVCvnbAAJICvpdAAHsAABKAAB4AACMAAAGAAGICwyfCwxnCwMLCv_HCv0FAAAwCv2jAABwCv-DCv5bAAAyCv9VCv8dAACIAABKAAEmAACeCwBjAABwCwLDCwKFCwFbAABgCwJVCwIdAACIAABKAAEmAAC2AADyCwwVCwvjCwgHCwRFAACACwZBCwUdAAHsCwWhAAB-CwYRAAF6AADmCwfDCwcbAAAyCwedAAHsAABKAAAACwuFCwnhCwkBAACSCwmRAABsAAAeCwtDCwqbAAB6CwsdAAHsAABKAADyAADIAACMAAA8AADeAAC8Cz3JCywLCyvnCx6HCx5fCxIDCw7bAAAyCxBTCw-VAAA8CxAjAAH0AAEICxDjAAH0CxHVCxGdAACUAAEqAAEICxmTCxLVAAA8CxPFCxOjAACAAAEICxdhCxWbCxTRAAIqCxVBAAB-AAAkCxcjCxZBAAB-CxbRAADkAAAkAAEICxlBCxkRCxhbAAA2CxjdAABAAAEMAADuAAEKCxwFCxpjAACACxvVCxsdAABoCxubAAIkAAEqAAEICx4jCx3VCx0dAAHsCx2bAAIOAAEqAAA-AACaAAAICyufCyZVCx-TAAA8CyYDCyFbCyCFAAAACyEjAAIOAACYCyPBCyIFAAAACyOjCyLRAAFkCyNdAAHsAAEqAACYCyXdCyWhCyTjAAHsCyVFAAAAAACYAACWAAEqAADyCytjCysFCydDAAAACyrTCygbAAIOCymhCyjBAACSCylRAADkAAAeCyqBCypRAABcAADuAACWAADyAABqAAEIAAAIAAAMCz2VCz1jCz0nCzZHCy2FAACACzYfCzHTCy6DAAJMCzCBCy9RAAF6Cy_dAAHsCzBbAAJIAAEUCzEbAAJICzGdAAHsAAEUCzPBCzKdAAHsCzMhAAB-CzORAAF6AADuCzXDCzWRCzTbAAAyCzVdAAHsAAEqAAEGAABmAAAICzzFCzyfCzthCzkDCzfbAAB6CzhBAACSCzjRAABsAAAeCzsTCznbAAJICzpBAACSCzrRAABsAAAeAADyCzxBCzwRAAAkAADuAACWAAAIAAAwAAAMAACMAAAmC1JTC0mDC0lnC0kfC0BHCz-dAAB8C0AbAAAyAABKC0TVC0EFAAA-C0SjC0NhC0IbAAJIC0KBAAECC0MRAABsAAAeC0RBC0QRAAAYAADuAACWAACYC0fhC0eFC0djC0YbAAB6C0aBAACSC0cRAAFYAAAeAAEIAABqC0jBC0iRAAAYAADuAACWAAAIAAAMC1IfC1HnC1GHC01FC0yVC0tjAACAC0vbAADwC0xdAABoAABKC00jAACAAAEIC1FjC1EVC0_BC06RAAF6C08dAAHsC0-bAAJIAABKC1DhC1CRAABsAAFuAACgAAAoAACeAAAOAAAMAAAIAAAqC_mfC_lnC7MHC3VPC12DC1RJAAAOC1fLC1UbAAAyC1WjAABwC1eVC1ZTAAC6C1ddC1cNAAAEAABUAAA0AACOC1vTC1ibAAAyC1qVC1ljAAJMC1pNC1odAAAEAADMAACMC1uNC1tdAAAEAAA6AABQC11NC1ydAAAEC10bAAAyAAA0AABUC2SLC15FAAAwC17jAABwC2RTC2QVC2FRC2AbAAC0C2CBAAAsC2EhAAGaAACSC2HJAAA8C2PNC2KdAAAEC2OBC2NbAAC0AACmAAGoAACeAACOAAG0C3CJC23TC2gVC2XjAAHoC2ZFAAFGC2fNC2cdAAAEC2ebAACsAACmAACMC22NC2jdAAAEC2tRC2mbAACsC2oBAAAQC2sFC2rhAAGwAACkAAA4C21hC2wBAAB-C20FC2zbAACsAAFWAAAkAACKAABQC29NC26dAAAEC28bAACsAAA0C3BFC3AjAACAAACMAABeC3QNC3FdAAAEC3PFC3IjAACAC3OVC3NTC3MbAADwAADMAAHSAACOAAAAC3UFC3TjAACAAACMAAAAC7LNC4oDC3ZbAAAyC39dC3cJAABWC38TC3xVC3oRC3hhAAH4C3jBAAAYC3lFAAA-C3njAAJMAACSC3qjAAJMC3sFAAA-C3wBC3vhAAB-AACKAAGoC37jC30FAACAC34BC33LAAFKAAAmC36LAAFKAAAmAACOAAAqC4nTC4WVC4LRC4CjAAJMC4EBAAAYC4GFAAA-C4KJC4JhAAH4AACSAAIyC4VJC4OjAAJMC4QFAAA-C4UBC4ThAAB-AACKAAGoAAIyC4eRC4dJC4cjC4bLAAH0AAAmAACOAAIyC4mhC4lLC4kjC4jJAAH0AAIyAACOAAAmAACKAAA0C5aFC4rjAACAC5ZVC5MTC4_JC4wdAAI6C44RC4zBAAAkC41bAADwC43hAAGKAACkC46bAADwC4-hC49BAAB-AAFWAACKC5HhC5CbAADwC5ERAAGKC5GBAAB-AAFuC5LBC5KRAAAkAACKAAI0C5UhC5PRAAGKC5TJC5SBAAB-AAAYAAAqC5YBC5XRAAAkAACKAAD-AACOC6wTC6ZVC6GRC51JC5mdC5hjAAJKC5jBAABYC5lhAAI2AACSC5ujC5pbAAJIC5rhAABsC5tBAAF6AACkC50bC5xBAAA2C5zhAAIqAACSAACmC59BC54bAAA2C58dC57LAAIcAAAAAAIyC6FhC6AbAAIqC6EdC6DLAAJCAAAAAAIyAAI0C6UJC6PjC6KLAAA8C6OBC6NhAAB-AACKAAEGC6TBC6ShAAB-AACKAAGoC6YBC6XhAAB-AACKAAFuC6lBC6kJC6hRC6ebAAA2C6gdAABYAAA4C6jhAAB-AACKAAAoC6vJC6uRC6thC6qbAAIqC6sdAAI2AAA4AADiAAAkAAAoC7ABC6_VC6-jC69LC62RAAF6C64dAAFKC68bC67JAAIOAAAqAAA0AABmAAG0AAA-C7KJC7JjC7IRC7HVC7GhAABsAAD-AAA-AAAYAAG0AAAqAABSC9mPC8xjC7QLAABwC7-JC7nhC7UbAACsC7eDC7XFAAHqC7dVC7aBAAGeC7cRAABsAAAeAABqC7mTC7ldC7iNAAAEC7kVAAHoAABQAAFcAADyC71NC7qdAAAEC7sbAACsC70DC7zTC7yBC7xRAAAYAACKAAFaAAA0AAFcC79FC78VC75DAAHqC77TAAHoAADyAABQAAGUC8oNC8BdAAAEC8hDC8cTC8PVC8KhC8HBAAECC8JRAABsAAAeC8OBC8NRAAAYAACKAAFaC8VBC8UbC8TFAAB6AABqAAA6C8bhC8aFC8ZRAAFYAAAeAABqAAFaC8gFC8fbAAB6AAA0AADIC8nVC8mTC8lbAAJIAAFcAADyAAB4C8wDC8vFC8uTC8tVAAA-AABQAABUAAGUAAHUC9lFC9ehC9dVC9GLC89DC84bAABgC86BAAB0C88RAAGaAAAeC9FTC9ARAAGaC9CbAAC0C9EBAAB0AAAeAADyC9UTC9NbC9KRAAIqC9MBAAIsAAAeC9TNC9QdAAAEC9SDAAA-AAFcAACMC9cJC9XbAACsC9bdC9aNAAAEAACMAAA0AAHSAACOC9kBC9jRC9iVAAAkAACOAACKAAFaAAIYC_kNC_BVC-aTC-DRC94hC9tjAABsC93FC9wDAAA-C92JC9zdAAI2C91bAAIqAAFcAAAOAAIYC-CBC97FAAAkC-BLC9-JAAA8C-ADAAAYAAAOAAAwAAFaC-ZBC-YhC-PFC-IDAAA-C-OJC-LbAAIsC-NdAAI4AAFcAAAOC-XjC-SDAAECC-WJC-VLAAA8AAAwAAAOAAIYAACKAAAeC_ADC-_JC-wFC-rhC-kBC-hbAAB2C-jdAAGSAAA0C-qRC-nbAAGOC-pdAAGQAAA0AAAeC-vBC-uRAAAkAACKAAFaC--jC-9LC-4hC-1BAADaC-3RAABsAAAeC-6bAAIOC-8dAAFKAAA0AAAwAAIYAAAqAADyC_jLC_iFC_NDC_MjC_HbAAB6C_JJAAAAC_LdAAFKAAIyAACOC_XBC_WjC_VJC_SbAAIOC_UdAAFKAAFcAAAOAACOC_hhC_gJC_fTC_eRC_djAADkAACOAAAeAADyAAAOAAFaAABqAAAmAABSAAEcAAD0"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1023
