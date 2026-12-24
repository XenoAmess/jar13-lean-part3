module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1041

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1600, 960, 1472, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 130, 132, 136, 144, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [130], [68], [132], [65], [136], [513], [258], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨49260, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295002, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295104, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨816, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨924, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨296336, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨542096, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787856, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨938, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨788128, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2448, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨2720, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1622, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨2314, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨786540, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14601, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨12291, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨307289, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨553049, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2710, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨553833, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3264, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨50700, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨62729, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨554249, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1360, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨2572, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14905, ⟨[(0,6), (4,6), (1,7), (2,7), (2,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨1382, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨12341, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨774, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨1632, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨53257, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41104, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24656, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42694, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26118, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨42432, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41126, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24678, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨252416, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨428544, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196613, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨393312, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨327781, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨394502, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨328963, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨2618, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨393420, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨327881, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393302, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨327763, ⟨[(0,6), (1,6), (1,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨551168, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589833, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨172, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨41020, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589971, ⟨[(0,6), (1,6), (1,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589989, ⟨[(0,6), (2,6), (2,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨40970, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549008, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨551430, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1482, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨303184, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨27792, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨296202, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨630787, ⟨[(0,6), (1,6), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨27658, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨630837, ⟨[(0,6), (2,6), (1,7), (2,7), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨548874, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26160, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨37029, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38339, ⟨[(0,6), (1,6), (3,7), (4,7), (1,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨551472, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591299, ⟨[(0,6), (1,6), (3,7), (4,7), (1,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303206, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨295020, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨304384, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨36873, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20563, ⟨[(0,6), (1,6), (1,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨626688, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨27072, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨223939, ⟨[(0,6), (1,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨655372, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543328, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233484, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20681, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨209664, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨540762, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13061, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨39429, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41888, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨697088, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨2364, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543056, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22873, ⟨[(0,6), (4,6), (1,7), (3,7), (1,8), (4,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541532, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21333, ⟨[(0,6), (2,6), (1,7), (3,7), (1,8), (2,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨655520, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43526, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41740, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296460, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696326, ⟨[(1,6), (2,6), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3162, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨196659, ⟨[(0,6), (1,6), (1,7), (2,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨208944, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨329221, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨22021, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨363013, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673280, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨211466, ⟨[(1,6), (4,6), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨50848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨199177, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨198227, ⟨[(0,6), (1,6), (1,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨210512, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨211600, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨208902, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199315, ⟨[(0,6), (1,6), (1,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨3180, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨671840, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨658528, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42348, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541962, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237731, ⟨[(0,6), (1,6), (2,7), (4,7), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233632, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44134, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44112, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨679984, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨434224, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1740, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨23561, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨196777, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨25440, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21913, ⟨[(0,6), (4,6), (1,7), (4,7), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨303968, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨297568, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696368, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨43568, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨304688, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨304646, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨21813, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨240131, ⟨[(0,6), (1,6), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨236032, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198969, ⟨[(0,6), (4,6), (1,7), (2,7), (1,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨23699, ⟨[(0,6), (1,6), (1,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨23717, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨542118, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21763, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨631557, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592389, ⟨[(0,6), (2,6), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655510, ⟨[(1,6), (2,6), (1,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨604678, ⟨[(1,6), (2,6), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨247097, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (2,7), (1,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394544, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨2470, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨426896, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394064, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨428336, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426762, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40019, ⟨[(0,6), (1,6), (1,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13225, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨236630, ⟨[(1,6), (2,6), (1,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨236640, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37011, ⟨[(0,6), (1,6), (1,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789088, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50838, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788816, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788838, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360457, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨425996, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549792, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426042, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787878, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51808, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50746, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210272, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨13669, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨211360, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨14757, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨426144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657088, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656986, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13769, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨396300, ⟨[(2,6), (4,6), (3,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨13909, ⟨[(0,6), (2,6), (1,7), (3,7), (2,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨50442, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12441, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨416163, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352309, ⟨[(0,6), (2,6), (1,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨199075, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨22979, ⟨[(0,6), (1,6), (3,7), (4,7), (1,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨547075, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340048, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨197379, ⟨[(0,6), (1,6), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨197987, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨220320, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨224419, ⟨[(0,6), (1,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨50492, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨219840, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨354965, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨14997, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨353029, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨342726, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨330437, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨23237, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨352259, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨342464, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨341248, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨854275, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417840, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨548924, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330761, ⟨[(0,6), (4,6), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27708, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨361379, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15449, ⟨[(0,6), (4,6), (1,7), (3,7), (3,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨54179, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨212060, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨328547, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨21347, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨209052, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨417948, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨211212, ⟨[(2,6), (4,6), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨199785, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨223593, ⟨[(0,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨217184, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨20581, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨604416, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656138, ⟨[(1,6), (4,6), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50576, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786522, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361365, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54165, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨212074, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨343050, ⟨[(1,6), (4,6), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨37781, ⟨[(0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340070, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27242, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨328533, ⟨[(0,6), (2,6), (1,7), (3,7), (1,8), (2,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨209066, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨396448, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨864266, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (1,9), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24778, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨330917, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨343206, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨864422, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602278, ⟨[(1,6), (2,6), (2,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51536, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788118, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39221, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39171, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542220, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨864400, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787980, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352409, ⟨[(0,6), (4,6), (1,7), (4,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨26268, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨428294, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602256, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198345, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨329385, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨22185, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨341552, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨197529, ⟨[(0,6), (4,6), (1,7), (4,7), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨51798, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353193, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨418560, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨50026, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26282, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨340170, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨341510, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨362805, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210634, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨395968, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨329013, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨22067, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨329267, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨25548, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨55859, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363059, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210380, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨354873, ⟨[(0,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨330345, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨798809, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Br-fAX3bAJKJAAFPAABMAENLAB8NAAJlAACIAALdAABOAApVAAOXAAESAAWFAARDAAAAAATRAAA8AAVHAAB6AAAiAAYTAABIAAoHAAfhAAcDAACAAAeRAAA8AABGAAjBAAiZAACoAABcAAnnAAmjAAEmAABgAAFAAAA-ABPTAAsXAAEoAAuRAAAKAA-DAAxFAAAAAAzHAACAAA9jAA4hAA3nAAEmAAAaAA8BAA7ZAAAoAABcAAG-AAGGABOHABNnABCFAAB6ABIhABFZAACsABHBAAB2AAE8ABMBABLZAACoAABcAABoAAAaAAAiABlFABkjABTHAAB6ABdhABWDAAAAABYnAAEmABcRABbXAADCAAAaAAEKABfnAAEmABjBABiZAABEAABcAAB2AADkABpnABojAAEmAADkAB7HAB6jAB1BABuDAACAABwZAACoAB0RABzXAADCAAAaAABGAB5hAB4ZAADmAADqAADoAADkAAIMAC4XAB_TAAEoACHHACCRAADCACEFAAB6ACGDAACAAABGACZlACKVAADYACMjAAEWACYnACPRAADCACXDACUBACTFAAAAAAEYACWFAAAAAAEYAACGAAGAAC3nACcjAAEmAC2FACrBACgZAABEACiRAADCACkDAAAAACqVACndAAAuACphAACUAABcAACGAC1hACuRAADCAC0VACxZAACsACzdAAAuAAC4AADkAABuAABsAAASADkHAC7FAAB6ADLlAC-jAAEWADKVADBRAACmADDTAAEqADHBADGDAACAAABGADJDAACAAABGAAA0ADjnADOjAAEmADiTADRDAACAADhVADUdAACYADchADXBAAB2ADZRAAAKADbZAACsAAGUADgBADfZAACoAABcAABgAAA0AAI2AAASAEMVAD3lADoTAAEqADqjAAEWAD2FADxBADuRAACmADwDAAAAAAAiADzRAACmAD1DAAAAAAAiAAA-AELnAD6jAAEmAEKTAEJFAECBAD_DAAAAAEBRAAAKAAAiAEEdAACYAEGDAAAAAEIRAAAKAAAiAABsAAI2AAASAAA0AG9NAFoXAERVAAESAEvHAEUDAACAAEWRAADCAEYlAACIAEgFAEbTAAA-AEfjAEenAACyAAAYAADkAEunAEpBAEkZAACoAEoTAEnjAADKAABmAABGAEtTAEsjAADKAABmAABGAAFwAExRAADCAFTTAFSFAE1DAADWAFHhAE-ZAE5jAAEyAE7lAACIAE9nAACsAADUAFEBAFBjAABgAFDnAAFAAADUAFGdAABOAAE8AFPBAFKdAABOAFMlAACIAFOZAADAAABcAFRlAACIAABoAAB4AFnDAFWlAACIAFmnAFfBAFaZAAAoAFeFAFdjAADeAADkAAB4AFlhAFkFAFjjAADeAADkAAB4AAIcAAAYAAAWAGmHAFrlAACIAFtDAACAAGTVAFwRAAA8AGSFAFzdAABOAGDjAF8ZAF3hAAC2AF5BAACoAF7nAACyAAG4AGChAF_BAABgAGBnAACyAAGWAABcAGLBAGGZAACoAGKnAGJhAAB2AABcAADUAGRhAGQnAGPZAACsAAGOAADUAAGSAAFKAGlnAGkjAGXFAACyAGfBAGaZAACoAGeRAGdTAADGAAAeAAFKAGjRAGiTAADGAAAeAAFKAAH2AAAaAG8TAGplAACIAGxVAGwFAGtDAAAgAGvRAAA8AAAiAAB4AG7FAG6jAG5nAG2DAADeAG4RAADGAAAiAAAaAAH2AAB4AAAeAIdXAHuHAHbVAHClAADYAHEdAAAuAHajAHZnAHITAADKAHKDAACAAHSZAHNhAACsAHPBAACoAHRFAACyAABkAHUFAACyAHYBAHXRAADCAABGAAHaAAASAABiAHtTAHkjAHfFAAA-AHhRAADCAHjDAACAAABCAHmFAAA-AHsnAHpDAACAAHrRAADCAABCAADUAABIAIUnAIHTAHyjAADKAIGFAH9BAH2DAADWAH4RAADCAH8VAH7lAAAaAABiAACGAH_DAADWAIBRAADCAIFVAIElAAAaAABiAACGAAB4AITVAIKRAADCAIMlAAAaAISDAIRFAIQjAADeAABiAAB4AAAWAABIAIclAIXVAADYAIbTAIajAABeAADUAABIAAASAJJVAJITAI3HAIqFAIjlAADcAIpnAImdAAA2AIojAACyAABiAAASAI0RAItlAACmAIznAIwdAAD0AIyjAADGAABiAAASAI2DAACAAAFKAJHFAI-lAI7RAACmAI9DAAEsAAAiAJGjAJFnAJCDAADeAJERAADGAAAiAAASAABiAAB4AAAeAAA0APeRALdDAJOHAACAAJQXAADCAKeTAJtVAJUFAABGAJWlAACmAJgPAJZLAADEAJbNAABUAJfjAJenAADGAAAkAABiAJojAJjnAADGAJnNAJmLAABIAAB4AAASAJsLAJrNAABIAABsAAB4AJvFAABGAKBLAJ6jAJzPAADEAJ5NAJ2lAABiAJ4nAADGAAAaAAA0AKAlAJ9NAAEiAJ_PAADEAAA0AAGGAKXjAKOBAKFhAAGaAKNNAKMPAKJlAAAIAKLnAADGAAAaAAB4AAECAKWNAKVPAKSlAAAIAKUnAADGAAAaAAB4AAECAKdNAKcPAKblAAAIAAGGAAB4AAECAK4VAK3FAKsLAKjNAABCAKlPAABWAKnlAACmAKrjAKqnAADeAAASAAI2AKulAACmAKyNAKxPAABUAAAeAK2nAK1jAADeAABiAAFeAAA-ALcFALLLALEjAK9PAABWALDNALAlAABiALCnAADeAAAaAAA0ALGPAABWALKNALJlAACiAADkAAA0ALVjALOnAADeALUNALTPALSlAAAIAAAaAAAeAABIALbNALaPALZlAAAIAADkAAAeAABIAAA-ALfXAADCANBTAMCVALjlAACmALtNALmPAABUALoLAABIALsFALrHAADaAACOAAAAAL5HALwFAADaAL4LALzPAADEAL3nAL2jAADGAABwAAASAAAAAMBnAL8jAADGAMALAL_PAADEAACOAABiAAHiAMmHAMFFAADaAMlLAMIPAADEAMkNAMPjAMMlAABiAMOnAADGAAAaAMbBAManAMTZAACoAMVhAAB2AMXdAAEeAMZlAAEiAABcAAFCAMjnAMedAAEeAMiZAMhhAACsAABgAAE2AAFCAAA0AAAAANANAM_PAMqLAADEAMslAAAIAM-nAM9FAM2hAMxBAAE-AMzZAACsAM1dAAAEAAEaAM8BAM5ZAAC-AM7dAAAEAABcAAG-AAAAAAAaAACOAADgAOjVAOUPANFNAABUAN_LANmHANXBANKZAACoANSjANNlAACmANPhAAEcANRdAAD0AABcANUlAACmANWFAAB4AABwANhjANalAACmANghANdZAAEOANfdAAD0AACqAAByANjlAACmANlFAAB4AABwAN8nANpjAADUAN7FANyhANtZAACsANvBAAB-ANxdAAD0AACqAN6BAN1ZAACaAN3dAAD0AN5lAACmAABcAAD2AAA-AN-lAACmAAHiAOBlAACmAOTnAOSHAOLBAOGZAACoAOKjAOJFAACyAAAAAABiAORhAOQFAOPjAACyAABiAAAAAAByAABqAAFeAOiHAOhFAOYlAACmAOcNAObLAAEIAAAeAOgnAOfjAACyAAI2AAASAAAwAACOAPRNAPEPAOnlAAAIAO7HAO6jAOtLAOsnAADUAAAaAO1BAOwZAACoAO0FAOznAACyAAAaAAAAAO5FAO4nAACyAAAaAAAAAADkAPDFAPCjAPBLAPAnAADUAAAaAABqAADkAAA-APQLAPPFAPOHAPJlAACkAPNjAPMnAACyAAAaAADkAACOAAAwAAAeAPdHAPcLAPbPAPYjAPXFAAB4AAAgAPaFAAB4AAAgAAA0AABIAADgATYDAPhHAACAAQvFAQGXAPlTAADWAQFLAPyNAPpPAABWAPrVAAEQAPtlAACiAPxnAPwjAADeAADkAAAUAP0PAABWAQEVAP3lAADYAP9BAP8jAP7nAADeAAASAAFOAQDhAQCjAQBnAADeAAASAAFOAABuAAA8AAAKAQuPAQJLAABWAQdNAQcTAQNVAABQAQPlAAAIAQVBAQUjAQTnAADeAAAaAAFIAQbhAQajAQZnAADeAAAaAAFIAAG-AAAKAQnnAQgjAADeAQmVAQlTAQklAAEsAABiAAAKAAA8AQtTAQsVAQrlAAEsAAFiAAA8AAAKAAAcASpXASCTARTjAQ0lAABeAQ2nAADKARMPAQ5LAAAeARLNAREhAQ9dAAAEAQ_BAAEwARBVAAA0ARDZAAEyAAEuARKBARHdAAAEARJZAAAoAABcAAB2AAAkARSNARRVARQLAABIAAB4AAAUAAASARxLARqNARpnARYlAAEkARadAAC0ARkhARdBAACQARfPAAAeARhVAABIARjZAACsAAEgARoBARnZAAAoAABcAABgAACyARwVARtlAADYARvPAAAeAABsAAA8ASBnAR6lAR1VAAAaAR5PAR4NAAAIAAA8AAB4ASANAR_VAR-PAAA0AAB4AAFIAABiAACyAScVASbPASGlAADYASINAAA0ASaLASZjASShASNBAAEMASPZAAEOASRdAAAuAADSASYBASVdAAAuASXZAAAoAABcAAHyAAFOAAAKAAAMASoPASnNASglAAAIASmnASlLASkjAADUAADkAAAKAAIQAAA8AAAMATXPATWLATLnASujAADUAS2NASxlAAAIAS1VAS0TAABIAAA-AAGGATKTATJVATCBAS7hAACQAS9ZAAAoAS_dAADyATBlAAAYAABcATEdAADyATIZATHhAACsAABgAADOAAA8AAA-ATVjATOlAAF-ATUNATTVATSTAABIAAA-AAAaAAFiAACyAADIAAAcAW0HAVTFAT4lATlNATeLAACkATgPAAAIATkTATjXAAA-AAAcAAAKAT3VAToTAADcATqXAADYATsjAAFoATyBATxLATwPAAB4AAAcAAAKAT2LAT1PAAB4AAAcAAAKAAA8AUqVAUPTAT8XAAA-AT-dAAA2AUCNAUBPAAEYAAAcAUOnAUJBAUGhAAB2AUIZAACoAABcAUNZAUMhAACsAAByAACqAADMAUpLAUWNAUTPAAB4AUVXAAECAAAcAUYPAAB4AUoXAUhBAUcZAACoAUgjAUfnAACyAAASAAFOAUnhAUmjAUlnAACyAAASAAFOAAByAAAcAAAKAVSNAU9LAUuPAAB4AU8nAUxdAAACAU3BAU0hAAB2AU2ZAACoAABcAU7ZAU6hAACsAABoAAE8AAAUAVRjAVAnAACyAVQPAVJBAVEZAACoAVITAVHXAAA-AAAaAAAKAVPhAVMZAAC2AVOdAAAEAAE8AABoAAAUAAFIAAA8AWzLAWCNAVtPAVYlAAAIAVsTAVbVAABIAVddAAAEAVrjAVkhAVhBAAEcAVjZAAEOAAE8AVqBAVnXAAAeAVpZAACoAABcAABoAABmAABGAWBXAWATAVxlAAEkAVzVAABIAV_nAV2dAAC0AV6hAV5jAADKAABmAV-BAV9ZAACoAABcAABoAAAUAABGAAAcAWyVAWZXAWGlAADYAWYTAWXjAWKdAAAuAWQhAWNBAAD2AWPZAAEyAACqAWWBAWTPAAAeAWVZAACoAABcAAByAABwAABGAWxPAWwTAWrlAWejAADkAWmBAWhhAAFmAWjdAADyAWlnAAAYAADMAWodAADyAWqnAAAYAADMAWvnAWujAADUAABwAAFiAABGAAAcAAA8AAAAAX2PAXhNAXgXAXRTAW6LAAAeAW8lAAAIAW-VAAA0AXQjAXJhAXCZAAEyAXEdAAAEAXIBAXHFAABgAAAAAAE8AXPBAXMdAAAEAXOnAADKAAEKAABoAAFIAXTVAAA0AXVlAAAIAXfjAXeLAXZnAADUAXdFAXcdAAAEAAEKAABGAAAKAADkAAAiAX1XAX0VAXllAADYAXtTAXoLAAAeAXsnAXrjAADKAABiAAHiAXzjAXyLAXxnAADUAAHiAAAKAAFOAAA8AAAiAACOBMJdAveHAgXVAX8XAAAuAbcPAX_NAAAEAZJTAYCFAAA2AYELAADyAYqDAYHRAAGKAYZBAYKZAABKAYShAYNlAAFmAYPnAAB2AYRJAACOAAFiAYUJAACOAYYjAYXlAADkAAGYAADmAYhjAYclAADkAYeJAACOAYgnAADuAAFiAYphAYkJAACOAYoZAYnlAABcAABiAABEAABgAZIJAYtRAAHgAY7ZAYwBAABKAY2lAYzhAABcAY1jAADkAABgAY6hAY5nAACsAAFkAABkAZDhAZCBAY_lAAFmAZBnAAB2AAFkAAAoAZHlAZGjAADkAAD-AAHuAAAAAaPRAZMJAAHgAZODAAGKAZsZAZRBAABKAZfjAZYFAZVhAAC2AZXlAAFoAAByAZeLAZbhAAEOAZdlAAF-AAByAAAAAZnhAZilAABcAZmLAZlFAAB4AABwAABiAZrFAZqLAAB4AADiAABgAZ-FAZ1jAZwlAAFoAZ0BAZzhAABgAAGYAAAoAZ3LAAB4AZ9hAZ8BAZ7lAAFmAABiAAAoAADmAaIhAaHBAaGLAaDjAAEcAaFlAAFmAABwAAAAAAAoAaOLAaNjAaMlAAF-AAGYAAD-AAAAAa3ZAaSBAABKAaojAabFAaWLAAB4AaYlAAFoAaanAACyAAFeAajLAaehAAEOAaglAAF-AainAADUAAFAAanDAamJAACOAAAKAABGAauhAarlAABcAatnAACsAADKAa2DAa1FAayJAACOAa0LAAB4AAAKAABgAAGaAbNjAbAFAa7LAAB4Aa9nAACyAa_lAAFoAAFeAbMBAbHLAbEhAAEcAbGnAADUAAHcAbLDAbKJAACOAAAKAABGAAC-AbbhAbSBAbRnAAB2AADKAbaFAbVLAAB4AbZJAbYDAACOAAAoAAAKAAC-AAC6AdcTAbfFAAA2AcDDAbiRAAGKAcCJAblNAAFsAbnLAAF0Ab1BAbqZAABKAbwhAbtlAAFmAbvnAAB2AAASAb0jAbzlAADkAAG0AAF6Ab9hAb8ZAb5lAABcAb7nAACsAAASAAF8AcBjAcAlAADkAABkAABgAAAcAc1LAccZAcHBAABKAcPjAcKNAABIAcMlAADkAcOnAADuAAASAcbhAcYJAcTNAABIAcVlAABcAcXnAACsAAASAcanAACsAAFCAABgAckjAcfNAABIAchlAADkAcjnAADuAAASAc0hAcvJAcuBAcpNAABIAcrlAAFmActnAAB2AAASAAAoAczBAcynAAB2AAFCAAAoAAD-AdJZAc4BAABKAdEhAc7nAACsAc9lAABcAdDJAdCNAdBRAAA8AAFKAAASAAAAAdIjAdHnAADuAAB-AABgAdXhAdWBAdNnAAB2AdPlAAFmAdVJAdUNAdTRAAA8AAFKAAASAAAAAAAoAdbnAdajAADuAAD-AAICAe0RAdfDAAGKAeFFAeELAdjNAAACAd1BAdmZAABKAdujAdphAABgAdrJAAGiAdtlAAFoAAGYAd0lAdxhAAFmAdzJAAGiAAD8AAI2Ad7jAd4lAAFoAd6nAACyAAASAd9JAAGiAeDhAeCZAeBlAABcAAI2AAAoAAEAAAAeAezJAecBAeJZAABKAeRhAeQLAeNjAAFGAePnAAB2AADKAAAeAebnAeUNAAA8AealAeZLAeYjAAFIAAD-AAAeAAGsAAFEAeohAenZAegnAACsAemLAejNAAA8AellAABcAAASAAAeAAAoAeynAerNAAA8AexlAewjAevLAAFIAAAeAABgAAGuAAFAAAAwAfkZAe3BAABKAfjLAfKFAe7NAAACAfBjAe-lAAFoAfAnAACyAAASAfJlAfEhAABcAfIDAfHJAAAAAAAcAAGaAAI2AfWhAfVJAfQNAfPDAAFsAABGAfSlAABcAfUnAACsAAASAAAcAfiDAfbNAfaJAAFsAAAcAfhlAfgjAffJAAFuAAAcAABgAAGuAABGAAAeAgWJAf9DAfoNAAFsAf8LAfzjAfsFAAAAAfyBAfvhAADiAfxlAAFuAAG0AAC-Af7hAf6lAf3BAAFmAf5FAAAAAAC-AAI2AAC6AAAeAgVFAgKjAgBlAAFoAgDnAACyAgJNAgIBAgHLAAACAAAeAAAoAAASAgUhAgTLAgONAAACAgSBAgRlAAFmAAI2AAAoAAAeAAC6AABGAAAcAnpNAkGlAgbPAAAEAhfLAgeFAAACAg-DAghJAAAGAgnTAgkXAAEkAgmRAAIqAAAcAgvZAgqBAABKAgshAABcAgujAABiAABgAgxjAABiAg5hAg0BAAFmAg4XAg3RAAAiAAC-AAGoAg9XAg8RAAAiAAC6AAD8AhQTAhBXAAEkAhJZAhEBAABKAhGjAABiAhIhAABcAABgAhLjAABiAhPhAhOBAAFmAAAoAAD-AhYZAhTBAABKAhVjAABiAhXhAABcAABgAhajAABiAhehAhdBAAFmAAAoAAD-Ai5JAhiDAAAGAiIZAhlBAABKAh1jAhuXAhpTAABeAhrFAAFoAhtRAAIEAABGAhwFAAFoAh0TAhzRAAFOAAFKAAAeAh3hAABcAh_XAh6RAAIEAh-FAh9TAAA-AAGaAABgAiHFAiGTAiFRAiEnAADQAADUAAGSAAAeAABgAieXAiLRAAIEAiVFAiOjAAFoAiUBAiRhAAFmAiTTAAA-AAC6AAAoAidBAiYhAAFmAicjAibTAABeAABGAAD-AAAoAisFAihjAAFoAirBAikhAAFmAiqRAipTAionAADQAADUAAAeAAF6AAAoAiwhAivBAAFmAAAoAi4RAi3nAi2jAi1TAAFOAAAeAAD-AAICAAFKAjdZAi8BAABKAi-hAABcAjOjAjBFAAFoAjNDAjITAjFRAAFSAjHXAABeAAAcAjMXAjLRAAAiAAAKAAAeAAAAAjcDAjbFAjWTAjTRAABGAjVXAAA-AAAcAjaXAjZRAAAiAAAKAAAeAABgAADiAjzFAjgjAAFoAjyhAjjBAAFmAjrTAjqDAjnRAABGAjpXAAA-AAAcAAAoAjxXAjwDAjvRAAAiAAAKAAAoAAAeAADmAkFBAj2hAAFmAkEDAkDjAj-RAj7TAAFSAj9XAAAiAAAeAkCXAkBTAABeAAAKAAAcAADmAAAAAABEAlWZAkJBAABKAkjLAkMFAAACAkeTAkPXAAFyAkdnAkSjAAEEAkaDAkVJAAC8AkXPAAAEAkZRAAIqAAAcAkchAACsAABgAAAaAkijAkhhAAHYAADoAADkAklPAAAEAlLnAk-XAkvJAkqDAAC8AksRAADMAkuhAACsAABoAk3jAkyTAADKAk0FAACyAk2hAACsAADoAk5hAACsAk9DAk8RAAAiAAFIAADiAlKjAlBFAACyAlHDAlEJAAC8AlGhAACsAAH8AlJhAACsAAH8AAH2AlVXAlUTAlPFAAA-AlThAlSjAABaAADUAAB-AAAYAAAaAmWLAltTAlaXAAFyAlsnAljDAleJAAC8AlgRAAIqAliPAAAEAAAcAllFAAACAlnjAAEEAlrhAlqBAAB2AAAoAAD-AAAaAlvFAAACAmHDAlyJAAFsAl0PAAAEAmChAl9XAl4RAAAiAl8nAl7BAAB2AAC-AAAUAmBnAmABAAB2AAGoAAAaAmGnAmFjAAEEAADkAAIOAmVhAmUjAmLnAAEEAmNPAAAEAmTJAmSRAmRXAAIEAAAaAABGAAIGAADkAAIwAnAJAmZDAAFsAmpRAmcXAAIEAmePAAAEAmonAmjFAmijAACyAAH2AmnhAmmBAAB2AAAoAAH-AAAaAm_hAm0FAmzBAmujAABgAmwnAAB2AmyPAAAEAADUAAAoAm2PAAAEAm-TAm9XAm8jAm7BAAD2AAAoAABmAAFKAABGAAG2AnahAnDPAAAEAnPnAnMFAnHjAACyAnLTAnKXAAA-AAH2AADkAnOBAAB2AABEAnZTAnYRAnXXAnUDAAAiAnWFAAA-AAAAAAAaAAAUAAAYAncPAAAEAnonAnnjAngFAACyAnmTAnlRAnkDAAHeAAAAAAG2AAIgAADmAAIOArvlApGZAntBAABKAoVjAnwFAAFoAoCTAnzXAABeAoBPAn2LAAF-An8DAn5RAAFSAn7JAACOAAA8AoAJAn_RAAFMAABCAAAAAAA0AoULAoFPAAF-AoNJAoMXAoJDAAFuAoLRAAFQAABGAAA0AoTDAoSXAoRRAAAiAAA8AAA0AAAgAABIAoXhAABcAorLAoqFAobPAAB4AopXAoeTAAA-AokDAohJAAAAAojRAAAiAAA8AooJAonRAADIAAGaAAD4AAA0AABgAo5DAo4TAo3FAowXAAA-Ao2PAozJAACOAo1RAABGAAA8AAA0AABgAABIApFTApEFApDRAo-XAAA-ApCPApBJAAAMAADiAAA0AAGcAABgAABIAp2jApJFAAFoApdTApMXAABeApcPApPLAAF-ApVRApSDAAFSApUJAAFMAAAAApbBApaDApZJAACOAAA8AABCAAF4AAA0Ap1LApqJAphDAAFuAppBApkPAAF-ApoXApnRAAFQAABGAAA0AAAoAp0BAptPAAF-ApzXApyDApxRAAAiAAA8AAAgAAA0AAGIAABIAqwhAp5BAAFmAqXLAqWDAqHJAp-PAACOAqGXAqBTAABqAqDFAAAAAqFRAAAiAAC-AAA0AqVRAqOTAqLPAAAWAqNXAAAiAAA0AqQXAAAiAqUPAqTFAAB4AAGIAAA0AAA8AAAoAqvTAqkFAqbXAAA-AqjPAqiDAqfJAACOAqhRAABGAAA8AAAoAAA0AquDAqtRAqoXAAAiAqsPAqrJAACOAABEAAA0AAF4AAAoAABIAraLArHTAq4FAq1PAAB4Aq3XAAA-AAA0ArGDAq_JAq8XAABqAq-PAACOAAA0ArFRArCPAAAWArEXAAAiAAA0AAA8AAD-ArZJArQFArLPAAB4ArPXArORAADIAAC6AAA0ArYDArXRArUXAAAiArWPAACOAAA0AAC6AAD-AAD6AruRArtJArkPArfDAACOArjFAriTAAAMAABIAAD-ArsXArnDAAAiArrFArqTAAA-AABIAAD-AAA0AADmAAF2AuXTAsqXArzFAAA-AsJDAr2RAAAiAsIJAr5LAABqAsBBAr8ZAABKAsAhAr_jAAD2AABiAAG2AsHhAsGjAsFZAABaAAF4AABiAABkAAA8AsXhAsQjAsNZAABaAsPBAAD2AAAoAsWLAsVJAsURAAAKAABmAABwAABiAslLAsgJAsbRAAAKAsfBAseZAABKAAG2AABoAskZAsjBAABKAAByAAGYAspBAsoZAABKAAHuAABkAuWPAtfLAtGRAsvDAAAWAs7BAsyZAABKAs0FAAB4As2JAAAKAs6hAs5jAAEcAABwAAGYAs9FAAB4As_JAAAKAtFhAtEZAtDjAAEOAABwAAAoAAByAtenAtThAtKBAAB2AtMjAADUAtQDAtPJAACOAAA8AtSFAAB4AABmAtdZAtWBAABKAtcDAtZFAAB4AtbJAACOAAA8AABoAAG2AAAaAuBJAtiDAACOAtyBAtlZAABKAtxjAtsFAtphAABgAtrRAAAMAAG2AtwRAtvhAAIiAAHuAABCAABiAt4FAt3jAt2nAACyAAAaAABiAuARAt_hAt-nAt9ZAACsAAAoAAAaAABkAABCAuVRAuUjAuLBAuGZAABKAuKhAuJnAAB2AAAaAAGYAuPFAuOnAACyAAAaAuTDAuSnAAHeAAAaAAAAAABiAAA8AAA0AvdLAuyPAubFAAB4AunBAueZAABKAumjAuhhAAEcAulDAukJAACOAAGYAAIwAADkAuxhAuwjAurZAAEOAuvJAuuDAACOAAAoAAGIAADkAADoAvcnAu9ZAu2BAABKAu8jAu5FAACyAu7hAACsAADoAADkAvNhAvMjAvBFAACyAvDBAAB2AvLJAvKDAvJRAvIXAAAiAAA0AAC-AAAoAAGIAADkAvbJAvUFAvTRAvSXAADIAAA0AAG2AvaDAvZRAvYXAAAiAAA0AAG2AAIwAAGYAAASAABIA8cXAz1PAviNAAAEAvkVAAAuAx-TAwnjAvoLAAAeAwEhAvrZAABaAv1FAvuBAABgAv0DAvxJAAAwAvzRAABGAAA8AAAoAv9JAv4RAAAcAv8BAv7DAAEAAABCAAF4AwDBAwCDAwBRAAGaAAA8AAAAAABEAwGlAABeAwWJAwTFAwKDAAAwAwQBAwNZAADAAwPRAAAcAAG2AwSRAAAcAABoAwVnAADKAAAkAwgBAwfZAwaFAADAAweDAwdRAAIKAAA8AAAAAAGYAwmDAwlFAwkRAABGAAA8AABkAAByAwpLAAAeAxVFAxAJAw1BAwuZAADAAwwRAAAcAw0hAwzlAADsAABiAAF2Aw3DAAAwAw9hAw8ZAw7lAABcAABiAAAoAw_RAAAcAAGcAxMhAxLlAxEBAADsAxGZAABcAxKDAxJRAABGAAA8AAAoAABiAxUZAxPBAADAAxTDAxSRAABGAAA8AADiAADmAx9lAxshAxZZAABcAxjJAxcRAAAcAxiBAxhDAxgnAAB8AACyAABCAAF4AxrBAxqDAxpRAxonAAG4AACyAAA8AAAAAABEAx8BAx1RAxwJAAAcAx0DAxzZAAIKAADmAAAAAx7DAx6JAx5ZAAFcAAF2AAA8AABCAABgAABiAz0LAypjAyClAAF-AymFAyVJAyGDAAAAAyOBAyJZAACaAyLhAABgAyNRAAAcAAG2AyUZAyRhAAEOAyTRAAAcAABoAAAoAydhAyYBAABgAyaZAAEOAycnAADUAAJKAylZAygBAACaAykDAyjRAAFKAAA8AAByAAGYAyonAADUAAIQAzPFAy-JAytRAAAcAyvDAAAAAy5hAy0ZAyznAACsAAHeAy4BAy3nAAB-AAHeAAAoAy9BAy8ZAACaAAC6AAGaAzORAzBDAAFKAzJhAzInAzFZAACsAzHBAAB-AAAoAAGCAzNBAzMZAACaAAD6AAD4AAA8AzvDAzulAzbZAzUhAABcAzaBAzXRAAIKAzZJAAFcAAA8AABgAzlJAzeRAAAcAzkBAzjhAzinAAB8AACyAAC6AAC-AztBAzsRAzrhAzqnAAG4AACyAAD6AAA8AAGIAADkAzzJAzyRAAAcAABGAAAgAABIAz3VAAAuA4zNA2OLAz7TAAFyA0_JAz-RAAIEA0ejA0NhA0CZAAHYA0IFA0FBAABgA0HDAAAAAAAoA0MBA0LDAADiAABGAAC-A0PlAABiA0XFA0SDAAAAA0WBA0VZAAHaAAG2AABoA0dBA0cDA0bZAACqAAG2AABGAADoA0wFA0hDAAAAA0rhA0mZA0llAABcAADkA0qBA0plAABkAADkAAAoA0vBA0uZAAHaAAC6AAGaA0-DA05hA04lA01ZAABcA03BAAByAAC-AADkA09BA08ZAACqAAC6AABgAABGA1nZA1MjA1DhAAHYA1FnAAEEA1HlAABiA1LFA1KBAAHaAAB2AAIQA1cFA1PBAAHaA1ThA1SlAABcAADkA1bDA1aRA1ZlA1YnAAFkAAB2AADkAAIiAACOA1mnA1lRA1ghAACsA1kBA1jDAAGWAACOAABgAAAMAACyA1zjA1qnAAEEA1slAABiA1yhA1xFA1wBAABgAAGMAAIQAAIOA2BhA2ADA1_lA1-BA15FAABkA19RA18nAAG4AACyAAAMAAGMAADkAACOA2NFA2MBA2LlA2KDA2JRA2InAAFkAAIYAAC6AACOAADkAAGMAAHOA3mJA2RRAAIEA2_TA2ojA2dhA2WZAABaA2cFA2ZBAABgA2bDAAIkAAAoAAB4A2nFA2gDAAIkA2ilAABeA2mBA2lZAADAAAG2AABoAAB4A2-FA23hA2wBA2tZAADAA2vnAAFAAADUA2yDAAIkA22ZA21nAACsAADUAAAoA29BA26ZAADAA28DAAIkAAH0AAEcAAB4A3lDA3WBA3LlA3EhAAByA3KFA3HjAABwA3JZAACqAAC6AAB4A3VnA3OZAACqA3UhA3TFA3SjAABgAADkAAB4AAG2AAAYA3ehA3dZA3alAABcA3cnAACsAAAYAAFWA3kFA3jjA3ilAABwAAIcAAEcAAB4AAAWA4yFA4LhA34TA3vjA3sZAABaA3uBAABgAAGMA3zBA3ynAAFAAADUA33ZA32nAACsAADUAAGMA4KRA3_ZA38lAABcA3-nAACsAAAYA4JBA4CjAABgA4IlA4HDA4GnAAG4AADUAACOAADkAAGMAAAKA4jZA4UTA4PBAADAA4TjA4SnAADKAAB2AAEcA4aBA4ZRA4YDAAIKAACOAAAKA4iDA4hjA4glA4fRAAIWAAAKAAIcAAEcAACOA4xjA4slA4rDA4oTAABeA4qRAAIWAAAKAACOA4wnA4vTAADKAAIgAAIOAADmAAB4A65TA6OlA43jAABeA5XhA46ZAABcA5MBA49FAADsA5LLA5EJA5BDAAJCA5DRAAAKAACGA5KDA5JRA5InAAG4AACyAAA8AACOAAB4A5WRA5VJA5QLAAAKA5UFA5TDAABGAAAoAAB4AAGMAAGEA59BA5sFA5bZAADAA5nJA5iLA5fDAAAAA5hRAAAKAACGA5mDA5lRAABGAAF2AAH0A5rDA5qRAABGAAA8AACOA58LA51JA5wRAAAKA50DA5zZAAJAAAJEAACGA57DA56ZA55RAAIKAAA8AAHOAACOAAB4A6NLA6GJA6FFA6CDAAAAA6ERAAAKAACGAABgA6MDA6LFA6KRAABGAAA8AABgAACOAAEcA64nA6fhA6SjAADKA6eFA6VBAAFAA6bRA6YDAABGA6aZAACsAAAoA6dZAACsAAGEAABsA63BA6uZA6pDA6kRAAGWA6mFAADAA6ojAADKAABsA6rFAADAA6tjAADKAABsA6wjAADKA62DA61RA60FAABGAABsAAG2AAIuAABuAAASA8bFA7khA7jLA7QJA6_DAAAAA7PRA7GlA7DBAAIyA7FZAABcAAAoA7OjA7JBAABgA7NZA7MnAACsAAASAAAoAADkAACGA7iDA7hRA7YZA7VlAABcA7XnAACsAAASA7gBA7bjAABgA7flA7enAAG4AAGAAADkAAGMAAA8AACOAABIA8IjA71lA7uRA7pDAAIWA7tJA7sLAAFQAABIAACOA70DA7zJA7yLAAAAAABIAAA8AACGA8HBA8AJA7_LA76DAAAAA7-ZA79RAAIIAACGAAIuAABIA8GZA8FRA8EDAAIKAACOAAA8AAGYAABuA8aBA8ZLA8SJA8NDAAAAA8RZA8QRAAIIAACGAAI0A8YZA8XDA8WRAAIKAAA8AACOAAD6AABIAAIaAAEYBDwPA8fNAAAEBA9VA-qTA9hRA8kJAAHgA8mLAADyA9IlA8pjAADkA85FA8yhA8tBAADoA8vZAABcA8xDAABGAAAoA82BA81ZAADqAADmA84DAABGAADiA9BhA88ZAABcA9ABA8_DAABoAAAAAABEA9HBA9GDA9FZAAE8AADmAAAAAABgA9QDA9LFAABGA9PjA9OnAADuAAAkAABiA9gFA9ZBA9UZAADqA9YhA9XjAABgAABiAAGYA9fhA9enA9dZAACsAAAoAAHiAAByAAAAA9jLAADyA-NFA98BA9xlA9ohAADoA9wDA9rJAAFgA9tZAADqA9vjAADkAADmAAAiA97DA90JAAFgA92ZAADqA96hA95jAABgAABiAAGYAAAiA-MDA9_JAAFgA-LZA-GhA-DlAABcA-FnAACsAAFiA-KjA-JnAADuAAB2AAE0AAAmAAAiA-llA-QjAADkA-chA-TZAABcA-bBA-aDA-ZJA-YnAAB8AACyAADIAAAiAAAmA-kZA-jBA-iDA-hJAAFcAADIAAAiAABgAAHSA-pnA-ojAADuAABiAAAkA_6RA-tJAAHgA_TLA_AnA-_FA-yDAAE6A-4hA-1ZAACsA-3BAAB-AAAoA-6jAADUA--BA-9ZAACaAADwAAD2AAA-A_SjA_DlAAF-A_LZA_IBA_HFAACaAAA-A_KhAAEOAAB2A_RhA_QBA_PFAABgAAA-AAJKAAGYAADKA_5DA_qBA_flA_YhAABoA_eFA_bjAABmA_dZAAE8AADmAAA-A_pnA_iZAAE8A_ohA_nFA_mjAABgAABiAAA-AAGYAAFeA_yhA_xZA_ulAABcA_wnAACsAAFeAABAA_4FA_3lA_2jAABmAAD2AAJIAAA-AABqBA8FBAjjBAQLBAJZBAAhAAEOBAIDBADJAAAABAFnAADUBAHBAACaAAB2AAAiBALnAADUBAPBBAOhAABgAAHcAAAmBAiJBAhDBAUnAAFCBAaBBAXZAAFcBAZhAABgAAHcBAghBAfZBAelAABcAAFeAAAmAAB2AAAiAAAKBAxhBAwnBAnZAACsBAvBBAqLAAB-BAuJBAtDAAB8AAAiAAAKAAAmAADKBA7BBA6ZBA1LAACaBA5JBA4DAAFcAAAiAAAKAAC6AAD2AAA-BCdLBBEjBBBlAAF-BBDnAADUAAAaBB0FBBZJBBIDAAAABBYRBBLTAAAKBBThBBSnBBPZAACsBBRBAAB-AAAoAADKBBXBBBWZAACaAADwAAD2AAAiBBzDBBoZBBdBAACaBBjhBBglAABcBBinAACsAAAaBBnTBBmRAABGAAA8AAD2BByRBBrTAABGBBxhBBwnBBvBAAB-AAHEAADKAAD6AAA8AADgBCcTBCblBCGZBB5hAABcBCFBBCADBB9JAAFcBB_RAAHGAAA8BCEJBCDRAAAKAAAiAADgAABgBCQRBCJJAAAKBCPBBCODBCNhAAHCAAHIAADgAAHEBCahBCZBBCYDBCXJBCWnAAB8AACyAAA8AAAiAAAmAAHSAAGGAAA-BDvFBDuTBC_RBCiDAABGBC-JBCxBBCmZAAHmBCslBCpjAAFMBCrhAAHkAAHoBCwhBCvjAABgAABiAAHqBC5hBC4ZBC1lAABcBC3nAACsAAAaAAAoBC9lBC8jAAFMAAHUAAG-AADgBDThBDSJBDRDBDInBDFBAAB8BDHZAACsAAAmBDQjBDLBAABgBDPZBDOlAABcAAAaAAAmAAEGAAAiAAA8BDhBBDgJBDZZBDYDAAFcAAAiBDfjBDeDBDdnAAFCAAHcAAAiAAF2AAA8BDtlBDsjBDrZBDqDBDpJBDonAAFCAAB2AAA8AAAiAAAmAAHUAAG-AABIAAECBJaLBGvNBFOJBEfTBD2RAAAKBEeDBD5VAABIBELZBD8BAACqBEEhBD_jAAHYBEBFAAAABEDlAABcAAGGBEKlBEHjAABiBEJFAAAAAABgAAG-BEVlBEOjAABiBEQFAAAABEUhBETBAAByAAAmAAHSBEdhBEYFAAAABEcjBEbBAADiAAAmAAGGAAG2AAAiBE3jBE2FBEjDAAAABEtZBEmhAAHYBEoBAAHaBEqlAABiBEsnAAEEAAB2BE1BBEwlAABiBEyhAABgBE0nAAEEAAH4AAAoAAA-BFNFBE6DAAAABFMRBFFBBE-ZAAHaBFAVAAA8BFElBFDhAABkAADwAADkBFLhBFKZBFJnAACsAADKAAAoAAD2AAAiAAA-BGAZBFpjBFShAAHYBFoDBFdTBFWVAABIBFcRBFZBAAHMBFblAABiAAG-AAAcBFnFBFmRBFhVAABCBFjBAAHaBFllAABiAAG-AAAcAAA-AACOBF3TBF2DBF1RBFuBAAHMBFwFAABGBF0hBFznAACsAACyAABgAAAcAACOBF_FBF6BAAHaBF-hBF9nAACsAADKAAD2AAA-BGihBGhBBGQFBGFjAABgBGPRBGODBGJTAABGBGLVAABCBGNlAABkAADkAACOAAAcBGgTBGXjBGWRBGVDAAGaAACOAAAcBGfDBGaVAABIBGelBGdRAAHKAAAcAAGGAACOAAA-AAGMBGunBGljAAEEBGtTBGsDBGrFBGqRAABGAAAcAAHOAACOAAD8AAIYBH_JBH-VBHZTBG0RAAAKBHGZBHFDBG4BAAI6BG-hBG7lAABcBG9nAACsAAASBHElBHBjAADkBHDFAAAAAABgAABuAAAiBHYDBHRhBHQBBHLjAADiBHNFAAAABHPlAAI8AABsAAAmBHXlBHUjAADkBHWFAAAAAAHSAAG0AAAiBH9FBHcDAAAABHuhBHtRBHklBHhBAAI4BHjZAABcAAAoBHsjBHnBAABgBHrZBHqnAACsAAASAAAoAAI2AAAiBH8RBH3lBHyjAAFIBH2BBH1ZAAEuAADwAAD2BH7BBH6ZAAEuAAIuAABuAAAiAAA-AAA0BJZVBIulBIXTBIWDBIVRBIGjAADkBIOBBIJFAABGBILZAAE8BINhAABoAAHOBIQFAABGBIUhBITZAABcAAGMAABgAAAcAACOBItDBIsRBIjZBIchAABcBIeBAAE8BIiFBIhjAABmAAD2AAA-BIrBBImhAABoBIqjBIpFAABmAAA-AAD8AAGMAAAcAACOBJYnBJFZBI6TBI5DBI4RBI1BAAE8BI3hAACsAABuAAAcAACOBJEFBI9hAACsBJDBBJCRBJBDAAE8AACOAAAcAABuAAA-BJXhBJWRBJVDBJOTBJLjAADuBJNFAABGAABsBJUFBJTBBJSjAABgAAI2AAGMAAA-AACOAAAcAAGYAAASAAA0BMITBMHFBKuVBKRBBJ4jBJtDBJiRAABGBJkhAABgBJsJBJnNAAAgBJpZAADqBJrlAADkAAG0AAAcBJvlAADkBJxnAADuBJ3JBJ0ZAADqBJ2hAABgAAH4AACOBJ6ZAADqBKKhBJ9lAADoBKJNBKEDBKBJAAAgBKDRAABGAAAcBKIJBKHRAAA8AAAiAACOAABiBKQJBKPRBKODAABGAAH0AAF6AADmBKphBKkZBKVlAABcBKXnAACsBKjNBKeDBKbJAAAgBKdRAABGAAAcBKiJBKhRAAA8AAAiAACOAAASBKoDBKnRAABGAAAmAAAoBKtjBKsnAADuAAB2AAEcBMGNBLXhBLERBKzDAABGBLDJBK6lBK3BAAHyBK5ZAABcAAAoBLCjBK9BAABgBLBZBLAnAACsAAAaAAAoAAH2AACOBLWJBLVDBLMlBLJBAAByBLLZAABcAAAmBLUjBLPBAABgBLTZBLSnAACsAAAaAAAmAAH2AAAiAAAcBLrRBLaDAABGBLkBBLjJBLeZAADSBLilBLhjAAFOAAH0AAHqAACOBLqjBLpJBLolAAFOAAG-AACOAAEcBL7ZBLyBBLxJBLwDAACqAAAiAAAcBL6jBL5DBL4lBL3JAABwAAAcAAG-AAAiAAEcBMFBBMElBMDJBMCjBMBDAABwAAAiAAF6AAAcAAG2AAAmAAA0AAB4AAAeBh7JBYCRBRhDBNulBMfHBMQNAAAGBMYjBMTTAAFSBMVLAAFuBMXVAACMAABIBMaXAAAiBMcPAACOBMeVAACMAAA0BNJPBMiVAAAOBM2TBMlXAAAcBMnjAAFMBMvBBMqFAABGBMsNAAAIBMuLAAAKAAECBMxFAABGBMzNAAAIBM1LAAAKAAECBM4XAAAcBNAnBM7NAAAIBM_LBM-FAAAAAAA-AABIBNIjBNHFBNELAAAABNGNAAAIAABIAAA-AADKBNbLBNMTAAAKBNSVBNPXAADYBNRFAAAAAAA-BNUFAAAABNaXBNZnBNYNAAFiAAEYAAIMAAA-BNtFBNijBNfTAABGBNhXAAIWAAAeBNkTAABGBNsXBNnVAADYBNrnBNqNAAFiAABIAADUAAAeAAB4BPAPBNxXAAAcBObTBN0HAACOBN2FAABGBN4LAAAKBOKNBN7VAAA8BODBBOCnBN_hAAB8BOBZAAFcAABcAAAaBOJhBOInBOHZAACsAAEaAAAaAAG-BOajBORBBOOhAAGaBOQZAAFcAABcBOZhBOYVBOXZBOWnAACsAAAkAAHaAAECAABkAABiBO1nBOeHAACOBO0FBOhLAAAABOthBOkBAAB8BOqVBOnNAAA8BOpjAAFCAABiBOsjAAFCAADkBOvjAAFCBOzNBOyVAAA8AADkAABiAAA-BO_VBO4NAAA8BO-LBO7HAACOBO9FAAAAAAA-AAC0AAAaBQSLBPDTAAAKBPvVBPGNAAA8BPcXBPJHAAAiBPTBBPMFAAAABPSjBPPZAAIKBPRhAADiAABcAABsBPbhBPWFAAAABPanBPZZAACsAAC4AAASAABuBPeFAAAABPujBPnBBPihAADiBPmHBPlZAACoAABcAAA-BPthBPsZBPrnAACsAAASAAGwAAGuAAI2BPxFAAAABQBHBP0XAAAiBQAnBP7BBP4hAAB2BP6ZAACoAABcBP_hBP-ZAACsAADqAADoAAAaBQRnBQQXBQLBBQGZAAIKBQKjBQJhAADiAABcAADkBQPhBQOZAACsAADqAADoAAA-AAIMBRCNBQVVAAA8BQtTBQcXBQZHAAAiBQbFAABGAAB4BQsjBQfFAABGBQlBBQkHBQjnAAHeAAAaAAB4BQrhBQqHBQpnAAHeAAAaAAB4AAH8AAH2BRBXBQwHAAAiBRAnBQ7BBQ0ZAAIKBQ6FBQ5hBQ4jAABgAADkAABcAAB4BQ_hBQ-ZAACsAAIeAAIcAAAYAAAeBRgjBRLTBRGFAABGBRKHBRJnAAHeAAASAAB4BRfXBROHAAAiBReFBRVBBRSZAAIKBRUhAABgAABcBRdhBRcVBRbZBRanAACsAAASAAC4AABIAABuAAB4AAAeAABiBUdlBR-PBRlVAAAOBRzTBRojAAFMBRqXAAAcBRyHBRtFAAAMBRvNAAAIBRxLAAAKAABYAACSBR9FBR6HBR3LAAB4BR5NAAAIAABIBR8XAAAcAACSAABSBT-HBStXBSWFBSDjAAFoBSFLAADIBSHVAADYBSVnBSQBBSLhAAB2BSNNAAFiBSPTAAA-AABIBSSNAAFiBSUTAAA-AABIAADUBScjBSZTAABeBSbVAADYAABSBSeVAADYBSsTBShLAAAKBSrnBSoBBSlhAAB2BSnNAAFiAABYBSqNAAFiAABYAADUAABSBTPTBSwLAAAKBS2jBSzFAAFoBS1NAAFOAABYBTCBBS5hAAFmBS_NBS8VAAA8BS-ZAACoAAGeBTBZAACoAAHYBTIVBTFFAADcBTHNAAA8AABYBTOZBTNnBTMhAACsAAGgAADUAAAoBTlFBTSjAAFoBTkLBTVNAACkBTdBBTYhAAFmBTcVBTbZAACoAAGkAAA0BTjnBTiZBThhAACsAACwAAAoAADKAAAeBT9nBTyBBTphAAB2BTxVBTwLBTtjAAFIBTvZAACoAAD-AAAeAABSBT8ZBT7VBT6LBT3jAAFIBT5hAACsAABgAAAeAABSAAAoAACEBUQLBUJXBUINBUDTAAAKBUFVAAA8BUHnAAFiAACWAAH6BULTAAAKBUPVBUONAAA8AAH6AACSBUcNBUTVAAA8BUbTBUWjAAFOBUanBUZXAAFiAACSAACWAAIsAAH6BWhHBVkFBU1LBUiPAAB4BUkXAADIBUwnBUrhBUoBAAB2BUqZAACsAAAoBUvBBUuZAACoAABcAAGyBU0VBUzNAAA8AAASAAAaBVZjBVETBU9BBU6hAABgBU8ZAACoAABcBU_XAAA-BVDZBVChAAC2AAGyAAAoBVGnAACyBVUNBVJVAAA8BVPBBVOPBVNXAAAcAAAaAAAYBVTPBVSXAAAcAAAaAAAYBVYXBVXPAAAcAAASAAC0BVjNBVcVAAA8BViTBVfXAAA-BVhPAAAMAAH2AADkAABiBWchBWLTBVoLAAAKBWKNBV5BBVsnAAB2BVyPBVvXAAAcBVxVAAA8AAAaBV4jBV1XAAD2BV3VAAA8AAAaAADUBV7VAAA8BWFXBWEZBV_jAAEyBWBPAAAcBWDnAACsAADUAAAoBWJZBWInAACsAAAaAAAoAABYBWbVBWONAAA8BWaLBWVnBWSBAAB2BWUZAACsAAAoBWZXBWYPAAAcAAASAACEAABYAABSBWgZBWfBAACoAAGyAABcBYBnBXYhBW9PBWmXAAAcBW8VBWxLBWqTAAAKBWsZAACsBWwBBWvFAAB-AAA-AAAoBWzNAAA8BW7FBW2ZAACsBW6BBW5jAABgAABiAAAoAABYAACSBXXNBXAVAAA8BXMTBXLXBXEZAACsBXKBBXHFAAFABXJLAAAKAAB4AAAoAACSBXWFBXVLBXQZAACsBXUBBXTjAABgAADkAAAoAAIsAABSAAH6BYABBX_ZBXsPBXdXAAAcBXrVBXkLBXhTAAAKBXjFAACaAAA-BXmNAAA8BXqFBXpTAAHsAAHwAABYAACSBX-NBXvVAAA8BX3TBX2XBXzFAADABX1LAAAKAAB4AACSBX9XBX8FBX7LAAIIAAIsAABSAACSAAH6AABcAAGyAACWBd0DBZXlBYeNBYHHAAAGBYLXBYKVAADYAAD0BYdnBYOPAAAIBYWLBYRFAAAABYVTBYUVAABIAAD0AAA-BYcFBYbTBYaVAAAgAAD0AAAeAAB4AAB0BYoXBYlTBYijAABeBYkVAADYAAD0BYnVAADYAAD0BZWPBY_LBYsHAACOBY-nBYvjAADUBY3BBYyFAAAABY0hAAB8BY2ZAAFcAAHSBY5FAAAABY9ZBY8hAACsAABgAAAmAAB0BZVnBZCHAACOBZUVBZTTBZMBBZHhAAB8BZJjAADkBZLZAAFcAAHYBZOjAADkBZSZBZRhAACsAAHWAAAmAAEeAAD0AAB0AACuBb_TBasXBZvPBZcLAAAeBZeFAAAwBZiNBZhVAAA0AAD0BZujBZpBBZmhAAEABZoZAAFcAABcBZtZBZshAAEyAABkAAHaAABiBaPHBZyLAABqBaKjBZ_hBZ2BAAD2BZ4FAAA-BZ6ZAAEyBZ-NBZ9VAADgAAD0AAHaBaBFAAA-BaJVBaENAADgBaIBBaHZAACoAABcAABkAAD0BaONBaNVAADgAAD0AABiBaXNBaWVBaTFAAAgBaVLAABIAAB4AAD0BarnBaihBabjAADKBahFBaeBAAFABagZAACsAAC4AABsBaqZBanFBamBAADAAABuBapjAADKAABsAABcAAASBb-VBbXNBbWnBaxFAAAgBbFhBa6BBa1PAAB8Ba3HAAB2Ba5LAABIAAB4Ba8LAABIBbCHBa_PAACOBbBZAACsAAF8BbEZAACsAAAmBbVZBbMPBbJjAAGABbLBAAFcAABgBbSHBbPBAACoBbRjAAGCAABgBbULAABIAAB4AABcAAB0Bb9PBb8nBbrLBbcFAAAABbkhBbfBAAB8BbhZAACsBbjHAACOAAAmBbqZBbnBAAFcBbpjAADUAABgAABcBb1ZBbuBAAFcBb0jBbxFAAFCBbzhAACsAABkAABiBb7hBb4BAAB8Bb6HAACOAAAmAABcAAB0AACuAAD0BdzVBcgPBcfjBcQLBcFFAAAABcLBBcIhAADiBcKZAAFcAABcBcPhBcOZAAEOAAC-AAGqBceNBcTXAAA0BcdnBcWFAAFCBcaBBcZHAACOAAA-BccHAACOAAA-AAB0AAEeAAIoBdcLBdHXBc0NBczjBcshBcnBAADiBcpFAAAABcrZAAFaAAC-BcuFAAAABcyBBcxZAAFUAABcAAGqAAIoBc2FAAAABdGHBc_BBc6ZAACoBc-hBc9jAADiAAIoAABcBdFhBdEZBdDnAACsAAASAAC-AAGqAAI-BdbNBdKFAAAABdUhBdTnBdQBBdPHAAB2AAA-BdSZAACsAAC-AAB0BdaBBdZZBdYHAACoAAA-AABcAAGqAACuBdyNBdxXBdgHAADgBdqBBdpjBdkZAAFUBdoFBdnhAABgAABcAAB4AAIoBdwhBdvZBdunAACsAAFqAAFWAAImAAAeAAEeAAD0Bh6VBg1XBd4lAADYBfsTBezNBekhBeFjBd-nAADKBeEHBeBBAAD2BeDZAAEyAAAoAACWBeXHBeIFAAA-BeKLAABIBeQBBeNnAAB2BePPAAA0AADUBeSPAAA0BeWZBeVnAACsAADUAAAoBejnBeaLAABIBecZAACsBeiBBefFAAFABehPAAA0AAB4AAAoAACWBeyZBexBBeoHAACoBeqLAABIBewnBetPAAA0BevFAADAAAB4AACWAAGyAABcBfRZBfEHBe3FAAA-BfDLBfAhBe7jAAEyBe9nAACsBe_PAAAeAAASBfCBAACoAAGyAABYBfQnBfHhAACsBfPPBfKLAAAeBfOBBfNFAADAAABYAAGyAAH6AACWBfrhBfgHBffBBfWjAAD2BfeLBfZFAAA-BfbPAAAeBfdnAAB2AAASAABiAAAoBfqPBfjLAAAeBfpnBfoBBfnFAAFAAABYAAAoAACWAAH6AABcBgUNBgFhBgEjBf5LBfyZAAFaBf4BBf1HAAHUBf3nAAEGAACWAAAoBgDFBgAHBf9BAABgBf_ZAAC2AAAoBgCPAAA0AAAWAABGAAIoBgTBBgSZBgJHAACoBgLPAAA0BgRnBgQLBgPjAAEGAAIoAAAWAACWAABcAAGyBg0LBgnhBggHBgfFBgejBgbBAABgBgdZAAC2AAAoAAIoAABGBgmPBgljBgknAADUAACWAAIoAAH6BgzBBgsHBgrZAACoAABcBgyPBgxjBgwnAADUAACWAAIoAAH6AAGyAAEeBhdTBhcHBhPlBg6FAADcBhKPBg9NAAAIBhJLBhAjAADkBhGBBhDhAAFmBhFZAACoAAD-BhInAAAYAAB0AABYBhOLBhNNAABIAACuAAFKBhbnBhWhBhTBAAB2BhVZAACsAAAoBhaZBhZBAACoAAGyAABcAAB0AAAiBh5nBh4HBh3FBhijAACyBhyhBhlBAAB2BhtNBhslBhpLAAAkBhrPAAAIAAAeAAIoBhxLBhwPAAB4AACuAAEeBh2ZBh1BAACoAAGaAAC6AABGAAAiAAB0AAD0Br9NBmUPBh_lAAAIBkVLBi6VBiDXAAA0BiFTAABIBitnBichBiNBBiKFAAB-BiMHAAB2AAA-BiPZAACsBiXRBiWDBiTFAABCBiVHAACGAAA-AAAoBibFBiaHAAB4AAAmAAC-BiejAADUBisRBinBBimZBijFAACaBilHAACoAAA-AABcBirDBiqFAABCAABgAAGyAAIoBi5RBi0DBixHAACGBizFAABCAAA-Bi4HBi3FAAB4AACEAACWAAB0BkURBjjTBi-XAAAeBjSHBjRnBjKhBjDjAADUBjFBAAB2BjHDAAAWBjJZAACsAAAoBjMDAAAWBjQBBjPZAACoAABcAAGyAAAaBjiDBjhnBjahBjXjAADUBjZFAABGAAGGBjgBBjdFAABGBjfjAADUAAGGAAG-AAAaAACSBj7FBj6jBjnHAAB4BjvhBjqnAADUBjuDBjtXAAFKAAAaAACWBj3DBjyXAAFKBj2BBj1ZAACaAABcAAG-Bj5nAADUAACWAADkBkHnBkAhBj_jAADUAADkBkGBBkFDBkEjAADUAADkAABSAADoBkTHBkSjBkRDBkOBBkNXAAAiAAAaBkQXAAAiAAAaAABSAADkAAIMAAD0BlbVBlajBk1TBkanAAGABksHBkdFAAEYBklBBkgXAAA0BkkRBkjDAACGAAAAAAB0BkrDBkoXAAA0BkqRAACGAAB0AAAABk0DBkzFBkwRAABGBkyXAAA0AAB0AAG8AACWBk3XAAA0BlHHBlGnBk7FAACyBlBBBlADBk_RAACGAAAKAAAABlFDBlERAACGAAAKAAAAAACeBlZFBlYDBlRBBlQRBlNhAABgBlPZAACcAABcAAAKBlXZBlWnBlVhAACsAAJGAACeAABAAABqAAA-AAG6BmTTBmSRBmRjBl8FBlvXBliHAAA-BlqhBllBAABgBlnDAABGBlpZAAEyAAAoBlsDAABGBlunAADKAACWBlxDAABGBl7HBl2hBl1nAACyAAAaBl6BBl5ZAACoAABcAAGyAACSBmQDBmLXBmGBBmBHAAAiBmDZAAIKBmFhAAGaAABcBmKhBmJZAAEyAABEAAGQBmPHBmOnAAHeAAAaAAHAAAAAAAG6AAD0AACYBp6LBoPVBm2lBmZXAADYBmtHBmcFAACkBmeTAABIBmsnBmnBBmihAAB2BmmDBmlRAACMAAAcAAAwBmrDBmqRAACMAAAcAAAwAACCBmvTAABIBm1DBm0RBmzFAABCAAA-AAAcAACOBoOnBnrHBnMXBm7jAAEGBm9TAABIBnLRBnADAAAiBnGhBnDBAAB2BnFZAACsAAAoBnKBBnJZAACoAABcAAGyAAIoBnchBnPBAAB2BnRTAABIBnZFBnYRBnVZAACsBnXDAABCAAAoAAAcBnbZAACsAAGoBneTAABIBniBBnhZAACoAABcBnqFBnljAACyBnpDBnoRAABCAAAcAAEAAAGmBntTAABIBn9hBn4FBn3DBnyRAABCBn2jBn1XAAEGAAAcAAIoAACOBn8XBn7jAAEGAAHQAAA-BoNBBoIFBoDRBoCDAABCAACOBoHXBoGjAAEGAAIoAAAcBoMjBoLXAAEGAAA-AAHQAAISAACCBp5nBpIHBollBoUFAAAkBokXBoXTAAEkBofBBoahAAB2BoeDBodRAAAiAAD0AABSBojDBoiRAAAiAAD0AABSAACKBpHRBpGXBo1TBoqDAAAiBowhBotBAAB2BovZAACsAAAoBo0BBozZAACoAABcAAGyBo9ZBo4BAACoBo6hAACsBo8DAAAiAAGyBo_DAAAiBpFFBpEBBpDhAAB2AABcAAAoAABSAACKAAD0Bp4XBpfTBpMlAAEkBpWZBpPhAACsBpVBBpUDBpTRAAIKAAD0AACOAAISBpeBBpdhBpaFAAFABpcjAADKAAHQAABcAAGMBp3FBpmlBplRBpkDAAFkAACOAAD0Bp2RBpxBBpwDBprZAAIKBpvhBpujAABgAADkAABcAACOBp1ZBp0hAACsAAISAAGMAAD0AAIUAACKAACCBr8nBrJHBqmXBqRlBqAVAAAaBqQTBqDjAABeBqJBBqGhAAB2BqIZAACoAADmBqLFAAA-BqPZBqOhAACsAABgAABEAACYBqVTBqUjAADKAAG6BqlRBqeZBqZBAACoBqbhAACsBqdDAAAiAAGyBqkhBqhBAAB2BqjDAAAiAAAoAABcAAAKBrIVBqvFBqqjAACyBquTBqtlAADcAAG6AAAeBq7BBq6RBqzhAAB2Bq5DBq2lAACMBq4ZAACoAABcAAAAAAAcBrHTBrGDBrFRBrAjAAHeBrEhBrDZAACsAABEAABgAAAcAAAAAAAeAACKBrxXBraTBrNjAADKBrZFBrUBBrRhAAFABrTZAADAAADmBrYhBrXZAACsAAGMAAEcAAB4BrwVBrdlAAAaBrvRBrohBrnFBriZAACsBrmBBrljAABgAAG6AAGMAAB4BruBBrtZBrsDAAIKAACOAABcAAISAAAKAACYBr7TBr6VBr5FBr4DBr3RAABGAAAcAACOAAB4AACKAAAeAACCAABODAGbCL1dB2EJBsDNAABOBxtPBuILBsHnAACCBs7HBsUXBsLTAAAeBsNVAACKBsPFAAB4BsRDAACOBsTRAAAcAABGBssTBsXVAACYBsrlBsaRAAAKBsihBsdBAAISBsfZAABcBshDAACOAAIKBskFAAB4BsqZBsnBAAGMBspjAAG6AABgAACsAAAaBs6jBsvFAAB4Bs1BBsyhAAEcBs0ZAAGMAACsBs5hBs4ZAADmAADAAAFAAADKBtfXBs-VAACKBtYFBtNBBtCTAAAeBtEDAAAABtGRAAAcBtMjBtJhAABgBtLZAABEAACsAAHeBtPRAAAcBtXhBtSDAAAABtWlBtVZAABcAACoAACMAAB2BtejBtbTAAAeBtdlAAG6AADcAACyBt1lBtyTBtjRAAAKBtrZBtmhAABcBtqBBtpDAAAoAAAiAAB2BtxBBtwhBtvDAAGyAAAiAACsAACoBt0jAAG6AADKBuHVBt4TAACYBuGjBuBBBuAFBt9ZAABEBt_hAABgAACsAAA-BuFhBuEZAADmAACoAAB2AABeAAAaBv0VBuLnAACCBu9HBuOXAACKBuoTBuRFAAIUBujlBuURAAD0BuaBBuXZAAGMBuZhAAISAACsBucDAACOBuiZBufhAABcBuhjAADkAABgAAIKBulRAAD0BunDAACOAAFkBu8lBuzZBusBAAGMBuuhAABcBuyFBuxjAAHQAADKAAFABu7hBu2BAAISBu4DAACOBu6RAAD0AAIKAACsAAEkBvhlBvARAAD0BvCXAACKBvUTBvNZBvMDBvHFAABSBvJBAAAoBvLhAABcAAB2AAAiBvTBBvShBvRDAAGyAAAiAACsAACoBvgDBvbhBvYBAAGyBvaZAABcAACoBvfBBveZAAAoAACsAAB2AAAiBvzFBvkXAACKBvyTBvrBBvoDAABSBvqRAAD0AAAiBvxhBvuDAABSBvwRAAD0AAAiAAB2AAEkAAAkBxOlBv3nAACCBwbHBwaTBwLhBv8BAAISBwCFBv_jAAHQBwBXAAA-AAEGBwIRBwFXAAAcBwHjAAIoAAEGBwKDAACOAABCBwRFBwOXAAA-BwQjAAHQAAEGBwTDAACOBwZRBwWjAAIoBwYXAAAcAAEGAABCAABIBw7XBwshBwrTBwoBBwhFAAGmBwnjBwkDAAEABwmRAAAcAABCAACyBwqZAABcAACoAABIBw6BBw5TBwyFBwxZAAGoAACsBw0RAAAcBw4ZBw3DAAAoAABCAACsAABIAAB2BxNjBxMTBw_RAAIoBxLDBxGhBxDBAAGyBxFZAABcAACoBxKBBxJZAAAoAACsAAB2AAAiAABIAAEGBxsXBxZHBxYTBxTDAACOBxVRAAAcBxXFAAA-AABCAABIBxrFBxqTBxdnAACCBxjBBxgDAAAwBxiRAAAcAACMBxphBxmDAAAwBxoRAAAcAACMAAB2AABIAACkAADYB2DlBzuLBypVBxyTAACYBx0RAAD0Bx2jAAG6ByMFBx5DAAAABx_XBx8HAAHABx-nAAAaAAHeByFBByChAAGQByEZAABEAAEyByLHByKZByJhAABcAAGaAAIKAAAiByaXByZDByQHAACSByWhByTBAAGyByVZAABcAACoByYnAAAaAACyAABGByoHByhhBygDByfnAACWAADKAABGBynBBymDBylZAAAoAAEyAABGAABgAAA-ByrjAAG6BzRTBzQXBzBHBywFAAA-ByyDAABqBy6BBy1ZAABABy3nAACeBy5hAAJGAACsBy8RAAAKBzAhBy_ZAABcAACcAABgBzDnAACeBzPFBzKBBzHDAAAABzJRAAAKAACGBzMDAAAABzORAAAKAACGAACyAAA0BztnBzcHBzVDAACWBzXFAAG8BzbRBzaXAAB0AAA0AABGBzsFBzlBBzgDAAAABzkXBzjRAAB0AACGAAA0BzrXBzoRAAB0BzqDAAAAAACGAAA0AAEYAAGAB1KVBzxRAAD0B0jTB0MFB0BnBz2HAAIMBz4jAADkBz6DAABSBz-BBz9XAAAaAAAiB0AXAAAaAAAiB0JhB0EBAADoB0GDAABSB0IjAADkAADUB0LjAADkAADUB0OjAADkB0iHB0bhB0UDB0TnAACWAADUB0aXB0XBAAG-B0ZZAABcAACaAAFKB0hnB0eDAACWB0gXAAAaAAFKAADUAAB4B1JXB02HB0nDAACSB0pnAAAaB0xhB0sBAAG-B0wFB0vjAAGGAADUAABGB01jB00FAAGGAABGAADUB04nAAAaB1AhB0_DB08BAAGyB0-ZAABcAACoAAAWB1IjB1HBB1GDB1FZAAAoAACsAAAWAAB2AADUAAAeB2CXB2BTB1anB1PRAAB0B1VDB1SHAACWB1UFAACEAAB4B1ZHB1YFAAA-AABCAACGB1shB1rjB1eRAAIoB1kBB1hDAAGyB1jFAABgAABCB1mZAABcB1qFB1pHAAA-AACoAACaAADUB18BB17ZB10RB1xFAAC-B1zHAAAmAAB4B12DAAAoB16FB15HAAA-AACGAABCAACsB2AFB1_HAAA-AAB2AAB-AABIAAA0AAAIB_-RB6NDB2IVAAD0B3OXB2nTB2MnAAB0B2OHAAAiB2QFAABGB2mjB2XhB2UZAAC6B2WBAAGaAACoB2lBB2eNB2bLAAEeB2dPAACuAAB4B2glAAIoB2kLB2jPAAAeAAAIAAAkAAB2AACyB2pHAAAiB23lB2snAAB0B2yhB2vZAABcB2xBAAGyAACoB22BB21ZAAAoAACsAAB2B3NFB2-PB27LAAFKB29NAACuAABIB3MNB3BLAABYB3LjB3GBB3FnAAB0AAAYB3KhB3JZAAD-AACoAAFmAADkAAAIAADcB6MlB4ZTB3yNB3TLAAEeB3hhB3WBAAGyB3eHB3ZPAAH6B3bjAAIoB3dnAACWAADUB3gZAABcAACoB3pHB3kPAAH6B3mjAAIoB3onAACWAADUB3rFAABGB3tjAAIoB3xBB3wZAAAoAAC2AABgB4ChB31BAAGyB33ZAABcB4BHB4APB37nAACWB39LAAAWB3_jAAIoAAEGAAA0AACoB4EjAAIoB4QLB4HFAABGB4LHB4KPAAAWAAA0B4PBB4OZAAAoAAC2AABgB4YZB4TBAAAoB4XHB4WnAACWAAEGAAHUAAFaB5TNB42ZB4dhAABcB4pHB4gPAAH6B4oLB4jnAACWB4lBAAAoB4nFAABYAAFAAAAeB4rBAAAoB41jB4uLAABiB40FB4zPB4ynAAASAAB2AAAeAAA-AAD2B5EHB45nAACWB5DhB48PAAH6B5CLB4_BAAGyB5BFAABYAADAAAAeAACsB5SFB5HLAABYB5LhB5KBAAGyAACoB5RjB5QnB5PPAAASAAAeAACsAAEyAAA-B5jhB5WZAABcB5YBAAGyB5iHB5hLB5cnAACWB5gPB5fFAAB4AADAAAA0AABIAACoB6DjB5yHB5nnAACWB5xLB5wZB5rBAAAoB5vFB5uPAAB4AAA0AAFAAACsAABIB6CFB6BLB58BB57PB54ZAAAoB56nAADUAACsAAA0B6AnB5_PAADUAAA0AAB2AABIAAA-B6LnB6GHAACWB6KBB6JZAAAoAAEyAAD2AADKAADYB-rlB8ETB6RVAAD0B7lPB6qLB6VNAAEeB6XXAAAeB6pHB6gBB6bhAAImB6dZAAFWB6fnAAFqAACsB6ijAAIoB6oZB6lFAAB4B6nhAABcAABgAAFUAADgB7AXB6tNAACuB6_FB62hB6xBAAGqB6zZAABcB61HAAA-AACoB64nAAB0B68BB67ZAAC-AACsB6-HAAA-AAB2AAAAB7UNB7TFB7EHAAI-B7MBB7HhAAGqB7JZAAC-B7LnAAASAACsB7SZB7PhAABcB7RjAAIoAADiAACoAAAAB7WjAAIoB7ehB7dFB7aBAAGqB7cZAABcAAFUAAAAB7kBB7jFB7iZAAC-AAFaAAAAAADiB7njAAIoB73LB7qNAAEeB72XB7tnAAB0B71FB7yBB7xHAAA-AACOB70HAAA-AACOAAFCAAA0B8DFB7-BB77hAAGqB79ZAAC-AAEOB8ChB8BZAABcAAFcAADiAAAAB9YXB8HVAAD0B8vNB8KPAACuB8MnAAB0B8eLB8VZB8QhAABcB8UBB8THAAAmAACOAAB8B8dBB8YjAABiB8cFB8bhAABkAACsAAFCAAFcB8uFB8nhB8iZAABcB8mBB8ljAABgAADUAAFcB8tBB8sZB8rHAAAmAACOAACsAAB8AAAAB8xnAAB0B9XFB9EhB81ZAABcB8_PB86HB85LAAB4AABIB8-BB89jAABgAAGCAACoB9DjB9CBAABgAAFcAAGAB9QBB9PLB9KHB9JZAAAmAACsB9OPB9NZAAF8AACsAACOAABIB9WPB9VHB9ULAAB4AABIAAB2AAB8AAAgB-WPB93HB9wNB9dnAAASB9nhB9gZAABcB9kFB9jjAABsAADKB9mBAABuAADAB9vjB9qFAABsB9uBB9tZAAC4AACsAAFAAADKB9yVAAD0B92FB91LAAB4AABIAAAgB-VLB9-jB97NAABiB99VAAD0AADgB-KhB-JFB-CVAAD0B-INB-FBAABkB-HZAABcAACoAADgAAA-B-UBB-TFB-SZB-PNAAHaB-RVAAD0AADgAAEyAAA-AAD2AABqB-qLB-pFB-mNB-bjAABiB-hBB-eZAAHaB-ghAABkAAEyB-lhB-kZAABcAAFcAAEAB-oVAAD0AAA0AAAwAAAeB_lNB_cXB-vPAACuB_HLB-ynAAB0B_GHB-1VAAD0B-3TAAEeB-_BB--jB-7ZAAAmB-9hAAHWAACsAADkB_FhB_EjB_DZAAHYAAFcAADkAAB8AACOB_bHB_KnAAB0B_ajB_TBB_SFB_PZAAAmB_RhAABgAACsAAAAB_ZFB_YhB_XZAAHSAAFcAAB8AAAAAADUAACOB_gTB_fVAAD0AADYB_kjB_jVAAD0AADYAABeB_9HB_6XB_pnAAB0B_5PB_yLB_tFAAB4B_vTAAAeB_xVAAD0AAAgB_4FB_1TAAA-B_3VAAD0AABIAAAAAAAIB_8VAAD0AADYAAAGCGgDCDllCBiHCADnAACWCAthCAGBAAGyCAIZAABcCAcPCALNAAH6CAbVCAUTCAPXAACSCARFAABSCATLAAIsAAIICAWXAACSCAaFCAZLAAB4AAAKAADAAAA8CAsXCAfVAACSCAnLCAmNCAjFAABYCAlTAAHwAAHsAAA8CArTCAqFAAA-AACaAAAKAAAcCBJPCAwNAAH6CBIVCA9TCA0FAABSCA2LAAIsCA8ZCA5BAAAoCA7jAADkAABgAACsCA_XAACSCBHZCBCBAAAoCBGFCBFLAAB4AAAKAAFAAACsAAA8CBhXCBMVAACSCBYLCBXNCBQFAABYCBWZCBTBAAAoCBVjAABiAABgAACsAAA8CBgTCBfZCBcBAAAoCBeFAAA-AAB-AACsAAAKAAAcCCgFCBphCBmZAABcCBoBAAGyAACoCB7TCBsVAABSCB6NCBvLAABYCB1nCByXAACECB0PAAASAAAcCB5BCB4ZAAAoAACsAAB2AAA8CCfLCB-NAABYCCQBCCPVCCGXCCDZAAAoCCFnAAAaAACsCCIZAAAoCCOjCCNPCCMnAADUAACsAAAcAAEyAAA8CCenCCZPCCUjAADUCCYXCCXVAAAaAAA8AAD2CCdXCCcVAAAaAAA8AAAcAAB2AAAKCDQLCCtjCCkNAABiCCsVCCnTAADkCCrXCCqPAAH2AAAMAAA-AAA8CDDTCDCnCC1NCCyXAAC0CC0PAAASAAAcCDBVCC8BCC5PAAAYCC7XAAAaAAAcCC-PAAAYCDAXAAAaAAAcAAA8AACyCDLBCDKXCDHZAAAoCDJhAAGyAAC2AAA-CDPhCDOZAABcAACoAABgCDkPCDjXCDYnCDVVAAAaCDXNAAASAAA8CDehCDbBAAGyCDdZAABcAACoCDiBCDhZAAAoAACsAAB2AADIAAB4CGFPCEGHCD1LCDqNAAH6CD0VCDtTAAIsCDzjCDwnAACWCDyXAACSAAFiAAFOAAA8CD9XCD8TCD5VAACSCD7NAAH6AAA8AAAKCD_NAAH6CEFTCEEVCEDnAACWAAFiAAA8AAAKCFYXCE3TCEiFCELnAACECEXBCEOZAAAoCEQVAABSCESLAAAeCEWjCEVhAABgAACsAAFICEhhCEaVAABSCEcLAAAeCEgjCEfZAAD-AACoAAFIAAB2CE2jCElLAAAeCE1NCEuBCEpnAADKCErZAAAoCEthAACwAACsCE0hCExVAAA0CEzZAAGkAACoAAFmAACkAAFoCFXLCFSjCFHBCFCVCE9ZAAAoCE_nAADUCFBhAAGgAACsCFGFCFFNAABYAAA8AADcCFRhCFMNCFLZAAHYAACoCFQVCFPZAAGeAACoAAA8AAFmCFWFCFVNAABYAAFOAAFoAAAKCFwFCFrjCFqVCFdTAABSCFpLCFgnAADUCFkBCFjNAABYAAFiCFohCFnNAABYAAFiAAB2AAAKAADYCFvTCFuVAABSAADYAABeCGEjCGDLCGCVCF1nAADUCF7BCF6NCF5TAABIAAA-AAFiCGBhCGANCF_TAABIAAA-AAFiAAB2AADYAADIAAFoCGfVCGSTCGJFAABSCGNHCGMXAACSAAAcCGRLCGQNAABIAAAIAAB4CGejCGdXCGWHAACSCGcFCGbNCGaLAABYAAAKAAAIAAAMAAAcAAFMAAAOCKUlCJDPCHyLCHDNCGmjAABiCG8TCGpXAAAeCG7HCGsFAAB4CG2BCGvhAABuCGxVAABICGzZAAC4CG1nAAASAACsCG6ZCG5hAABcAABgAAIKAAAiCHCFCG_HAAB4CHBnAAASAAHeAABGCHxVCHaTCHHXAAAeCHZHCHKnAAAYCHQBCHNhAAIcCHPZAAIeAACsCHYZCHTFAAB4CHVhAABcCHXjAADkAABgAAIKAAAiCHsXCHdjAAH2CHrFCHmBCHhhAAH8CHjHAAB4CHlnAAAaAAHeCHoHAAB4CHqnAAAaAAHeAABGCHwHCHvFAAB4AABGAAAiAAA8CJCTCIXVCIWFCIHHCH4nAAIMCH6XAAA-CIABCH9hAADoCH_ZAADqAACsCIGZCIDjAADkCIFhAABcAADiAAIKCIVXCIKnAAAaCIQBCINhAADoCIPZAADqAACsCIUhCITZAABcAACoAAB2AAAiAAAACJBNCIsXCIrFCIcjAAI2CIkBCIfhAAGuCIhZAAGwCIjnAAASAACsCIqhCInHAAA-CIpZAABcAACoAADiAAAACJAHCI3BCIwhAABuCI2FCIznAAASCI1ZAAC4AACsAAAACI_FCI6jAABsCI-ZCI9hAABcAADiAAIKAAAAAAAiAAA8AAAKCKTXCJqTCJRnCJIVAAAaCJQNCJLLAAC0CJPHCJOFAAA-AAAAAACOAAA8CJpHCJUFAAA-CJoLCJdhCJcjCJZNAABiCJbVAADkAAA8AAFCCJnBCJiVCJhjAADkAAFCCJmNCJljAABiAAFCAAA8AAB8AAAAAACOCKSHCKRFCKQLCJ_NCJwjAABiCJ6BCJzhAABkCJ1VAAECCJ3ZAAHaCJ5nAAAkAACsCJ-hCJ9ZAABcAAFcAAGaCKPVCKIBCKDhAAG-CKFnAAAaCKHZAAEaAACsCKKnAAAaCKOhCKNZAABcAAFcAAB8AAA8AAAKAABGAACOAAAcCLkHCK7PCKqLCKZFAAB4CKljCKkTCKdXAAAeCKjVCKgnAADUCKiNAABIAAFiAADYAABGCKpTCKoXAAAeAAIWAABGCK6TCK1VCK0FCKvXAAA-CKxnAAIMCKzNAAEYAAFiAAAACK5XCK4FAAA-AAAAAADYAAAKCLjVCLQTCLPXCLInCLBjAADKCLDFAAA-CLHLCLGNAABIAAAIAAAACLONCLLLAABICLNFAAA-AAAAAAAIAAAcCLiXCLhjCLaBCLZFCLYNCLXLAAECAAAKAAAIAABGCLgFCLfNCLeLAAECAAAKAAAIAABGAAFMAAAcAAAOCL0NCLtjCLsXCLrPCLqVAAA0AACMAACOAAAiCLzTCLyLCLxVAABIAACMAAFuAAFSAAAGCohHCbkXCURPCOoLCL7TAAAeCL9FAAB4CNXVCMANAAA0CMwhCMdRCMOZCMFBAAAmCMHlAAG2CMJJAAAcCMLjAAF6CMNDAAAiAABwCMYBCMRjAAEcCMTDAAAiCMVlAAG-CMXJAAAcAABwCMaJAAAcCMcDAAAiAACqCMvDCMmBCMhjAAEcCMjJAACOCMllAAG-AAFOCMoJAACOCMuZCMrlAAHqCMtjAAH0AAFOAADSAABGCNERCMzJAAAcCM1DAAAiCM_lCM4jAAH2CM-BCM7ZAAAmCM9nAAAaAACsAABgCNDBCNCZAAAmAABcAAByCNWDCNHJAACOCNRlCNKjAAH2CNQBCNNZAAAoCNPnAAAaAACsAABgCNVBCNUZAAAoAABcAAHyAABGCN1BCNehCNbjAAEcCNdnAAB2AADuCNkZCNhDAAAoCNjRAAAmAABGCN0lCNznCNoNAAASCNuDCNrJAACOCNtRAAAiAAA8CNyJCNxRAAAcAABGAAAgAACsAABcCOPjCOOZCN_hCN6JAADmCN8RAAF6CN-DAAH0AABGCONlCOCNAABiCOIDCOFJAACOCOHRAAAiAAA8COMJCOLRAAAcAABGAAAgAADoAADqCObDCOalCOZnCOUJAACOCOYZCOXhAAH4AABgAADqAADuAADkCOnRCOmhCOfJAAAcCOlNCOkZCOjlAAG0AADkAADqAAAgAABgAABGCRUNCQFJCOsVAAA0CPYlCOvnAAASCPDZCOyhAAGYCO0RAAAcCO2DAACOCO-TCO5FAAA-CO7BAAGMCO9jAAI2AABgCPCjCPBFAABsAABGAADuCPPTCPGFAAA-CPOhCPJBAABuCPLRAAAcCPNDAACOAAE8AACsCPRDAACOCPTRAAAcCPXBCPWhAABuAACsAAE8CPwTCPbDAACOCPdRAAAcCPnZCPgBAAGMCPmhCPjjAAD8CPlFAAA-AABmAABoCPvhCPuBCPrFAAA-CPtjAAD2AABmAAE8AABcCPyDAACOCP0RAAAcCQEjCP9BCP8FCP5hAABgCP7ZAAGMAABcAABGCQDFCQCZCQBhAAHOAABoAAE8AABGAADkCQHVAAA0CQtTCQKFAAA-CQsDCQbhCQORAAAiCQUlCQRBAABuCQTZAAIuAAEuCQajCQXBAAD2CQZZAADwAAEuAAFICQdRAAAiCQnlCQgjAAI2CQmBCQjZAAAoCQlnAAASAACsAABgCQrBCQqZAAAoAABcAAI4AAAACRTRCRCZCQxDAAAiCQ5hCQ0lAAG0CQ4jCQ3FAAHSAAAAAADkCQ7BAAAmCRBjCRAFCQ_lAABsAAI8AAAAAADiCREDAAAiCRSBCRNhCRIlAABuCRMjCRLFAABgAAAAAADkCRRlCRQnAAASAACsAABcAAI6AAAKCS2JCSFZCRkhCRZnAAIYCRjjCRcTAAD8CReDAACOCRgFAAHOCRiRAAAcAABGAAEECRmBAAGMCR4FCRpTAAA-CRzjCRsDAACOCRyVCRvlAAGGCRxRAAAcAAHKAABICR1RAAAcCR3DAACOAAGaCSEjCR7RAAAcCR9DAACOCSDTCSCVCSBlAADkAABkAABCAABGAABgCSdjCSQTCSJFAAA-CSPBCSMhAAD2CSOnAADKAACsAAHaCSSDAACOCSURAAAcCScBCSbFCSYhAABgCSanAACyAACsAABGAAHMCS1hCSgDAACOCSsTCSjFAAA-CSlRAAAcCSrVCSqBCSplAAG-AABiAAHaAABCCS0VCSvRAAAcCSzBCSylAAG-AABiAAHMAABIAAHYCTmTCTPjCS6FAAA-CTODCS9RAAAiCTFBCTAhAAD2CTCZAAAoCTEnAADKAACsCTNZCTMVCTJlAADkCTLhAADwAABkAAA8AAHaAAAACTRFAAA-CTlDCTcZCTVBAAAoCTblCTahCTZnAAH4AAEEAABgAABiCTkhCTjBCTilCThnAAB2AAEEAABiAAHaAAHYAAAACUQRCTpDAAAiCUPVCT-ZCT1lCTuhAAG2CT0FCTxjAAGGCTzBAAAmAADiAAAACT9jCT8FCT5hAAHSCT7BAAAmAAByAAAAAABiCUOBCUHhCUClAAG-CUGjCUFFAABgAAAAAABiCUNjCUMFCULlAAGGAABcAAAAAAHYAACqAABIAAAKCbjNCXGVCVnLCUWFAAECCUYTAABICVIRCU1hCUoBCUdlAAG-CUfjAAHUCUhZAAAmCUjDAAAiCUlJAAA8CUnnAAB2AAFCCUqJAAA8CUyZCUtjAAF2CUvDAAAiCUxnAAHcAAFCCU0DAAAiAAFcCU3JAAA8CU5DAAAiCVDnCU8jAAEGCVCBCU_ZAAAmCVBlAAAaAABcAABgCVHBCVGZAAAmAACsAAB8CVmDCVLJAADgCVZBCVShCVPlAAG-CVRjAAHUAAFMCVUZAAAoCVYlCVXnAAAaAACsAABcCVlZCVglCVdhAAHqCVfjAABiAABgCVkjCVjhAAHoAAHkAAFMAAHmAABGCXBjCWSFCVrTAAA-CVtlAAGGCWDZCV6RCVxhAAHSCVzBAAAmCV1DAAAiCV3JAAA8CV5nAACyAAB8CWCJCV9BAAHECV_DAADgCWBhAAHIAAHCAAAKCWRhCWGBAABgCWMDCWJJAADgCWLRAAAiAAAKCWQJCWPRAAA8AAHGAAFcAABcCWuJCWVDAADgCWhZCWYRAAA8CWgTCWbhAAD6CWdnAADKCWfBAAHEAAB-AABGCWtBCWohCWlTAAD2CWnRAAA8AABGCWslCWrnAAAaAACsAABcAACaCXADCWxRAAAiCW_TCW4hCW1BAAD2CW3ZAADwAACaCW6nAADKCW-ZCW9BAAAoAAB-AACsAAAKAAAACXFlCXEnAAAaAADUAAF-CZaTCYLRCXKFAAA-CXkjCXXhCXOBAAD2CXQZAAC6CXWLCXTJAAAKCXVDAAAiAAFcAACaCXZnAADKCXjZCXcBAAAmCXiLCXfJAAAKCXhDAAAiAAB8AAB-AACsCX4LCXnJAAAKCXpDAAAiCX3nCXyBCXthAAB2CXvZAAAmCXxlAAFeAABcCX2ZCX1hAAHcAABgAAFcAAFCCYAZCX_nCX8BAAAmCX-hAAHcAABgAADUCYKhCYDDAAAiCYJJCYInCYHBAAB2AACaAADUAAAAAAEOCZZJCY0LCYPDAABqCYfBCYYhCYTFAAA-CYVlAAJICYXjAAD2AABmCYaZAABACYelCYdnAAFeAACsAABcCYrlCYinAAFeCYqZCYlhAAGYCYnFAAA-CYpjAABiAABgAAE8CYzhCYuFAAA-CYyjCYxZAADmAAE8AABmAABoCZInCY3jAADKCZHlCZAZCY7hAAGYCY9BAAJKCY_FAAA-AABgCZEBCZDhAAB2AAEOCZGFAAA-AACaAAF-CZKFAAA-CZYDCZThCZSjCZPBAAD2CZRZAADwAACaAADUCZXZCZWBAAAoAAB-AACsAAE6AAHgCakRCajLCZ6FCZjlCZgnAAAkCZijAABiAADuCZ5jCZuhCZnZAAHSCZpBAABgCZrDAAAiCZtJAADIAAFcCZ4ZCZxBAAAmCZzDAAAiCZ1JAADICZ3nAACyAAB8AABcAADkCaMBCZ9DAAAiCaLJCaAZAAAmCaGhCaDjAAE0CaFnAAB2AADuCaKlCaJnAAFiAACsAABcAAFgCaYlCaPDAAAiCaXJCaWZCaThAAGYCaVjAABiAABgAADqAAFgCaihCabDAAAiCahJCagZCafjAADmAADkAADqAAFgAADoAADyCbiJCbhLCbAlCa5DCaqFAAAACayBCathAAByCavnAAHiCaxZAAAoAACsCa4ZCa1hAAGYCa3jAABiAABgAADqCa_FCa8jAABiCa-nAAAkAADuAABGCbgjCbRFCbKhCbFBAABgCbHDAAAACbJZAADmAAE8CbQZCbNBAABECbPDAAAAAABoAABcCbZhCbWBCbVDAADiAABGCbYZAADmAADqCbfBCbeZCbdDAAAoAABGAABcAADoAADkAADyAAHgAAAECkMPCkLVCfQNCdLTCbqFAAEYCcihCb_jCbuBAAIaCbwLAABICb4JCbzZAAD6Cb1DAACOCb3RAAA8AAIKCb-DCb7ZAAI0Cb9RAACGAAIIAAAACcTlCcCBAABuCcKJCcFZAAGYCcHRAAA8CcJDAACOAAIKCcMLAABICcSDCcPZAAIuCcRRAACGAAIIAAAACcbRCcWDAACGCcYJAAA8CcaLAABIAAAACchDCceJAACOCcgLAABIAAFQAAIWCckLAABICc4JCcnDAACOCcpRAAA8CczZCcsBAAGMCcyjCcvlAADkCcxnAAGAAAG4AABgCc3lCc2nAAASAACsAABcCdKDCc7RAACGCdFlCc-jAADkCdEBCdBZAAAoCdDnAAASAACsAABgCdJBCdIZAAAoAABcAAIyAAAACd3lCdOnAAASCdohCdRBAABuCdbZCdajCdVDAAIuCdXRAAG2CdZFAABsAABGAADKCdhDCdgFCdfjAABsAADKAADACdnRCdmFCdljAABsAADKAADAAAGWCd2jCdrFAABsCd1BCdwRCdvZAAGEAACsCd0DCdzZAAAoAACsAABGAAFAAADKCfPjCewhCeLBCd8LAAEcCeEJCd_DAACOCeBFAABgCeDRAAA8AABGCeGFAABgCeKDCeJRAACGAAAKAAAACedFCeOLAAB4CeWJCeRDAACOCeTZAAHOCeVRAAA8AAIKCecRCeZDAACGCebZAAJEAAJAAAAKCevZCekJCehDAACOCejRAAA8AABGCeqLCenDAAH0CepRAAF2AABGCeuDCetRAACGAAAKAAAAAADACfOZCe9BCe0RAAGECe2JAAGMCe8LCe5FAAB4Ce7DAAAoAABGAAAKCfNFCfALAAB4CfIJCfDDAACOCfFRAAA8CfHnAACyAAG4CfMDCfLRAACGAAAKAAJCAADsAABcAABeCh2LCgfJCfUFAAB4Cf8hCflZCfYjAADmCfelCfbnAAIOCfdTAAIgAADKCfgDAACOCfkTCfjRAAAKAAIWAABeCf1TCfwBCfpDAACOCfrjAAEcCftlAAIcCfvRAAAKAAIWCfyRAAAKCf0DAACOAAIKCf7BCf4jAAEcCf6nAAB2AADKAADACgQTCf_RAAAKCgLZCgCBAAGMCgKjCgFlAADkCgHDAACOCgJnAADUAAG4AABgCgPlCgOnAAAYAACsAABcCgajCgXBCgUZAAGMCgWnAADUAACsCgZnAADUAAFACgeZCgdBAAGMAABgAABaCh1RChITCgjDAAAWCgzBCgshCgnFAAB4CgpjAAEcCgrlAAIcAABwCguZAAFWCgylCgxnAAAYAACsAABcCg_lCg2nAAAYCg-ZCg5hAAG2Cg7FAAB4Cg9jAADkAABgAACqChHhChCFAAB4ChGjChFZAAC6AACqAABwAAByChgjChLFAAB4ChThChOBAAEcChSZChRDAAH0AAIkAADAChbBChaDChXZAAAoChZnAADUAACsAAIkChfZChenAADUAAFAAADAChshChjFAAB4ChrDChqlChnBAABoChpZAAG2AADAAABeAAIkCh0ZChvFAAB4ChzBChyDAAAoAAIkAABgAABaAAIECkKTCjHJCigZCiVjCiIhCh9FAAHOCh_BAAGMCiBlAADkCiDDAACOCiFRAAC6CiHnAAIYAAFkCiKDAACOCiMlAADkCiOBAAGMCiUFCiRRAAAMCiTnAACyAAG4AABkCifnCielCiZhAAIOCibFAAIQCidBAAGMAABgAABiAAEECi8jCitFCiknAACyCimRAAAMCishCipBAABgCirDAACOAAGWAACsCi7BCi4hCixDAACOCizRAAIiCi1lAADkCi3nAAB2AAFkCi6lAADkAABcAAHaCjGhCjFnCjElCjBFAAIQCjDBAAB2AAHaAABiAAEEAAHYCkJRCjqjCjZFCjMDAABGCjShCjPBAABgCjRZAAC6AACqCjUlAADkCjYZCjXBAAC-AAByAABcCjpDCjghCjdBAAGaCjfZAAC6AAHaCjmZCjjBAAAoCjllAADkAABkCjolAADkAABcAAAACj8hCj7lCj0FCjvBAADoCjxDAABGCjzZAAG2AACqCj6DCj3BAABoCj5ZAAG2AAHaAAAAAABiCkIZCkDFCkABAAC-CkCDAABGAADiCkHBCkGDAAAoAAAAAABgAAHYAAIEAAFyAAAuCogNCofVCmGTCkRLAABICldjCk4FCkZDCkWJAAAgCkYRAABGAAAcCkblAADkCkvZCkmJCkfBAAGICkhRAAA8CkjhAAD6CklnAACyAAG4CkuRCkpBAAC-CkrhAAC6CktnAACyAAB8AAAcCk3hCkyBAABgCk2RCk1JAAA8AAFcAAIKAABcClKJCk7RAAA8ClJDClChCk_BAAD4ClBZAAD6AACaClEnAAGCClIZClHBAAAoAAB-AACsAAFKClcRClbDClShClPBAAGaClRZAAC6AACaClYZClVBAAAoClXnAAHeAAB-ClanAAHeAACsAAAAAAAcCmFlCliFClhnAAIQAADUCl0JClthClmZAAGYClsBClpDAAByClrRAAA8AAFKAACaClzBClyZClxnAAJKAADUAAEOAABgCmEDCl9BCl4ZAAAoCl8hCl7RAABoAAAcAAEOCmDZCmChCmBRAAG2AAAcAABgAACaAAAAAAF-CnejCndLCmyFCmLlAABiCmdhCmOBAABgCmWRCmRDAABCCmTJAAA8CmVZAAF2AAFcCmcJCmZDAAAACmbZAADmAAIKAAAcCmxZCmoJCmhBAABECmjDAAAACmlRAAA8CmnnAACyAAG4CmwRCmrBAAF4CmtDAABCCmvnAACyAAB8AAAcAABcCnIJCm9hCm2ZAADmCm8BCm5DAADiCm7RAAA8AABGAADACm_lAABiCnHBCnGZCnDDAAAoCnFRAAA8AABGAABcAADsCnUBCnTDCnOhCnNRAAGcAAAcCnQZAAAoCnSlAABiAABcAAAwCncZCnbRCnYhAAF2CnalAABiAADsAAAcAADAAAAeCoeLCoDhCoClCnzJCnqBCnlDAAByCnnFAABkCnpRAAA8AABGCnsZAAGYCnyFCnvDAAAACnxRAAA8AAIKAADACn3FCn2nAAAkAADKCoBDCn8BCn7RAABoAAAcCoAZCn_RAAG2AAAcAADAAAAwAABeCodZCoUFCoNJCoIBAABECoKDAAAACoMRAAA8AAGaCoTRCoQBAAF4CoSDAABCAAEAAAAcCocBCoXDAAAoCobJCoaRAAA8AABGAAAwAABgAABaAAAeAAAuAAAEC3pVCwYNCsTlCpsTConLAABICpTPCoqnAAASCpKZCo7hCouJAAGYCo2FCoxDAAIwCozRAAG2Co1XAAA0AAAiCo4RAAG2Co6XAAA0AADICo9jAADkCpJFCpIBCpBJAAGICpDDAAAoCpFRAAC-CpHXAAA0AAAiAAB2AACyCpSBCpNjAADkCpRFCpQhAADoAACsAACyAABKCprFCpgBCpXhAADoCpZjAADkCpfZCpcJAAGICpeDAAAoAACOAAEOCpqZCpjjAADkCpphCpmDAAIwCpoJAAGYAACOAAEcAABKAAB4CraXCpvPAAA0CqnLCqGJCpzRAAA8Cp1jAABiCp_BCp8FCp5DAAAACp7nAAAaAAHeCp-nAAAaAACyCqFZCqChAAGYCqEnAAAaAAB2AABKCqmDCqXBCqSFCqLRAABCCqNhAABkCqPnAAAaCqRZAAAoAACsCqUjAABiCqWnAAAaAACyCqlZCqajAABiCqgFCqdRAABCCqfhAAHuAAIiCqkhCqjRAAG2AAAMAABgAABKAACOCrBRCqqnAAAaCq2hCqtZAAG2Cq1BCqwDAABoCq0FCqzJAAA8AACOAAB4AABKCrABCq_jCq8DCq7FAABmAAB4Cq-JAAA8AACOAADUAAB2CrZDCrOBCrNFCrMJCrHhAAByCrJZAAAoCrLjAABwAAEOAAAKAAB4CrYZCrXFCrWJCrThAAGYCrVjAABwAAEcAAAKAAB4AABKAAAWCsSFCr9DCrwhCrjLCrgBAABkCriZAAHuAABKCrpJCrmZAAGYCroBAAByAABKCrvRCrsBAABoCruZAAG2AABKAAAKCr4jCrzLAABiCr1JAABwCr3RAABmAAAKCr8ZCr7BAAAoAAD2AABaCsRRCsAJAAA8CsQLCsJBCsEhAABkCsGjAABiCsIZAAF4AABaCsPZCsMhAAG2CsOjAABiAAD2AABKAABqAAAiAAA-Cu9ZCuOjCtVhCssLCsZRAAF2CsbJAADmCslPCseXAAA0CskDCshFAAD-CsjTAABIAAA-AAAiCsrDCsoFAAD-CsqTAABIAAAMAACOCtATCsvJAAD6Cs5FCsyDAAD-Cs0RAAC6Cs4XCs3PAAA0AACOAAAiCs_PCs8XAAA0Cs-RAAC6AADIAAB4CtQFCtDDAAD-CtLJCtGRAAA8CtKPCtJXAAA0AAAiAAAWCtPXCtOPAAA0AACOAABqCtUPCtTXAAA0AAA-AAB4CuNBCtwLCtZTAABICtlFCtcDAAAoCteRAAF4CtkXCthPAAA0CtjJAABEAACOAAAiCtvXCtoPAAA0CtqDAAAoCtuJCttRAAA8AABGAACOAAA-CtyDAAAoCuCJCt1RAAA8Ct9TCt8XCt5PAAA0Ct7FAAGIAAB4AAAiCuBPCuAXAAA0AAAiAAAWCuMPCuFXAAA0CuLTCuKFCuJRAAC-AAAiAAAAAABqAACOAAFmCu8FCupTCuSLAABICueJCuVBAAGICudPCuYXAAA0CuaDAAAgCucRAAA8AAAiAAF-CuoDCuhBAAAoCunPCukXAAA0CumRAABGAAFQAAF-AAFuCu7XCusPAAA0Cu6LCu1RCuwBAAF4CuyDAABCCu0JAAA8AACOCu5DCu4JAAAAAAFMAAFSAAF-AABeAAFoCwXBCvwjCvvhCvcLCvPDCvETAABICvGFAABgCvIRAAGcCvOXCvLPAAA0CvNJAADiAAAMAAA-CvRTAABICvTFAABgCvbXCvWPAAA0CvaJCvZRAAA8AABGAACOAAA-CveFAABgCvuPCvhXAAA0CvtTCvoDCvlJAAD4CvnRAAGaAADICvsJCvrRAAA8AAAiAAAAAAA-AAB4AABcCwWFCwFTCv0LAABICwEPCv9JCv4DAAAgCv6XAAA0Cv8RAAA8AAAiCv_XAAA0CwDDCwCRAABGAAFQAAFuAAF-CwVXCwIPAAA0CwULCwPDCwMJAAAACwORAABCAAFMCwTRCwSJAAA8AACOAAFSAAF-AABeAAFoAABKCz8lCytZCxuLCxFJCwshCwrPCwgnAAIOCwijAADmCwqFCwlTAAIgCwnRAAG2CwpDAAAAAAHeAACyAAAECxEPCw5nCwwTAAAYCwyRAAAUCw0XAAAaCw4DCw3FAAAAAAA-AAAiCw9FCw8BAABEAAB2CxDjCxATAADkCxCXAAH2AAA-AACyAAAECxtDCxeRCxJhAAG2CxVFCxUPCxNTAABGCxPXAAFKCxRjAABmCxTBAAAoAAD2AAAECxXBAAAoCxdjCxcnCxbPAADUAAAEAAB2AABgCxsXCxrPCxinAAAaCxoFCxlhAAH-CxnBAAAoAAB2CxqjAAH2AACyAAAEAAIEAAFsCyYTCyXFCyADCxzhAAIwCx1jAADkCx_nCx-PCx5JAAIGCx7RAABGCx9XAAAaAAIEAAAEAAEECyWJCyVPCyIhCyFnAAIOCyHjAADkAAEECyOXCyLnAAAaCyNBAAGoAAB2CyURCyRnAAAUCyTBAAC-AAB2AAAiAAAEAAFsAAACCysXCybnAAAaCylDCykFCyjjCyghAAD-CyiBAAAoAAB2AAEEAAACCyrJCyqRCypPAAAcAAAEAAIqAAC8AAFyCz7BCziLCzhPCy8nCyzXAAAaCy1TAAAYCy7FCy4hAAB-Cy6jAADUAABaAAA-CzKXCy_jAAH2CzJFCzEDCzDhAAH8AACsCzIJCzHhAAH8AACsAAC8AACyCzaJCzTjCzShCzPDAADiCzRRAAFIAAAiAACsCzZTCzYFCzXhAADoAACsAACyAADKCzgDCzfRCzehAABoAACsAADMAAC8AAAECz6FCzpTCzmjAADkCzohAADoAAHYCz5XCzsnAAAaCz4jCzxDCzwhAABgAACsCz3JCz2PCz1RAAAcAAIqAAAEAAC8AAEEAAFyAAACAABKC3oPC2lLC1MJC0pZC0UFC0DBAABEC0ThC0GDAAAAC0IjAADmC0ORC0LXAAAcC0NTAAAKAABeC0STC0RXAAAeAAAiAAFSAAFmC0ojC0XhAADmC0nBC0gTC0bXAAAeC0dDAAAoC0fRAAAKAAAiC0iDAAAoC0mRC0lXAAAcAAA-AABGAAFmAAFoC1LBC1KhC07jC0uDAADiC0wFAABgC02TC0zXAAAeC01RAAAKAAAiC06RC05XAAAcAAA-AABGC1JFC0-DAAAAC1ETC1BXAAAeC1DRAAAKAAAiC1IRC1HXAAAcAABeAAFSAAFoAABcAABKC2kDC1_ZC1qXC1dFC1ahC1TRAAFKC1VnAAICC1XjAAD-C1ZTAAAeAAFOC1cBAAAoAAFmC1pjC1gBAAAoC1ohC1jRAAF6C1lTAAAeC1nnAADUAADQAAFmAAFoC1-RC11FC1uBAAAoC10hC1xjAAD-C1zTAABGAABeAAFmC19jC14BAAAoC18hC17TAAC6AAA-AAFmAAFoAAIEC2jBC2UjC2ThC2MXC2FFAABgC2HTAAAeC2JRAAGSC2LnAADUAADQC2SRC2PFAABgC2RTAAGaAAA-AAIEAABcC2cXC2bFC2YTAAAeC2aRAAFKAAFOAAFoC2iTC2hFC2gRAABGAAIEAAFoAABeAABKAAAGC3nFC3IDC23TC2wZC2vjC2shAAD-C2uBAAAoAAFmAABiC22BC21jC20hAABgAABcAABiAABKC3HXC3AZC2_jC28hAAD-C2-BAAAoAAFmAABiC3GBC3FjC3EhAABgAABcAABiAABKAAEkC3mJC3hTC3aZC3ZjC3ShC3PXAAD8C3RRAAC6AAAiC3YBC3VXAAGoC3XRAAC-AAAiAAFmAABiC3gBC3fhC3ejAABgAABiAABcAABKC3lXC3kRAAAcAAIqAAEkAAAGAAACAAAEDAFXC8mPC6nTC5QRC4hZC3wJAAAcC4KDC3zFAABGC3_jC32hAAC6C34LAAAeC3-NC37BAAAoC39lAAI2AAFmAAACC4JlC4InC4DNAAASC4FBAAAoC4HLAAAeAAACAACyAAFoC4gNC4NLAAAeC4XjC4QhAAC6C4SlAAI2C4WBC4VFAAC-AAAAAAFmC4fFC4aBAAC-C4ehC4dlAAG0AAFuAADiAAAAAAFsC5PBC4kLAAAeC4-FC4zhC4oDAABGC4wNC4rlAAGuC4tjAABgC4vJAAAcAAFuC4yJAAAcAAFsC41JAAAcC47NC46lC45nAAASAACsAABcC49DAABGAAFsC5ONC5JjC5ClAAI2C5IhC5FDAAGaC5HJAAAcAAAAAABcC5NlC5MnAAASAACyAAFoAAACAABKC6mDC6BFC5UJAAAwC5sBC5hhC5YnAAFAC5gNC5blAAGuC5djAABgC5fLAAAeAAFIAAA8C5jZAAAoC5rnC5mLAAAeC5qNC5plAAASAABcAAA8AACsC6AZC55hC5wnAAFEC54NC5zlAAGsC51LAAAeC53jAAD-AAFIAAA8C57LAAAeC5_jC5-nAADKAAB2AAFGAABKC6DLAAAeC6lNC6UBC6PjC6OJC6JhAAEAC6LZAAAoC6NlAAI2AABcAAGiC6TlC6SnAAASAACyAAFoC6kZC6djC6YlAAI2C6chC6bJAAD8AAGiAAFmC6jhC6iJC6hlAAGYAAFoAAGiAABgAABKAAACAAGKC8lFC8CDC7RLC6-ZC6xhC6unAAICC6wjAAD-AADuC6zBAAAoC69nC68lC63JAAAAC65NAAASC67RAAFKAAA8AAFmAAB2C7QBC7FhC7CjAABgC7EnAAB-AADuC7PnC7OlC7JJAAAAC7LNAAASC7NRAAFKAAA8AABcAACsAABKC7rZC7kjC7VhAAD-C7bJC7YBAAAoC7anAAFCAAB2C7dBAAAoC7jNC7ilC7hnAAASAAB2AAFmAABIC7qNC7plC7onAAASAADuAADkAABIC8BBC76jC7vhAABgC7zJC7ynAAFCAACsC75NC74lC73nAAASAACsAABcAABIC8ANC7_lC7-nAAASAADuAADkAABIAABKC8kRC8FJAAAcC8jNC8iLC8VBC8OhC8LjAABgC8NlAABkAADkC8QZAAF8C8UlC8TnAAASAACsAABcC8hZC8chC8ZjAAF6C8blAAG0AADkC8glC8fnAAASAAB2AAFmAABKAAF0AAFsAAGKAAA2DAENC-7TC92RC9PZC86jC8thAAC6C83BC8wFAAC-C82LC8zJAAAKC81DAAAoAACOAAB4C85nAADKAAB2C9IFC89BAAC-C9DLC9ADAABGC9CJAAAKAACOC9HhC9GnAAHcAADUAAEcC9OLC9NnC9MlAAFeAAFoAACyAAB4C91BC9gjC9bhC9UDAAGaC9WFAABgC9aJC9ZLAAAKAAB4AACOC9flC9enAADKAACsAABcC9uFC9nLC9kDAABGC9mJAAAKAACOC9thC9slC9rnAAFAAADUAAF-AAEOC90LC9zlC9ynAAFeAACyAAFoAAB4AABKC-6JC-5DC-cZC-LFC-ChC99LAAAAC9_jAAD-C-BlAAGYAAF-C-EBAAAoC-GLAAAAC-KjC-JlAABwAAFmAAEcC-VjC-ULC-PhAADmC-RBAAAoC-TlAABiAAFmAAB4C-blC-YBAAAoC-ahAAGYAABgAAFoC-4BC-rjC-khC-hFAABgC-jLAADiAAB4C-qlC-nLAABiC-pFAABwAAB4AABcC-zFC-uLAAAAC-yhC-xlAAByAAF-AAEOC-3hC-2lAAByAAFoAAC2AABKAAGKAAHgDADFDACLC_dDC_AJAAAAC_cRC_PZC_IhC_FlAAHuC_HjAAD-AADkC_KBAAAoC_OlC_NnAAFkAAB2AAFmC_bBC_WlC_ThAABkC_VnAAFkAACsC_ahC_ZjAABgAADkAABcAABKAAHgDABRC_wBC_pjC_ihAABgC_oJC_lZAABEC_nlAABiAABcAACOC_vlC_uJC_tnAAFiAADuAACOAADkDAAZC_5hC_4JC_1jAADmC_3lAAGYAADkAACOC__lC_-nC_9JAAFiAACOAAB2AAFmAABKAAGKAADyAAA2AAAEAAAuDO0JDIhRDEoDDBNHDAMPAACODAiNDAPXAAAiDARVAAA8DAhlDAaTDAVjAAFODAXLAAAKDAZnAAHiAADUDAgLDAdnAAHiDAfjAABiAADKAAAeAADYDAkXAAAiDA0TDAzVDAylDApjAADkDArLAAAKDAxnDAuFAABGDAwdAAEKAAAEAADUAAAIAAA0DBMLDBLlDBKVDA5jAAFIDBBhDA8BAABoDBAdDA_nAAEKAADKAAAEDBJZDBIdDBFBAAE8DBHFAAAAAABgAAAEAAEyAAA0AAAIAAAeDCvFDBQLAAAADCCNDBTVAAA8DBtXDBWPAAAcDBYTAABGDBelDBbnAAFiDBdjAABwAADUDBsjDBlBDBkdDBjnAADMAAAYAADyDBrhDBqdDBpnAADMAAAYAADyAAFmAADkDCBlDBwTAABGDByjAABwDCAdDB7hDB2BAAByDB6PDB5ZAABcAACoAAAeDB_BDB-ZAACqAAEyAAD2AAAuAADYDCYPDCFXAAAcDCHTAABGDCXlDCWVDCLnAAAUDCVdDCShDCPBAABoDCRZAABcAACoDCUjAABmAADKAAC0AABIAAEkDCulDCbTAABGDCtVDCsdDCfjAABmDCnhDCiBAABoDCmXDClZAABcAACoAAAeDCrBDCqZAAE8AAEOAAEcAAAEAABIAAAIDELlDDaVDCzNAAA8DDJLDC2jAAFIDDInDC5PAAAUDDBBDC8hAABoDDAZDC_dAAE8AAAEAAC2DDHZDDETAAAKDDGXAAAaAAA-AACoAACyDDZPDDMnAAAUDDYdDDTBDDQZAAE8DDShAABoAACsDDXhDDWZAABcAACoAAB2AAACAAB4DD2TDDdLAAAKDDxNDDwPDDhXAAAcDDpBDDkhAAByDDmjAAFODDonAAASAACyDDvZDDsjAAFODDunAAASAACyAACoAAB4DD1PDD0XAAAcAAECAAB4DEKXDEJdDEGNDD7nAADMDEBBDD-ZAACqDEAhAAByAACsDEFhDEEZAABcAACoAAB2DEIPAAAcAAEYAAA2AAA-DEfNDEOVAAA8DEeTDEdXDEcjDEXBDEULAAAKDEWPAAAcAAB4DEZLAAAKDEbPAAAcAAB4AAFoAADYAADcDEnLDEmPDEjTAAAKDElXAAAcAAA-AAAIAACkDIgHDHTFDFaXDEtPAAAcDEvLAADIDE7nDEyjAACyDE6lDE1NAAFiDE3VAAAaDE5TAAA-AABIAAF-DFZjDFSNDE_TAAA-DFBVAAA8DFJBDFIdDFFZAADODFHhAABgAACsAADyDFRhDFQZDFPdDFOlAABcAAAYAADyAAAoAACQDFYlDFVVAAGGDFXTAAA-AABIAAAIAADUDGCTDFpVDFePAAAMDFgNAAA8DFolDFjnAAIQDFlLAAAKDFnjAADkAADUAAAIDFrPAAAMDGBlDGANDFvLAAAKDFxjAAFODF5hDF0BAAHyDF4dDF3ZAABcAAAoAAAuDF_BDF-ZDF9dAADSAAAuAAEOAAEMAAA0AADYDGyjDGVLDGGnAACyDGOlDGJNAABiDGLVAAFIDGNPAAB4AAA0DGUVDGRPAAB4DGTNAAA8AAAIAAAaDGdNDGYVAAA8DGclDGbPAABsAAAeAADYDGfnAACyDGxlDGwdDGnhDGkBAABgDGmZAABcAAAoDGvBDGuPDGtVDGsZAAEgAACsAABIAAAeAACQAAC0AAEkDHSlDHRnDG8PDG3NAAASDG5VAAAUDG7LAAB4AABIDHQLDG_NAAAkDHHhDHCBAAB2DHGdDHFZAABcAAAoAAAEDHPdDHOBDHNVDHMZAAEuAAEyAAA0AAEwAAAEAAAeAADKAABeDH9XDHWPAAAcDH8LDHpNDHgnDHbTAAAKDHdVAAA8DHflAAFiAAEsDHojDHjVAAA8DHlTAAAKDHnlAABiAAEsAADeDHrTAAAKDH7VDH6lDH1BDHwhAAG-DHyjAAFIDH0nAAAaAADeDH3jAAFIDH5nAAAaAADeAAAIAABQAABWDIfTDIALAAAKDIUNDITPDIEVAAA8DISlDINBDIIhAABuDIKjAAFODIMnAAASAADeDIPjAAFODIRnAAASAADeAADYAABWDIePDIdVDIclDIZnAAAUDIbjAADkAADeAACiAAEQAABWAADWAACADMjDDMiXDLBTDJgVDIzNDIoHAADgDIqLAABIDIsPAAA0DIwjDIvFAAAgAAB4DIyFAAAgAAB4DJBPDI2LAAAeDI4FAAAwDI6HAACODJAlDI9jAADkDI_nAAAaAACyAACkDJflDJMHDJFFAAA-DJHjAADkDJJLAABqDJLnAAAaAADUDJOjAADkDJcLDJVBDJSFAAAADJUnAAAaAACyDJbZDJYFAAAADJanAAAaAACyAACoDJenAAAaAADUAAAIDJwPDJjHAACODJlFAAAwDJvlDJsNDJpnAAASDJrjAAI2AACyDJuLAAAeAAEIAACmDLANDKHLDKGlDJ1nAAFeDJ3HAABqDJ_BDJ6hAAByDJ8FAAAADJ-jAABiAACyDKFZDKCjAABiDKEFAAAAAACyAACoAACmDKhHDKMnDKLlAAHiAACmDKgjDKPFAAA-DKZhDKSBAAD2DKYZDKXdDKWlAABcAACmAAD0AACaDKfZDKeBDKddAACqAAD0AAB-AACsAADUDKxBDKojDKnlDKmFAABwAAB4AACmDKwlDKrhAAByDKvZDKudAACqAAD0AAEOAACmDK_ZDK4jDK3lDK2FAABwAAB4AACmDK-lDK9hDK8dAABcAAD0AAEcAACmAACoAABUDMBVDLeHDLFNAADgDLHPAACODLdLDLclDLLnAAAaDLNFAAAADLVhDLQBAAG-DLUZDLTdAABcAAAEAAC-DLbBDLaZDLZdAAEaAAAEAACsAAE-AAAIAADEDMAFDLhLAAAADL_PDLkNAAA0DL6jDLvBDLonAAFCDLudDLrZAAE2DLthAABgAACsAAEeDLxnAAFCDL5ZDL4hDL3dDL2lAABcAAEiAAEeAAB2AACoDL-lDL9nAAAaAADGAABiAADEAADaDMhlDMYNDMNHDMGnAAHiDMMjDMJLAABiDMLPAACOAADEAADGDMXFDMQLAAAADMWPDMTnAAASDMVjAABwAADGAADEAADaDMgPDMfLDMcFAAAADMeHAACOAADaAABIAABUAACmAADCDOzHDOyXDNlTDNMVDMpFAAA-DM7LDMyjDMtNAABIDMvPAAAeDMxlAADkAAAIDM6nDM1NAABIDM3PAAAeDM5lAAAaAAAIAADeDNDjDNCPDM_NAAA0DNBlAADkAACiAABWDNLPDNGNAAA0DNKlDNJnAAAaAADeAABiAABWDNOFAAA-DNaLDNZlDNWNDNTnAAFeDNVjAABiAADeDNYPAAAeAABUAACmDNkNDNjPDNilDNfjAAI2DNhnAAASAADeAACmAABWAABCDOXVDOWFDOFLDNwjDNrNAAECDNtPAAB4DNvlAAGGAAAIDN6BDNzNAAECDN1PAAB4DN5lDN4nAAAaAADGAAAIDOEhDN9NAAECDN_PAAB4DODlDOCnAAAaAADGAAAIAAGaDONjDOIlAAGGDOMNDOLPAAA0AADEAAEiDOVPDOQNAAA0DOUlDOTnAAAaAADGAABiAADEAABGDOxFDOwlDOnPDOgjDOdLAAB4DOfNAABsAABIDOmnDOjNAAASDOlLAAB4AABIAADGDOvLDOuNDOrjAABiDOtnAAAkAADGAABUAADEAACmAABGAADCAACADX6PDTzLDRENDPlXDO6VAAA0DO8TAAAeDPOHDO_FAAB4DPJlDPCjAABiDPEnAAASDPIDDPHRAAAiAADGAADeDPNRDPMDAAAiAAEsAACmDPcFDPTRDPSDAAFKAACADPblDPWnAAASDPadDPZjAABiAADGAAD0AACmDPklDPfnAAASDPjdDPijAABiAACyAAA2AADcDQVHDPwnDPplAAASDPvVDPsTAABIDPujAADUAABeAADYDP-TDPzVAABIDP9RDP8lDP3DAAAWDP5FAAB4DP7jAABiAADeAAAaAADCDQUjDQBFAAB4DQLBDQKDDQJRDQGVAACGDQIlAABiAAAaAADCAADWDQTDDQSRDQPVAACGDQRlAABiAAAaAADCAADWAADKDQpVDQYTAABIDQijDQhFDQcnAADUDQgDDQfRAABCAADCAACAAAA-DQoFDQnRDQmDAABCAACAAADCAAA-DRDlDRCdDQtjAABiDQvnAAASDRBTDRADDQ5ZDQ4FDQ1BAAHaDQ3RAABGAADCAACyDQ_hDQ-BDQ9FAABkAACyAACoAACsAACAAADKAAAuAADYDSaXDRdHDRITAAAeDRclDRVVDRMFAAB4DROjAAH2DRQnAAAaDRUDDRTRAAAiAADGAADeDRXFAAB4DRbDDRaRAAAiAAA8AAAgAACIDSZlDSYDDRzVDRinAAAaDRkjAAH2DRyFDRrBDRoRAAFKDRqTAAAeAADGDRxZDRuRAAFKDRwTAAAeAADGAACoAACyDSXRDR2FAAFKDSWdDSHjDSABDR7hAAGSDR9nAADUDR_ZAAGOAACsDSGZDSDnAADUDSFhAABcAAB2AACoDSPZDSKhAABcDSOBDSNnAAGWAACyAABgDSVhDSUBDSTnAAG4AACyAACoAAC2AABOAAA8AACAAACIDTyVDTVHDTURDSzTDSgDAAAWDSylDSjnAAAYDSrBDSmhAAIcDSoFAAB4DSqjAADkAADeDSxZDSuFAAB4DSwjAADkAADeAAAoAACIDS1FAAB4DTTDDTChDS7BDS6lAABoAACIDTBdDTAlDS_ZAABcAADAAACIAABODTMZDTHBDTGdAAE8AABODTLjDTKnAADUAAFAAABgDTSjDTRlDTQnAADUAACsAACIAAEyAADWAADCDTxDDTwRDTvlDToFDTbnAAFwDThBDTeTAABGDTgjAABmAADKDTnZDTkTAABGDTmjAABmAADKAACoDTuTDTrjAADkDTtnAAAYAACyAAA-AACIAADCAACAAAESDWFNDVKXDUfHDT4VAAA0DUOlDT7nAAASDUNjDT-TAAI2DUAFAABsDUIBDUHdDUGDDUFRAAAiAAAKAAAAAACYDUMDDULRAAAiAAAKAAAAAAEmDUeTDUdjDUSFAAA-DUYBDUXRDUWDAAAiAAAAAACmDUcRDUbDAAAiAAAAAACmAAEWAAEqDVJFDU6lDUjnAAASDU5jDUmTAAI2DU4DDUpVAAA0DU3dDUwhDUtBAABgDUvZAABcAACoDU2BDU1RDU0ZAAGUAACsAAAKAAB2AACYAACAAAEmDVIjDU9VAAA0DVHRDVGTDVDBDVCDAABGAACADVFDAABGAACAAAEqAACmAAEWAAB6DWETDV9HDVslDVPnAAASDVrjDVSFAABsDVeBDVVhAABuDVdRDVYVAADkDVcZDVbdAAC4AAAuAACsAADCDVqZDVpRDVoDDVjVAACGDVndDVmhAABcAACUAAAuAAAAAADCAABEAAEmDV8VDV7jDVwnAAGADV6RDVzDAACGDV3BDV2FAAEYAAAADV5FAAEYAAAAAADCAAEWAADYDWDRDWCFDWBDAABGAACAAAB6AADCAAEoDX5lDX4dDXbVDW2TDWhFDWenDWNHAAIMDWPjAADkDWVBDWShAADoDWUZAADqAADmDWdDDWcZDWZRAABGDWbXAAAaAADCAACoAACADWgjAADkAAEmDWjjAADkDW1HDWshDWrnDWoBAAB2DWqZAABcAABEAAEmDW0DDWznDWwRAAEKDWyXAAAaAADCAAEmAAAAAAB6DXaXDXZRDXKDDW7HAAAiDW9nAAAaDXJFDXEhDXBBAABoDXDZAABcAACoDXIZDXHBAAE8AAB2AACsAAB6DXYFDXXHDXOjAAGGDXUhDXRBAAG-DXTZAABcAAAoDXWnAAAaAAEmAACAAAAAAAAKAAEoDX3XDXwFDXvTDXgHAAA-DXqhDXnBDXknAAFADXmjAABgAAEmDXpZAABcAACoDXuDDXtRAABGAAA8AACAAABIDX2DDX1RDX0HAAAiAAB6AAA8AAAAAAESAABOAACIAABM"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1041
