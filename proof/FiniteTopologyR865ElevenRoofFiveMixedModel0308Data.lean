module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0308

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1856, 1408, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 68, 72, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [65], [130], [72], [132], [136], [257], [258], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49258, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨540778, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540864, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨540684, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541589, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨921, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1283, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨1690, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨543376, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543904, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨546816, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296598, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295078, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786598, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295104, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3078, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨297994, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨301056, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5130, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨300038, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45312, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42250, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297616, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6156, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨2309, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨553216, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29120, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨197376, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨5318, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨545798, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24581, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨222726, ⟨[(2,6), (3,6), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨40969, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨223744, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨221340, ⟨[(3,6), (4,6), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [72]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨221264, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨5228, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨28940, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨51856, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25862, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨25952, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨46083, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791558, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196693, ⟨[(0,6), (3,6), (1,7), (3,7), (0,10), (1,10)], [65]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨395776, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨329984, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨608512, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨674304, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨1622, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨242774, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51465, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201875, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨237712, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2505, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨197974, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨360457, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589833, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201104, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨352256, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨24777, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨671824, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨393296, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨27289, ⟨[(0,6), (4,6), (1,7), (4,7), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨426128, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655504, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417945, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨26880, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨198147, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨242176, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395673, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨327685, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨393372, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨199763, ⟨[(0,6), (2,6), (1,7), (3,7), (2,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨25500, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨25424, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨243792, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨853, ⟨[(0,6), (3,6), (1,7), (3,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨418560, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨393989, ⟨[(0,6), (3,6), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41872, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590736, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590684, ⟨[(3,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41820, ⟨[(3,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27651, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨697088, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨630784, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨655452, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4666, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨591264, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42400, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6250, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨55296, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591302, ⟨[(2,6), (3,6), (3,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42438, ⟨[(2,6), (3,6), (3,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30729, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨590021, ⟨[(0,6), (3,6), (3,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196761, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨198042, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [68]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197936, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨198313, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨47109, ⟨[(0,6), (3,6), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361888, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1449, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨361738, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327881, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨6310, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329056, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨41123, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328966, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨47203, ⟨[(0,6), (2,6), (2,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329132, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [72]⟩⟩,
  .edge ⟨4361, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨606213, ⟨[(3,5), (4,5), (0,6), (3,6), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨198245, ⟨[(0,6), (3,6), (2,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨607584, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨607494, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (2,8), (0,10), (4,10)], [68]⟩⟩,
  .edge ⟨1381, ⟨[(0,6), (3,6), (2,7), (3,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨30883, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨591212, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591114, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨245849, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50778, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨247401, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨247130, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327779, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨49318, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221238, ⟨[(2,6), (3,6), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨245909, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196659, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨225958, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201379, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨250373, ⟨[(3,5), (4,5), (0,6), (3,6), (1,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201413, ⟨[(0,6), (3,6), (3,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨41157, ⟨[(0,6), (3,6), (3,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4549, ⟨[(0,6), (3,6), (3,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨247461, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51770, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201225, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297530, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295018, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨305408, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨426042, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396336, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨332224, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨856320, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332044, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [72]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2403, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨226454, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨225984, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨393270, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨2614, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨330755, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨397836, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨53509, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨430592, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199267, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨922112, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43370, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303109, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨198992, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨545029, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨790789, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨397717, ⟨[(0,6), (3,6), (1,7), (4,7), (0,8), (4,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨4515, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨422409, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨422969, ⟨[(0,6), (4,6), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨922672, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917562, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨431152, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417843, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨423059, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨419331, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨422563, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨53814, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨398396, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨3274, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨545334, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54278, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50838, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594517, ⟨[(0,6), (3,6), (1,7), (3,7), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659968, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4700, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨225804, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [72]⟩⟩,
  .edge ⟨659797, ⟨[(0,6), (3,6), (1,7), (3,7), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594176, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222816, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394848, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨199173, ⟨[(0,6), (3,6), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨595973, ⟨[(0,6), (3,6), (3,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592140, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543290, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542298, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427530, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394758, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [68]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656906, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658026, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658522, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655418, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50537, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨550154, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202901, ⟨[(0,6), (3,6), (1,7), (4,7), (3,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨296297, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657932, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42348, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673376, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨697648, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨673286, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (2,8), (1,10), (4,10)], [68]⟩⟩,
  .edge ⟨697686, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [68]⟩⟩,
  .edge ⟨550304, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548873, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨427680, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545888, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45653, ⟨[(0,6), (3,6), (1,7), (3,7), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300128, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791120, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791648, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24675, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨303203, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,9), (4,9)], [65]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199068, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [72]⟩⟩,
  .edge ⟨786538, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198966, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨53840, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29273, ⟨[(0,6), (4,6), (1,7), (3,7), (1,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨792576, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨298144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201018, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,10), (1,10)], [68]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789664, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43669, ⟨[(0,6), (3,6), (1,7), (4,7), (1,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨698885, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨658112, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657056, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44197, ⟨[(0,6), (3,6), (2,7), (4,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2716, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨3244, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52234, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365571, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43276, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658086, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43430, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43456, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360611, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543139, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788745, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789136, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789514, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨306179, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨201052, ⟨[(3,6), (4,6), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [72]⟩⟩,
  .edge ⟨545123, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545360, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨661584, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨202841, ⟨[(0,6), (4,6), (1,7), (3,7), (3,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨199369, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨50597, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29034, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨199733, ⟨[(0,6), (3,6), (1,7), (2,7), (2,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨201785, ⟨[(0,6), (4,6), (1,7), (2,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BX8ZAg5nAIyXAAFlAAHaAAHdAAAeADpFAByNAALHAAA4AANPAABcAAzBAAQhAAGUAASRAAA6AAcDAAbbAAWfAADkAAYLAAAGAAaVAAAoAADmAACMAAojAAfTAAGEAAjVAAiLAABmAABUAAnfAAmJAAIOAAAYAADqAAsfAArbAADkAACMAAyVAAxJAAwTAABYAABEAACWAADqABZJABGDAA3TAABYAA_hAA6RAAGMAA8VAAAoAA-LAAAGAADoABBVAAAoABDLAAAGABFjAAIOAADiABOhABJRAAGMABNVABMLAABmAABUAAAWABYfABRTAABYABTjAAIOABXVABWLAABmAABUAACeAACGABrjABcTAAGEABqRABfhAAGMABlDABiLAAAGABkVAAAoAAAUABpLABoVAABmAAAYAABUAAASABxhABwbABvfAADEAACWAACaAADcAB0HAAA4ACufACLbAB4BAADkAB6hAADEACKPACDLAB-RAAAyACADAADuACCVAAA-AAAWACFRAAAyACJVACIDAAAoAAEUAADwAADsACthACOBAAGUACsPACRRAAGMACdLACYTACVDAADuACXVAAA-AAAWACaDAADuACcVAAA-AAAWAClTACkDAChJAAA8ACjVAAAoAABoAAHMACrJACqVACpDAAAoAAHMAABoAACsAACOAACMADoPADXLADIhAC9jAC0TAAGEAC2RAAGMAC4BAAGUAC6DAADuAC8VAAA-AAAWAC_RAAGMADBDAADuADDVAAA-ADHTADGBAAGUAAAWAAGcADKDAADuADMVAAA-ADSjADRRADQBAAA6AACGAADqADWRADVBAAA6AACGAADqADnDADghADbBAAGUADdRAAGMADfVAAAoAAGoADiVAAAoADmRADlBAAA6AACGAADwAAACAAAEAGfNADsPAABcAFMjAEVhADwJAAIOADyTAAGEAEGfAD1RAAGMAEDHAD4BAACIAD-DAD7LAADQAD9VAAAuAAAUAECVAEBLAABmAAAMAAAWAEFbAADEAACqAEQDAEPHAEKRAAGMAEMLAADQAEOVAAAuAAAUAAAAAEUVAETLAABmAAAiAAAgAFLBAE0DAEjHAEaLAADQAEcVAAAuAEeRAAD6AEgJAAIOAEiTAAGEAAAUAEpRAEobAEnfAAAyAAAAAACMAErJAAIOAEzbAEyfAEvLAAD2AExVAABqAAD4AAAAAACMAFCfAFBbAE4RAAAyAFAVAE7JAAIOAE9HAABOAE_LAABmAABUAAD0AACMAFKLAFFVAABmAFHJAAIOAFJTAAGEAAAgAAAiAACkAFyfAFlbAFQRAAAyAFiBAFTHAABOAFbDAFWLAAD2AFYhAADEAFaVAABqAAD4AFhJAFeTAABYAFghAADEAABEAACmAFkhAADEAACkAFxhAFwBAFpHAACIAFrRAAGMAFvJAFuTAABYAACyAACmAABKAACMAGeHAGJDAF-BAF3RAAD6AF5LAADQAF7VAAAuAF9hAACIAADmAGIhAGBRAAGMAGHbAGELAADQAGGVAAAuAAIUAABKAACkAGdLAGUBAGNVAABmAGTTAGQhAACIAGSJAABYAACWAAGeAGWVAABmAGcTAGbbAGaJAABYAACWAABKAAGeAAAiAAAAAIhPAHahAGjRAAGMAG3jAGwBAGnHAACIAGpTAAGEAGrJAACYAGvfAGubAADEAACsAAAAAG2bAGzTAAGEAG1JAACYAACwAABKAHFLAG8TAG7JAAA8AACSAHEbAHDBAHAHAACIAHCfAADEAAAAAAC0AACyAHZDAHSBAHJHAACIAHNbAHMfAADEAAAAAHRTAHQJAAA8AACSAACyAHYTAHXVAHWJAAA8AACSAAEEAAC0AAAGAIgBAIJDAHkRAHfHAAD6AHjbAHifAAAyAAAAAACMAH6jAHvLAHoHAABUAHqTAAGEAHubAHtfAADyAAAAAACMAH5VAHyHAAAuAH0JAACYAH4bAH3fAABqAAAAAACMAADwAIIbAIBLAH-HAABUAIAfAADyAAAAAIHVAIEHAAAuAIGfAABqAAAAAADwAACMAIVjAIULAINVAAA-AITRAIQTAAGEAISJAACYAAB4AAD0AAAGAIZVAIYLAAA-AAAGAIfRAIeTAIdJAAA8AACSAAGeAAD0AACkAIxfAIqbAIlhAADEAIpBAIoHAABOAABSAACkAIwBAIvHAIuhAACIAACMAABSAABKAAAEASoRAI1hAAGMAOVFAK6dAJXNAI6HAAAOAI8BAAFcAI-PAAAKAJEVAJBDAABIAJDLAAHCAABUAJKTAJHJAAIMAJJjAAGEAADcAJSjAJNJAACQAJRDAJQLAAAGAAAUAAAYAJWDAJVLAAAGAADiAACeAJZBAAFcAJbHAAAOAKflAJ4VAJfDAABIAJpjAJiTAAFUAJoJAJlLAAFoAJnPAACYAABUAABYAJxPAJsLAAA-AJwJAJvTAAA8AAFSAAEcAJ3JAJ2LAJ1TAAAUAAISAABUAADcAKMTAJ7jAAFUAKDPAKCLAJ_DAAAkAKBJAAA8AACoAABmAKLDAKGbAABAAKKJAKJLAAF8AABmAADcAAF6AKeLAKVPAKQDAAAkAKUJAKTjAACYAACeAABYAKdJAKcDAKZbAABAAKbjAAFGAAISAAF6AABYAABmAK5fAKoVAKjDAABIAKnPAKmLAAA-AAEUAADsAKwjAKvPAKsTAAGEAKuJAACYAABYAADsAK4TAK3JAK2DAK1LAAF2AABmAAFKAACSAABwAACGAMilALhNAK-PAADOALAHAAC2ALITALDjAAFUALFBAAFeALHJAAHIAADcALOVALLLAAHKALNDAABsAABUALQBAAFeALcDALXJALUjAACSALWLAAAGAADiALbbALaLAAAGAAAUAACUALgJALfjAACSAACeAAAYAL5jALkTAAFUAL4JALnPAACYALpHAAC2ALxDALsVAABsALuBAAFeALwLAAFGAABmAL3fAL2LAL1VAAFoAAF6AABUAAAEAABYAL7BAAFeAMJDAL-HAAC2AMEPAMBVAABsAMDLAAAkAABmAMIbAMHfAAAyAAAEAACOAMLHAAC2AMZPAMULAMPVAAA-AMTJAMSTAAA8AACeAACoAMYJAMXTAAA8AAFSAAEcAMhJAMgLAMfVAMeTAAAUAAISAAF6AABUAADcANuNANBBAMmPAAEoAM4TAMpJAACwAMxVAMsHAAD6AMuDAAAWAMwLAAEEAABUAM1fAM0bAAAyAACMAM3jAAGEAACWAM8fAM7bAAAyAACMANAJAM_jAAGKAABwAAA2ANXDANSHANFVAAAuANLJANITAAGGANKjAADGAABwANNLAAAGANRTANQjAAGEAAE4AAAUANWfANVbAAAyAACMAACGANtVANoHANbPAABSANnbANefAAAyANiJANhLAABeAAH8ANmTANlLAABeAAH8AAA2AACMANsfANrbAAAyAACMAACGAAFKANyfANxbAAAyAACMAOUPAOHDAN6TAN3JAAA8AN5jAAGEAACSAOGjAOBHAN-LAABUAOAVAAAuAABmAOFBAOEJAACYAABYAACGAABwAOPLAOKVAAA-AOOBAONHAAD6AAAqAAFKAOTHAOSBAAD6AAEUAAACAAAEAQvTAOYjAAGEAP8NAPFdAOcPAAAKAOeJAAIMAOwLAOlHAOiDAAAIAOkVAAHCAAAoAOvlAOoVAAHCAOqbAABAAOuBAOtDAAIKAAAoAADcAACmAO6BAOzHAAD6AO5lAO4DAO3VAAAWAAHuAABUAACmAPElAO9bAABAAPDDAPCHAPBVAAAuAAIYAADcAAEcAACkAPjlAPIPAADOAPcHAPTDAPMLAAHSAPOBAAD6APQJAAHIAPSVAAAuAAIYAPVBAAD6APXJAAHIAPbLAPaVAAHKAAAoAAEcAPeJAAHIAPifAPhbAAAyAABWAAAAAP7BAPmHAAD6AP2PAPvDAPqLAAFiAPubAPtfAAAyAAAAAACMAP1VAPyJAAA8AP0LAAA-AAFGAAAoAP6fAP5bAAAyAACMAAAAAACkAQMBAP_HAAD6AQLPAQGLAQDVAAA-AQFDAAFiAAAoAQKDAQJVAAAWAABmAAAGAABSAQuJAQPPAAA8AQffAQeHAQZDAQUbAAAyAQWLAADIAQYVAAAuAABmAQdLAQcVAAAUAAAoAAAGAABSAQtlAQsHAQnDAQkVAAAuAQmLAADIAABmAQrLAQqVAAAUAAAoAAAGAABSAAAmAABuAR_BARaVAQzHAAD6ARFPAQ2LAAA-ARCNAQ5dAAAKAQ7lAADOAQ9DAAAWARBJARAjAACYAABwAAFIAREDAAAWAAAGARZJARYNARNdARKLAAHCARMDAAAWAABUARTlARQLAAHKARSDAAAWAABUARXbARWfAAAyAAAAAACMAABSAAHsAR-DARvLAReHAAD6ARgPAAFiARuNARjdAAIKARtJARobARnfAAAyAAAAARsjARrlAACSAACMAABQAAHsAABSAR9NAR6PARzdAAAKAR1lAADOAR5jAR4JAACYAAAUAABwAR8HAAD6AAHuAABmAAAoASnjASmlASVNASEPAADOASGJAACSASOLASNHASKDAAHSASMVAAHKAAAoAAHsASUDASTHASSVAAAuAAAUAAHsAAFIASlJASYPAACYASkHASfLAScDAAFqASeVAAFoAAAoASjDASiVAAAuAABmAAAGAABSAABYAACkAAGSAZqlAVxNATeFAStHAAC2ASvPAADOAS1VASyDAABsAS0LAAHKAABUATNBATCTAS5jAAFUAS7hAACkAS9JAAHIATBDATALAAAGAADgAADeATEhAACkATIJATHjAACSAABEATMDATLLAAAGAAAUAAAYATXTATQjAAFUATWDATTJAAHIATVLAAAGAADoAAAWATdJATcDATbLAAAGAADoAAAWAAASATgPAADOAUiTATjjAAFUAT3LATmVAAHKAT2DATpHAAHSAT1BATwbATtdAAHMATvfAAHOAAAAATyJAAHIAT0hAAEUAAHQAAA6AAAoAUhBAUQHAUHbAT8dAAG-AT-fAABOAUGDAUBJAAHIAUDVAAAuAUFhAACIAADgAAEWAUJJAAHIAULhAACIAUPDAUOVAAAuAADgAAHUAUSJAAHIAUgDAUfhAUabAUXfAADEAUZdAACMAAAAAUefAUdVAAHyAAHuAAH0AAHQAABUAAA6AVGHAUpLAUmDAAHSAUoVAAHKAAAoAVFBAU2bAUthAACIAUxJAUwjAACSAABEAU1DAU0VAAAuAAAUAAFIAU8JAU5hAACIAU7jAACSAABEAVEfAU_hAACGAVDDAVCVAAAuAAAUAAFIAAC4AAA6AVwJAVfVAVKLAAHKAVUbAVNjAACSAVThAVQfAADEAVSdAACMAAAAAABEAVefAVXjAACSAVdBAVchAVbDAAHyAABUAABEAAA6AAH0AVvBAVuDAVtLAVobAVldAAHMAVnfAAHOAAAAAVqjAACSAVshAAEUAABEAAHuAAAoAAA6AAHsAXjFAV0HAAC2AWSDAV3VAABsAWRLAV6PAAAkAWQBAWLdAV-hAACkAWETAWBjAAFUAWDJAAF8AAFaAWKJAWHbAABKAWJjAAFGAABEAABYAWPbAWOfAAFYAAAEAACcAACCAABmAXcBAWvbAWWhAACkAWijAWZTAAFUAWhJAWcPAACYAWgLAWfVAAFoAAF6AABUAABYAWuJAWnPAWmTAAA8AABEAWtLAWsVAWrTAAAUAABEAAF6AABUAAFaAXLTAWyjAAFUAXCVAW5PAW2JAAA8AW4hAACkAAFaAXBdAW8hAACkAXAJAW_LAAAUAABUAAFaAACcAXKfAXFhAACkAXJJAXIPAAA8AAF6AAFaAAA0AXbdAXOhAACkAXaJAXTPAXSjAACYAABEAXZLAXYVAXXjAAFoAABEAAF6AABUAABYAACcAXiPAXhLAXgVAAA-AAAWAAFAAACCAZpBAYaHAX9jAXoTAAFUAX8JAXvLAXsDAAFqAXuVAAFoAAAoAXxPAACYAX3bAX0fAABOAX2dAAG-AAAEAX7VAX6DAAAuAAAGAABmAABYAX_hAACIAYZJAYIVAYHTAYEDAAAuAYGLAAAUAAAGAABEAYQbAYPDAYOLAYNTAADIAABEAABmAAAoAYYdAYXDAYWLAYVTAADIAABEAABmAAAoAACcAAFaAZoPAYhjAYeTAAFUAYgJAACYAABYAZHVAYkLAAA-AZGDAY1bAYofAABqAYwJAYrTAAA8AYvdAYuhAACMAABEAAAAAY0hAYzdAACMAAAAAAFaAY9JAY8fAY5TAAA8AY7hAAHyAABEAAH0AZFTAZEdAZDfAZChAAHyAAFaAAH0AACcAABYAAAGAZnDAZUbAZPhAZMfAADEAZOdAACMAAAAAZTJAZSTAAA8AABEAAFaAZmLAZdJAZcfAZZTAAA8AZbhAAH8AABEAAH0AZlTAZkdAZjfAZihAAH8AAFaAAH0AACcAABYAABmAAAoAABSAAA6AeEVAb5TAa2dAaNNAZ-FAZxJAAIMAZzHAAAOAZ1PAAAKAZ3jAAGEAZ9BAZ6DAABIAZ8LAAHCAABUAACiAaAJAAIMAaCjAAGEAaEPAAAKAaMHAaLBAaIDAAAuAaKLAAHCAAFGAAA6AACmAalFAaQDAABIAaSHAAAOAaePAaVLAAA-AadfAachAaZjAAGEAabBAAD8AAFAAAByAAEyAakBAajfAaihAAD8AAByAAAmAACCAarPAaojAAGEAaqJAAA8AACSAa1HAa0BAavjAAGEAazfAayhAACIAAByAAAmAAA6AABSAb4bAbTPAa6jAAGEAa8JAAA8AbShAbHHAbABAACIAbCDAAAuAbGFAbFNAABSAACSAAA6AbJfAADEAbLLAAA-AbRDAbQFAbPNAABGAACSAAAAAAE2AAByAbnHAbmhAbXjAAGEAbZfAADEAblNAbeFAbdJAAGGAACWAbgDAAAuAbkLAbjBAACIAAA6AAAiAAAEAAByAbrfAbqhAADEAAByAb3NAb2FAb1BAbyJAbxhAAGCAAByAb0jAAGEAACWAAB8AAAAAAAEAACcAeDjAcyPAcPdAb-NAAAKAcKFAcBDAABIAcHBAcEHAAAOAcGJAACYAABYAcJLAAA-AAFAAcOBAcNJAACYAABYAAA6AcxbAciBAchhAcUJAACYAcWHAACIAcYfAADEAcaLAAA-AcgDAcfFAceNAABGAABYAAAAAAEsAAByAcwFAcrHAcmNAABSAcoDAAAuAcqLAAA-AAFAAcvfAcuhAADEAAByAAB8AAA6AACcAdmfAdFHAc-dAc3FAAAAAc9BAc6bAABOAc8hAACIAAByAAA6AdEbAdBBAABOAdDhAADEAAByAACcAdXBAdSdAdNFAdKDAABIAdMhAAD8AAByAdRNAdQJAACQAAHsAABSAdWbAdVhAADEAAByAACcAdlNAdkFAdfdAdcDAABIAdeJAACQAAASAdjbAdihAADEAAByAACcAAA6AACCAeCNAeBJAdqdAACQAd0FAdtHAADGAdzbAdyBAdxhAABuAAByAAB8AACcAeAbAd_HAd4DAAAuAd-BAd9LAd8hAACIAAByAAAiAAA6AAAAAACcAAA2AAAmAABwAg4hAfffAesBAepdAeKFAAD8AeaNAeNHAACIAePPAAAEAeVJAeSTAAHWAeUjAACQAABwAeZTAeYjAAGEAACmAAHsAecHAACIAeoPAejjAegJAACYAeiTAAGEAABYAenTAemJAAA8AACSAABwAABSAerbAADEAACcAfeFAfBNAe-dAexHAAAAAezPAAAEAe5JAe2TAAHWAe4jAACQAABwAe9TAe8jAAGEAACiAAASAfAbAADEAACcAfdLAfQTAfPDAfMdAfHJAAF2AfJHAAAAAfLjAAGEAACSAfObAADEAACcAAAWAfcJAfTbAADEAfbdAfWHAAAAAfaPAfZDAAEWAAAWAACCAACcAABYAABmAAA6AgFPAfsHAfjBAACIAfrFAfmNAABSAfqLAfpDAABUAAAWAABmAAA6AgEDAf1NAfwdAAAKAf0FAfzBAADaAAB8AAAAAgDbAgCLAf9jAf6JAACYAf8TAAGEAABYAgBTAgAJAAA8AACSAABwAABmAAE0AAAqAgfHAgebAgTTAgKBAACIAgSNAgRFAgOJAAGGAgQjAAGEAACWAAA6AAAmAgdJAgWBAACIAgcFAgbNAgajAADGAABwAAAmAAA6AAA2AAE0Ag3DAg2NAglFAgkLAAAGAAHcAg1bAgwJAgvLAgudAgrjAABaAgtBAAHMAAA6AAAAAAHcAg0TAgzjAAGEAACWAAA2AAE0AAAmAAAqAAByA-fHAqgPAkBFAg-NAABSAhAXAAA4Ai0RAhDBAAD6Ah3VAhGDAAAuAhgjAhPJAhKlAACmAhMhAACKAhOLAAA-AAEUAhfTAhSlAAFMAhabAhVfAAAyAhXhAABEAhZLAAA-AAEUAhcLAAA-AhehAABEAAEUAABYAhiLAAA-AhydAhlbAABgAhthAholAAE-AhsJAhrTAAA8AABwAACSAhxJAhwTAAA8AAFSAAEcAh2JAh1TAAA8AAB2AACQAibjAiIJAh7lAACmAh9hAACKAiDbAiCDAiBLAABUAABmAAFKAiHDAiGLAABUAABmAAFKAiaTAiLlAAFMAiTbAiOhAABEAiSDAiRLAABUAABmAAFKAiXDAiWLAABUAABmAiZhAABEAAFKAABYAipTAieJAAA8AiodAinlAiihAAE-AimDAilLAABUAABmAACoAACSAACQAizLAiydAitDAABUAixhAiwlAAE-AABwAACeAAB2AABmAjejAi7lAi4JAACmAi6TAAFMAABYAjdhAjCBAi_TAAEuAjBJAADcAABYAjIDAjFLAABUAjHVAAAuAABmAjYbAjRJAjQLAjNTAAA8AjPVAAA-AAAWAAFAAjXLAjWTAjVVAAA-AAAWAABYAAFAAjcLAjbVAAA-AAAWAAFAAAByAj8dAjhfAAAAAj1TAjkJAAA8Aj0hAjzlAjoBAACkAjuLAjrDAABUAjtVAAA-AAAWAjyVAjxDAAAuAAFAAABmAACSAAFaAj7hAj6lAj5bAACMAADCAABwAABEAkATAj_JAAA8AACQAAB2AnNBAlKDAkFLAABUAkHVAAAuAknNAkKXAABcAkMRAAD6AkghAkPlAADsAkbjAkWbAkTJAADcAkVTAAEuAAAUAkYJAADcAkaTAAEuAAAUAkfTAkeJAAA8AAE4AABwAkmdAkjfAAAEAklbAACOAADEAAB0AkpRAAD6AlJXAk8dAktfAADSAkvbAADYAk3jAk2hAkzTAAEuAk1JAADcAAAUAADEAk7JAk6TAAA8AADCAAG2AlEjAlDhAlATAAEuAlCJAADcAAAUAAEAAlITAlHJAAA8AACQAAG0AABmAlMRAAD6AmSXAlPNAABcAl3jAlkfAlTlAAAsAldhAlWTAAEuAlYJAADcAlcVAlbLAAA-AAAGAAB4AlfdAADSAljVAliLAAA-AAAGAAD0AluhAlnTAAEuAlpJAADcAltVAlsLAAA-AAAGAAB4AlyVAlxLAAA-AAAGAl2dAl1bAADYAADEAAECAl7VAl6LAAA-AAAGAmNdAmGJAl_TAAA8AmFlAmCfAAAsAmEbAADYAADCAAGeAmMlAmJfAAAsAmLbAADYAAG6AACSAmRTAmQJAAA8AACQAAG4Am-hAmhjAmWJAADcAmYTAAEuAmgNAmblAADsAmfVAmeLAAA-AAFIAAAoAABYAmzTAmsNAmllAADsAmnJAAA8AmrVAmqLAAA-AAFGAAAoAmyVAmvJAAA8AmxLAAA-AAAGAAAoAm9lAm2NAADsAm8VAm7dAm6LAAA-AAAGAAB2AAAoAABwAnMVAnLdAnKlAnHNAnEfAAAEAnGbAACOAADEAnJLAAA-AAAGAAByAAB0AAAoAo3XAnQNAABcAoClAnTfAAAsAnhhAnWRAAByAncVAnZLAAA-AnbDAAAuAAAGAngDAnfLAABUAAEEAAAWAnnVAnkLAAA-AnmDAAAuAAAGAoBdAnuTAnrJAAA8AntjAABwAABuAn6RAn1DAnyLAABUAn0bAACcAADEAn5JAn4bAACcAADEAAB4AoAjAn_DAn-LAABUAAEEAAAWAABEAAD8AoiDAoFVAAAuAohhAoQJAoJTAAA8AoLLAABUAoPRAoOjAACKAAGQAAEEAogjAodRAoYbAoVTAABEAoXLAABUAAAUAoaLAABUAocTAABEAAAUAofLAABUAAEEAACSAACkAo2hAo1LAomVAAA-AouTAotRAoqJAAA8AosjAABEAACSAAAWAo0jAozRAoyJAACKAAB4AAAWAAGeAAAGAACkAqfRAp-DAo7VAAAuApjTAo-JAAA8ApYhApTNApMbApDdAABCApFfAAAyApHLAABUApJjAABEApLlAAE6AAE4ApOlAAE6ApQLAABUApSjAABEAAE4ApVjAABEApXLAABUAABmApidApfNApcfAAAEApebAABCAADEAphLAABUAABmAAD8ApzjApmLAABUApyNAprhApqJAACKAAAUApxdApufAAAEApwbAABCAADEAAD8AABmAp7NAp6dAp3fAAAEAp5bAABCAAHkAAB2Ap9LAABUAABmAqeVAqBLAAA-AqdNAqWhAqFlAAE6AqRTAqMbAqJJAAA8AqLjAABEAAFGAqOJAAA8AqQjAABEAAFGAqVjAqUJAACKAAFIAABwAqcdAqZfAAAEAqbbAABCAADEAAD8AAAGAAAoAAA6AzMfArtXAqkFAAA4AqmlAAAsArsNAqpdAADSArFBAq0DAqtLAADQAqvVAAAuAqxRAAD6AqzbAABOAAG8Aq2RAAD6Aq6VAq5LAABmAAAkArEhAq_jAq-bAABOAABkArDTArCJAABYAACYAAGeAAD0ArrhArWDArVbArKRAAAyArQTArNJAABYArPjAACgAACYArUJArTjAACuAAC0AAAQAABKArijArbRArabAAAyAABKArhbAreJAACuArgTAACgAAAQAABKArmTArlJAABYAACYArqVArpLAABmAAAkAAGeAACkAADOAvZdArwFAAAAAuQlAs7BAsSDAr1VAAAuAsDLAr4NAAACAr-jAr7TAAFQAr9JAAE2AABYAsCJAsBTAADIAAHmAACYAsLTAsGjAAFQAsIRAAD6AsKhAACGAADKAsRJAsOhAACGAsQRAAD6AADKAAAUAskjAsVTAAFQAsdJAsYNAACSAscVAsbLAAFsAAAGAAAoAsjVAsiLAshNAAHGAABYAAFIAAAoAsuNAsnRAAD6AsphAACGAstJAssTAAHWAABEAACYAs6TAsxRAAD6AszhAACGAs5VAs4JAs3LAAAUAAAGAACYAAAoAAHmAtjNAtMDAs_LAAACAtBVAAAuAtHjAtETAAFQAtGJAACSAAAUAtLJAtKTAAHWAAHoAACYAtYjAtXRAtQTAAFQAtWVAtTLAAHGAtVJAACSAAFIAAAoAAA6AtiRAthVAtcLAAHGAtgJAtfTAAHWAAH2AACYAAAoAAA6AuPRAt2jAtnTAAFQAtvDAtqVAAAuAtuJAttLAAE2AABmAABYAt1JAt0LAtzVAAFsAAAoAAAGAABYAuOhAuDDAt6VAAAuAuCTAt9bAAAyAuBJAuALAADIAABmAACYAAHmAuNTAuGbAAAyAuMLAuLJAuKVAAAUAAAoAACYAAAGAAHmAADaAAA6AvYNAurDAuYRAuVVAAAuAuXLAAACAAHgAuiTAubJAAHWAuhBAueVAAAuAugLAAACAAHgAAA6AuqjAupBAuoJAunhAAEMAAByAAICAAA6AABwAvBTAu4RAuvBAAD6AuxJAAHWAu3LAu2hAu1jAABEAACYAACkAAAkAvAhAu_BAu8jAAEuAu-JAAHWAACYAAA6AAByAvXjAvQRAvPLAvGBAAD6AvOVAvJbAAAyAvNJAvMhAADgAACkAAICAAAoAAAkAvWhAvVJAvUBAAEMAAA6AAICAAByAABwAADOAxTRAwiVAv5lAveDAAAuAv4NAvhBAAD6AvpjAvkLAAHGAvmTAAFQAvoJAACSAAAaAvxFAvsLAABeAvwJAvvTAAGGAAB2AACYAv3TAv0LAAHGAv2bAAAyAABKAAB2AAAKAwhNAwOTAv9BAAD6AwJFAwAJAAGGAwCbAAAyAwEDAAAuAwIjAwHhAABEAACMAACYAwNhAwMbAAAyAABKAACkAwgjAwRBAAD6AwdFAwcJAwVDAAAuAwXLAABeAwZbAAAyAwbhAAIIAACMAAAaAwfbAAAyAABKAABwAAAKAw6TAwlBAAD6Aw5NAw2FAwtlAwqjAAFMAwsJAAGGAACYAw1LAwwJAAGGAwybAAAyAw0DAAAGAADAAAAcAw4bAAAyAABKAAAKAxSjAxRJAw-BAAD6AxQNAxBlAACSAxJFAxILAxFDAAAGAxHbAAAyAADAAAAcAxPhAxOLAxNDAAHeAAAoAAAcAACkAAAKAAAaAAB2AydVAx6TAxjlAxYjAAFQAxiNAxbDAAAuAxfBAxebAABOAACcAxhLAAHGAAH-AAAKAx5hAx4NAxxBAxojAAEuAxwJAxrDAAAuAxtFAAGGAxvLAAAUAAAkAACYAx3FAx0DAAAuAx2LAABeAAH-AAA6AAAKAAByAycjAybJAyGlAx_LAAFsAyDBAyChAACGAAB0AyFDAAAuAAH-AyahAyRBAyQNAyLDAAAuAyNFAABuAyPLAAIaAAAkAAAKAyZNAyYFAyVDAAAuAyXLAABeAAH-AAA6AAAKAAByAAAaAAB2AzLLAywTAyvhAyoBAyjlAACGAynNAymbAABOAACcAAAKAyuDAytNAysFAAAGAAA6AAAKAAAWAAB0AzKjAzJJAy-DAy1lAAE2Ay9hAy8NAy5BAAEcAy7FAAAGAAA6AAAKAAByAzIBAzHhAzGFAzDlAACGAzFNAABuAAAKAAAoAAB0AAAWAAAaAAB2AAAcA76NA2jXAzQFAAA4A0uLAz7JAzUDAADQAzWVAABmAzoBAzZRAAD6AzbTAABYAzjjAzehAAIQAzibAzhdAADYAAECAADEAznbAzmdAADYAAG4AADCAzyhAzxRAzsjAAFaAzuTAABYAzwlAAByAAGeAAAWAz6lAz5dAz2TAABYAz4jAACSAACeAAD8AACkA0tjA0SBAz_DAADQA0BRAAD6A0LTA0EhAAEuA0GVAABmA0KbA0JdAADYAAECAADEA0NVAABmA0RbA0QdAADYAAGAAAC4A0ihA0VVAABmA0fRA0YlAAByA0ebA0bDAADQA0dTAABEAAAgAAFYA0hDAADQAAAWA0sbA0lVAABmA0nDAADQA0rRA0qdAACcAAD8AAAWAADEAACYA1ulA05RA0yhAAByA00BAAD6A04dA03bAACcAADEAAD8A1ZVA1IjA09TAABwA0_JAACSA1BDAAAuA1HBA1GbA1FdAADYAAEWAAC4AAAMA1YJA1VbA1SdA1NBAADYA1PTAABYA1RhAACMAABEA1UDAAAuAAEWA1XTAABYAADCAACYA1tbA1oTA1hdA1ejAABwA1gJAABYAACYA1nhA1kjAABwA1mJAABYAACYAADKA1sJA1rjAACSAAHoAAAUAADMA2iDA2DBA1yVAAAuA10RAAD6A2ChA19jA18bA15JAAIQA17TAAEuAAAUAADMA2BTA2AJAABYAACWAAHAAADKA2hhA2gbA2ZjA2OJA2JRAAFaA2LdAABaA2NVAAAuAAIUA2WTA2RRAABEA2TVAAAuA2VdAABQAAIUA2YVAAAuAAAUA2fJA2cTAABYA2eVAAAuAAHAAACWAAFYAACkAAAiA5BTA3eFA2nJAAGGA3djA2qlAAFMA3IVA27RA2uBAAD6A24bA2xdAABgA2zDAAAuA21LAABeA23hAABEAAH8A26hAABEAADEA3HhA3GbA2_BAAEuA3BDAAAuA3DLAABeA3FdAAGIAAH-AAE0AAByA3cLA3TRA3MhAABEA3SbA3PBAAD6A3RDAAAGAAFKAADEA3bbA3ahA3XBAAEuA3ZDAAAGAAAWAAByAAE0AAHcAACYA4SLA33BA3iRAAD6A3shA3ljAAEuA3rJA3oDAADIA3qVAAAUAAAoAACYA32bA31dA3wJAAHYA30lA3zjAAFkAACYAAByAAB0AADEA4RRA4GhA3_VA38jAABEA3-JAAAUAACYA4FDA4CJAADIA4EjAABEAACYAAAoA4QbA4PdA4KJAACsA4MVAABoA4ODAAIWAAAoAAD8AADEAAA6A4sVA4VDAAAuA4rlA4qdA4lbA4ejA4bBAAFkA4dRAACyAAA6A4kJA4hBAAHYA4jRAACsAAA6AACYA4pBA4oRAAD6AAH4AADyAAEWAAAiA5AlA45RA44dA41bA4yjAACyA40JAACsAACYA43BAAD6AAHqAAAcA4_dA4-bA49hAACMAADKAADMAAAcAAHcA7ZJA6EjA5tLA5ehA5RFA5IRAAIIA5KlAACSA5MBAABuA5ODAAAGA5QVAABeAAAWA5XBA5UDAAEcA5WVAAIaAAAoA5dRA5aVAADgA5cDAAHeAAAoAAA6A5glAACSA5sRA5jBAAD6A5rFA5qbA5nDAAAGA5pVAABeAAFKAADEAACkAAByA5vlAACSA6DVA5yDAAAuA6CFA59hA52RAAIIA58bA55BAABuA57dAABaAAH-AAE0A6BRA6ABAAD6AAH8AAByAAAiAAHcA6yRA6dVA6SFA6JDAAAuA6LBAAD6A6NLAABeA6RbA6QdAABgAAB2AADyA6UBAAD6A6cbA6bdA6YLAABoA6aDAAAuAAH2AAB2AAHkA6xLA6oFA6ndA6ibAABgA6mhA6llAAE-AABwAADEAAB2A6qBAAD6A6wbA6vDA6udAAIWAAB2AAAoAAHkAAHoA7YbA7FVA68FA67hA66dA65lAACMAABwAAB2AABEA7EhA6_DAAAuA7DlA7CdAACMAAB2AABwAABEA7XLA7WhA7PFA7OdA7LBAABKA7NDAAAGAAAWAAB2A7VDA7UBA7TdAAHMAAB2AAA6AAAoAABEAAHoAADCA75lA74dA7zRA7iFA7fbAABgA7hhAAE-AADEA7kBAAD6A7ybA7rLA7oVAABoA7qDAAIWAAAoA7xjA7wDA7vVAAAuAAAUAAFIAACYAAHiA73bA72hAACMAAC6AAC4AAAaAAA2A-elA-ddA9ebA8xFA8ARAABgA8ajA8DTAAFMA8FBAABKA8PVA8IXAAA4A8OJA8LDAAAuA8NLAAF4AAFAAABYA8XLA8WDA8TJAAFGA8VXAAA4AABYAAAWA8ZXAAA4AABmA8cXAAA4A8ehAACMA8wJA8vTA8oLA8jDAADIA8lBAABKA8nVAAAUAAAWA8uVA8rBAABKA8tDAAAuAAFAAABmAABEAACYA83XA80BAADYA82hAACMAADaA9bBA9KTA87jAAFkA9DDA8-VAAAuA9CJA9BLAADIAABmAACYA9JVA9IJA9HLAAAUAAAGAACYAAAoA9aJA9TVA9SjA9PLAAFmA9RDAAAuAAAGAAHmA9ZLA9YDA9XjAAFuAAHmAAAoAABmAABYA9dhAACMAADaA9mRA9jFA9ihAAE-AADEA9lBAAD6AAEmA9qFA9pXAAA4AAH6A-GVA95TA94BA9vDAAAuA93LA9yJAAAUA92jA91XAABwAAH6AACYAAAGAAEmA-FJA-EXA-DhA9-DAAAuA-CLA-BjAAE4AADCAAAGAADEAAH6AAC4A-cLA-bDA-STA-RBA-MJAADIA-QjA-PXAABwAAH6AACYAAEmA-aJA-ZBA-YjA-XhAAEcAADEAADCAAEmAAC4AADWAADMAAAEAAAmBLBPBCsfBAJlA-kXAAAsA-mNAAAmA_uFA-tDA-qVAAAwA-sLAAAiAABmA_HjA-0RA-xTAAFQA-zJAACWAABYA_CBA-_dA-4hAACkA--VA-7JAACWA-9TAAFQAABYAAEKA_BbAAFYAACcA_GLA_FVAAA-AAAWAAFAA_ldA_YBA_LbAABKA_TVA_OLAAA-A_SJA_RTAAA8AAGiAAGmA_XJA_WTAAA8AAGgAAGkA_gVA_bLAAA-A_fJA_eTAAA8AAGiAAGmA_kJA_jTAAA8AAGgAAGkA_tLA_oVAAA-A_sJA_rTAAA8AAB2AACQAAAIBAEjA_1RA_yTAAFQA_0JAACWAABYBADhBACBA_9DA_6LAAH8A_8VAAHyAABmA__JAACWBABTAAFQAABYAAA6AAGWBAITBAHJAAA8AADGAAGwBCrFBBWXBANNAABcBAPdAADSBAvLBAabBATBAADkBAVDAADuBAXVAAA-BAZRAAAyAAAWBAkJBAdDAADuBAfVAAA-BAjBBAiRAAA6AAGqAAG-BAujBAtBBAoDAADuBAqRAAA6BAsVAAA-AAGqAAG-AACQBBVDBBGbBAzBAADkBA9JBA8hBA3TAAA8BA5jAACABA7VAAAoAAGQAACIBBFjBBEhBBBTAACgBBDVAAAoAAAUAACIAACQBBIVAAAoBBUhBBPjBBORBBNBAAA6AAG-AABoBBTTBBSJAAA8AACQAAGQAACMAAAIBBkdBBZNAAAEBBfDBBcVAAF-BBeLAAEWAABmBBjLBBiVAAA-AAIEAAHSBCCRBBrNBBoBAAEoBBqbAAAyAAG-BB9jBBubAAAyBB4DBB3BBB2hBBzJAACKBB1TAABEAABYAACMAAG-BB8LBB7VAAA-AAIEAAAIBCBTBCAJAAA8AACQAABwBCqhBCZDBCYbBCPjBCOBBCJNAAEmBCLJAACABCNTAACgAABYAAIABCTNBCSBAAEmAAIABCXTBCWJAAA8AACQAABwAACcBCpVBCcLAAA-BCoNBCjjBCiBBChbAAEmAACcAAIABCnTBCmJAAA8AAFqAABwAAAIAAIEAAByAAC2BI-FBFxDBEOBBC_RBCyNAAEoBC0XAAA6BC6jBC3VAAAWBC5LAAFiAABmBC8VAAAWBC-LAAFiAABmBDjXBDCLAADuBDEVAAAoBDchBDRTBDIjAAGSBDKJAAA8BDMNAABcBDQbBDPdAABKAACQAAG2BDbJBDUjAAGsBDWNAABcBDabBDZdAABKAAG0AADCAAAUBDeNAABcBDibBDhdAABKAAEAAADEBEJhBD8jBDvNBDoLAAAGBDqJAABuBDsTAAEkBDuVAABGAAAUBD1JBDyLAAEcBD0VAAB-AABmBD7TBD4VAACeBD6LAAEgAABmAABYBD-lAACkBEITBEBJAAA8BEHNBEELAAAGBEGVAABGAAE4AACSAABwBENbBEMdAABKAAB0AADEBFwhBExXBESNAABcBEULAADuBEWVAAAoBEqRBEhTBEajAABEBEgbBEdJAAA8BEfdAACcAACQAABOBEpbBEkdAACcBEojBEnJAACKAAAUAAG0AABOBEwbBEvdBEulAACMAAGuAAGoAABOBFpRBFKNBE1VAABGBFJbBE4dAABCBFAjBE7JAACKBE9LAAAGBE_TAABEAAAUBFITBFDJAAA8BFFLAAAGBFHlAAE6AAE4AAB2AABOBFQjBFNJAACKBFPTAABEAABYBFgTBFTJAAA8BFZVBFYbBFXdAABkAACQAABOBFfbBFelBFddAACMAACQAACSAABOBFodBFnlBFkVAAD0BFmbAACMAABOAABwAAB2BFvbBFudBFtlAACMAAIAAAB8AABOAACIBHbBBGYNBF1RAAEoBF3XAABcBGTVBGOhBGFjBF8TAAEkBF-JAABuBGALAAA-BGEdBGDlAACkAAEwAAEsBGHlAACkBGNTBGKJAAA8BGMLAAA-AAE2AABwBGSbBGRdAABKAAB0AADEBGXlBGWhAACkAAEKAAAqBHELBGbVAAA-BGzXBGeRAAA6BGyhBGpTBGijAAGSBGobBGlJAAA8BGndAABKAACQAAA0BGxbBGsdAABKBGwJBGvjAAGsAAGgAAEOAAA0AAEKBHDlBHCdBG3hAACkBHBRBG8TBG7bAABKAADEBHAJBG_bAABKAADEAABYAAEKAAHwAAAqBHalBHZdBHIhAACkBHWRBHLXAAA6BHRTBHOjAAC0BHQJAAA8AAGmBHVJBHUjAAFgAAGiAABYBHYbAABKAADEAAACAAEyBIPVBHeLAAA-BIGNBIFhBH0JBHjXAABcBHtRBHsbBHnjAACKBHpTAAA8BHrdAABCAAB2AABOBHzbBHydBHxlAACMAAIAAAB8AABOBH2XAABcBH-lBH7dBH6bAACMAABOBH9RAAE6AAB8BIEjBIDRBICTAABEAAEwAAIAAAE2AACIBIOlBINdBIMhBILbAACMAABOAACIAAACAAEyBIpXBIohBInRBIUNAABcBIWlAAByBImLBIhjBIaTAABEBIcJAACKBIgdBIfbAACcAABOAAEOBIlTBIkJAAA8AACSAAGcAAEyAAAWAACIBI9lBI8dBI7hBI6RBIvNAAE6BI1TBIyjAABEBI0JAAA8AAGkBI5JBI4jAACKAAGgAABYAAAWAACIAAHwAAAqBLAdBK_lBJuRBJRhBJENAAE6BJGXAAByBJMjBJJTAABEBJLJAACKAABYBJQTBJPJAAA8AADGAAGwBJtbBJUNAABCBJWXAACcBJcTBJZJAAA8BJbjAACyAADGBJsjBJlLBJkBBJhDAAFiBJjVAAA-AAAoAACIBJrDBJqVBJpBAAAWAACIAABmAAAGAAGwAADEBK6XBJxNAABcBKPVBJ4TBJ1jAABwBJ3JAAA8AADGBKEbBJ7hAACMBKDJBJ-LAAA-BKCBBKBDAADAAAAGAACIAAC8BKOJBKNhBKILAAA-BKMBBKLDAAFKAAAGAABOAADEAAC-BKnhBKSbAACMBKcTBKbDBKaLBKXjAABwBKZJAAA8AADGAAGyAAA0BKmJBKlDBKkBBKjLBKijAAEcAADCAAGyAABOAAA0AAC-BK5DBKwTBKvLBKuBBKtbAAEGAADEAACIAAEIBK4JBK3bBK2BBK1LAAEGAAEIAACIAADEAAC8AAEKBK-hBK9bAACMAAH0AAGWAAC2AAAABVzNBPOXBMhfBLGlAAAsBMgFBLxBBLUDBLLbAADkBLNRAAA6BLPVAAAoBLRLAAAGBLTdAADSAAG8BLWRAAA6BLiJBLZTAABYBLbbAADkBLfVBLeLAABmAABUBLhdAADSAAGqBLwjBLrhBLmTAAGSBLqVBLpLAABmAABUAAAYBLvVBLuLAABmAABUAAEKAACYBMFJBL0dAADSBL6VBL3DAAAoBL5LAABmAABUBMEbBL9RAAAyBMDhBMCDBMBLAAAGAADoAAAWAACIAAG-BMTDBMIVAAAoBMKLAAAGBMSRBMRjBMObAAAyBMQdAADSAAG-AACYAADoBMfjBMaRBMXbAAAyBMZdAADSAAG-BMeVBMdLAABmAABUAAAWAACYAAC2BOTFBNUBBMlRAAA6BM1VBMoDAAAoBMsjBMrLAABmAABUBM0JBMvTAABYBMzbBMyLAABmAABUAADCAACYBNPhBNCjBM5JAABuBM7TAAGSBNBbBNADBM_LAAAGAAAUAAAYAAC4BNKLBNFDAAAGBNJTBNIJAABYAACYAAGgBNOJBNNTAABYAAHoAACYBNTLBNSDAAAGAAEKAADKBOShBNvDBNYVAAAoBNiJBNbLAAAGBNhRBNejAAFaBNgTAABYAAHoAADoBNubBNtjBNqRBNnTAABEBNpLAAAGAAAUBNsLAAAGAADoAACYAABOBORbBOIjBN7RBN0TAABEBN2JAAFaBN6LBN5VAABmAAAYAABUBOBTBOALBN_VAABmAAAWAABUBOHJBOGLBOFVAABmAAAWAABUAAASBOQJBONVBOMLAABmAABUBOPTAABYAAGgAACYAABOAACIBPNlBPMdBOtbBOYhAACMBOaRAACcBOoJBOjVBOeLAABmBOgTAABYBOijAACSAABEBOljAACSBOnTAABYAABEBOsjBOrTAABwAAC6AACYBPLhBOwRAAByBO-VBO5JBO0LAABmBO4BBO3DAAFKAABUAABOBO9TBO8jAABwAACYAAC4BPKLBPFTBPEBBPDDAAEUAAA0AABOBPJDBPIBAAEUAABOAAA0AADMAADEAAAAAAC2BUmFBTRlBQ-BBP9DBPkVBPVfAAAwBPXhAACkBPZRAAAWBPfTBPcjAAGeBPeJAAB4AACYBPjJBPijAACSAABEAAC6BPmLAAAGBP8dBPpbAABKBPzjBPshAACkBPyRBPvTAAC0BPxJAACSAAAUAADKBP7JBP4RBP3TAACwAAHoBP6hAACkAADKAACYAAAcBQXjBQITBQBRAAC0BQDhAACkBQHVBQGLAAGQAABUAAEKBQKJAACSBQWdBQNbAABKBQVVBQULBQRRAAEEBQTfAAHGAAC4AABUAAAYAAAaBQvdBQabAABKBQuJBQjRBQiLBQfVAAEEBQhTAACwAAGgAABUBQrVBQqLBQnTAAAUBQpfAAHGAADCAABUBQthAACkAAEKAACYBQ9TBQ8LBQ5RBQ0VAAEEBQ4fBQ3JAACwAACYAAHwBQ7hAACkAAB0AABUAAB2BSGdBRjDBRIVBRDfAAAwBRHhBRGbAACMAABOAACIBRWJBRLLAAAGBRVhBRObAACMBRUfBRRTAAHWBRTjAACSAAHoAABOAACIBRihBRZLAAAGBRhTBRcbAACMBRgRBRfjAABEAACYAADoAAAUAACIBSFhBSELBRzVBRujBRpTAAGQBRrJAACSBRtRAADwAAASBRwbAACMBRyfAAHGAABOBR1bAACMBSDRBR8jBR5TAABEBR7JAACSAAAYBSCJBSBTBSAfAAHWAABOAAGgAACYAAAWAABUAACIBS8RBSjjBSWVBSPLBSMJAACSBSOTAAGQAAAaBSVDBSSTAAGeBSUJAACSAAAaAABUBSibBSZJAACSBShTBScfAAAyBSgDBSfLAAAGAAAcAAHwAAAaAAG-BS7JBSwVBSpDBSohAAD0AACIBSvLBSubBStTAAAUAAB2AAG-AABUBS6bBS5LBS0DAAAGBS4TBS3fAAAyAAHwAAB2AAAcAAG-AACYBTMVBTHTBTGfBTBjAAFQBTDDAAAwBTFLAAHGAABUAAB8BTLJBTKjAACSAAB2AAASBTQLBTPDAAAGAAAWAAAcBUhVBUIJBTnBBTcRBTXTAACwBTZDAAAWBTbLAAEEAABUBTmhBTfjAABuBTlTBTiDAAB4BTkLAAAUAABUAABwAAByBUHRBT4bBTvTBTsDAAB4BTuLAAAUAABUBT3hBT2jBTzDAACEBT1LAADgAABUAABwAACIBUGhBT_DBT8TAAB4BT-jAACEAABwBUFLBUCTAAAUBUEjAADgAABwAABUAACIAAIABUgTBUZBBUYjBURRBUODAAAWBUQLAAEEAABUBUXhBUUDAACeBUWLAAD-AABUAAByAACYBUfjBUehBUdRAABEAAIAAACIAACYAAICBUlDBUkLAAAGAAHgAAIEBVylBVxdBVGjBU1RBUyTBUtbAACyBUvfAAFQBUxhAABEAADEBU0JAACSAAHsBVFhBU4bAACMBVEfBU_VBU8TAAFQBU-JAACSAAHsBVBJAACSBVDTAAFQAAHsAAH0AAGWBVwTBVvJBVeRBVLbAACsBVVLBVOVAAAUBVQfAAHWBVUBBVTDAAAMAAAoAABOBVXfAAHWBVdBBVcDBVbVAAAWAAHuAABUAABOBVmVBVhfAAHWBVlbBVkhAACMAAGWAAH0BVuLBVthBVsBBVrDAAEUAAAoAAA6AAGWAAHuAACYAAGwAAAOAAC2BX7FBX6lBX5dBWEXBV5fAAAsBV_hBV8BAACkBV-bAACMAABOBWDbBWCBAABKAACIAADEBW-BBWhDBWafBWJVAAAwBWLbAABKBWTTBWOjAAFQBWSJBWRLAAF2AABmAACYBWZJBWYLBWXjAAFGAAHmAABmAABYBWcbAABKBWgRBWfhAACkAADEAAH6BWzjBWkbAABKBWufBWnTAAFQBWtVBWsJBWrLAAFsAABUAABYAAF6BWyRBWxhAACkAADEAAH6BW9VBW2bAABKBW8JBW7TBW6LAAAUAABUAAHmAACYAAF6BXaDBXZRBXYhBXDVAAD0BXPTBXGjAABEBXIbAACMBXOJBXNLBXMfAAF2AABOAABmAACYBXXJBXWLBXTbAACMBXVjAAFGAAHmAABmAABYAACIAACCBX4RBXvjBXkbBXfTAACyBXjVBXihAACMAACIAAF6BXufBXnTAAFQBXtVBXsJBXrLAAFsAABUAABYAAF6AABOBX3TBX2JBX1LBX0VAAAUAAF6AABUAACYAAHmAACCAAAKAADOAABSCPAnBxbHBk6PBaJNBYCFAABSBYElAADOBYGdAAAKBZ8XBZDBBYoDBYLRAACCBYVjBYOTAAHmBYQJAACYBYSLAABUBYUVAAF6AAAUBYhbBYYfAABOBYgTBYbVAAF6BYdJAABYBYfLAABUAAFsAAFQBYnTBYkVAAF6BYmhAACIAACMAACyBYqRAACCBYshAACIBZCVBY3TBYwJAABYBYyLAABmBY2bBY1jAAHmAAFGAACMBZBjBZAbBY7JAACYBY9LAABmBY_fAABOAAF2AACMAABEAAD0BZhDBZQjBZHVAAF6BZPbBZKJAACYBZMTAAHmBZOLAABUAAAUAABKBZgbBZXfBZURAAH6BZWhAADEAACkBZfTBZaVAAF6BZcJAABYBZeLAABUAAFsAAFQAABKBZpfBZobBZlRAAH6BZnhAADEAACkAABKBZ7VBZ6bBZzTBZuJAABYBZwLAABmBZyjAAHmAAFGBZ5jBZ2JAACYBZ4LAABmAAF2AAFQAABKAAAwBaIfBaDhBaAbAADEBaCBAACIAABKBaHBBaGbAABOAACMAACkAAAsBgvXBbYFBaNlAAC2BaPdAAAOBa7jBaSTAAGwBaUJAACYBamRBafVBaYLAAHuBaahAAGWBacBAAA6BaeDAAAoAAEUBalfBaibAAH0BakhAAGWAACMAAHWBa6bBaxLBawfBarBAABOBatDAABUBavVAAHuAAAWAAHWBa5VBa4fBa1BAABOBa3DAAAoAAAMAAHWAAAUAACsBbNRBa-hAAGWBbMbBbBfAAH0BbHVBbGJBbFTAAHsAAFQAACSBbLTBbKJAAHsAACSAAFQAACMBbRTBbQJAAHsAACSBbXbBbWfBbVhAADEAABEAAFQAACyBculBbfVBbcDAAIEBbeLAAHgAAAGBb5JBbiTAAICBbqBBbljAACYBbnhAACIBbpRAAIAAABEBbsjAACYBb0RBbvhAAByBbzDBbyLAABUAAD-AACeBb4DBb3LAABUAAEEAAAWBcbBBb8RAAIABcMbBb_hAACIBcHDBcCLAABUBcGTBcFjAABwAADgAAAUBcLTBcKjAABwAACEAAB4BcWTBcPhAACIBcRjAABwBcVDBcULAABUAADgAACEBcaDBcZLAABUAAAUAAB4BcnRBcehAAByBcmjBchTAABwBclDBckLAABUAAAUAAB4AABuBctTBcsDBcrLAABUAAEEAAAWAACwBfCBBd7dBdGRBc3VBc0LAAAcBc2DAAAWAAAGBc9TBc6JAAASBc8jAAB2AACSBc_fAAB8BdFjBdEDBdDLAABUAAHGAAAwAAFQBdgjBdJJAACYBdVVBdMbAAG-BdOLAAAcBdUDBdRTAAB2BdTfAAHwAAAyAAAGBddDBdYLAABUBdabAAG-BdcTAAB2AAAUBdfhAACIAAD0BduVBdjbAAG-BdtJBdmTAAAaBdsfBdpDAAHwBdrLAAAcAAAGAAAyAACSBd2LBdxDAABUBd1TBd0JAAAaAACSAAGeBd6JBd5TAAAaAAGQAACSBefDBd-hAACIBeALAABUBeSVBeRbBeERAAAWBeMjBeHJAACYBeJTAAGgBeLfAABOAAHWBeQTBePJAAAYAACSAABEAACMBeYjBeXbBeWfAABOAAHGAACMBeeTBedJBecRAAASAADwAACSAAGQBe7VBeuJBejhAACIBetLBemTAAAUBesbBepRAADoBerjAACYAABEAACMAAAGBe6LBexhAACIBe5bBe0fAABOBe4TBe3jAAHoAACSAAHWAACMAAAGBfBfBe-hAACIBfAbAABOAACMAAAwBgEDBfrjBfUdBfHTAAB2BfJLAABUBfNRBfMhAAB0AACkBfTVBfQfAAHwBfSJAACYAACwAAEEBfqbBfXJAACYBfjRBfcVBfbhAAEKAACkBfeLAABUBfiTBfhfAADCAAHGAAAUBflLAABUBfpVBfoTAAGgAACwAAEEAABKBf7TBf6JBfvdAAAaBf5bBfyVAAAYBf0LAABUBf4RBf3fAAC4AAHGAAEEAABKAACSBgDRBgChBf_VAAEKBgBLAABUAAGQAACkAAC0BgeVBgdLBgIdAAAcBgcbBgTjBgMJAACYBgQRBgPhAADKAACkBgSTAAHoAACwBgbhBgWRAADKBgaTBgZJAAAUAACSAAC0AACkAABKAAAGBgufBgthBgsRBgnTBgkJAAC6BgmjAABEAACSBgrjBgqJAACYAAB4AAGeAAAWAACkAAAwBjdfBhsFBgzlAAC2Bg1dAAAABhVbBg4hAADEBhURBhHVBg8LAADMBhCTBg_DAAA0BhBBAABOAAEUBhEBAABOBhGDAAA0AAEUBhNJBhKTAAC4BhMjAACYAABwBhTLBhQBAABOBhSDAABUAAFKAABmAAByBhrhBhqRBhdJBhajAACYBhcTAAC6AABwBhjVBhijBhhTAABEAABYAACSBhpLBhoTBhnjAABEAACSAABYAABmAACcAACMBisBBhvhAACIBiTDBhybAABOBh8jBh1JAACYBh5VBh4TAAGgAABYBh7LAABUAABmBiKRBiFTBiAJAAASBiCLAABUBiEVAAAWAABmBiHLAABUBiJVAAAWAABmBiSTBiRJBiOLAABUBiQVAAAYAABmAAFaAABEBirVBiiJBiXbAABOBiZjAACYBidRBicLAADoAAAGBihTBigLAAAUAAAGAABEBiqLBilRAADoBipjBioTAAHoAABYAAFaAAAGAAAoBjcRBjNVBi0hBixLAADKBizDAAEKAAAGBjCjBi7LBi4JAACYBi6TAAHoAABYBjBDBi-TAAGgBjAJAACYAABYAAAGBjMJBjLTBjGbAAC4BjIDAAAYBjKLAAAUAAAGAAGSAABuBjbDBjYjBjRJAACYBjXTBjUbAADCBjWLAABUAABmAABYBjaLAABUAABmAAAoAAA6Bk5lBjgFAAC2BkQBBj9JBjwDBjljAACYBjrRBjoVAAAWBjqLAABUAABmBjvbBjudAAG-AADSAAAyBj8VBj7LBj0RAADoBj2jAACYBj6bBj5dAAG-AADSAAAyAAAGAAAoBkPdBkKVBkBbAAG-BkJRBkEhAACIBkGDAAAWBkILAADoAAAGAAAyBkODBkNLAABUAABmAAAoAADSBkuDBktRBkiJBkVjAACYBkbhBkYVAAEKBkaLAABUAABmBkhTBkeVAAAYBkgLAABUAABmAAGSBksTBkrbBkoVBkndAAGqAADSBkqLAABUAABmAADkAABYAAA6Bk4bBk3RBk2VBk1LBk0dAAG8AADSAAAGAAAoAAA6AADkAAAsBtQfBm_FBk-dAAAABlAlAAC2BmSRBlHXBlEhAAGWBlGbAAH0AACMBmRNBl0VBldhBlMDAAEKBlWTBlPJAAC8BlRbAADEBlTBAACIBlVLAAEIAAEGBlYLAAEIBlaBAACIBlcbAADEAAEGBlzbBlqTBlhJAAC-BljDAAA0BllBAABOBlnLAAGyBlpjAADCAAEcBlsDAAA0BluLAAGyBlyjBlxJAADGAAA8AABwAACMBmMTBmBbBl4JAAC-Bl6hAADEBmALBl9BAABOBl_DAAAGAAFKAAA-BmLhBmEJAAC8BmKLBmHBAACIBmJDAAAGAADAAAA-AACMBmQjBmPJAADGAAA8AABwAABcBmwhBmVbAADEBmvNBmuXBmpTBmajAAGwBmiLBmdDAAAGBmfVAABmBmhBAACIAAAWBmkBAACIBmoDBmnVAAAoAAA-AAFiBmtJBmsjAADGAACyAAA8AACcAABCBm-NBm9XBm4jBm1TAAGwBm3JAADGAAA8Bm8TBm7JAABYAACKAABEAAByAAE6BqNDBokBBnxVBnYXBnFlAAAqBnHdAAHwBnJhAACIBnLRAAAWBnXNBnSTBnPJAABYBnRjAAGgAACKBnWjBnVJAAGkAAA8AABEAAE6BnahAACIBncRAAAWBnwNBnvlBngLAAEyBnmjBnjTAAGcBnlJAACSAAA8BnuTBntJBnqdAAEOBnsbAABOAACcAACKAABEAAByAABcBojLBn8NBn1lAAEyBn3dAAACBn5hAACIBn7bAABOAACMBn-hAACIBoQJBoPXBoIlBoDjAAE2BoFRAAIABoHTAAEwAABEBoMdBoLRAAB8AAE6BoObAABOAACMAABcBoiXBoZRBoUbAABOBoWdAAB8BoYlAAIAAACMBobbAABOBohjBogTBofdAAB2AABCAAA8AACKAABcAAA-BpoNBo9LBoolAAEyBoqdAAACBo8hBovRBoubAADEAABKBo7XBo2TBozJAABYBo1jAAGiAAFgBo6jBo5JAAGmAAA8AAC0AAA6AACkBpnVBpQXBpBlAAAqBpDdAAHwBpPhBpGRAAEKBpMTBpJJAABYBpLbAADEAABKBpObAADEAABKAACkBpmRBpThAAEKBpdTBpWbAAA0BpcdBpZJAAEOBpbjAAGgAAGsAABKBpljBpgbAAA0BpkJBpjdAACQAABKAAA8AAGSAAA6AAA-BqMRBqLXBpwVBptlAAAqBpvhAAEKAACkBp2hBpzbAADEBp1dAAB0AABKBqAjBp_lBp6TAABwBp-JBp9LAAE2AAA-AAA8AACkBqKTBqJJBqILBqFdAAEsBqHlAAEwAACkAAA-AABuAAEkAABcAAEoBrxBBqQhAACIBrQXBqZRBqUbAABOBqWdAAB8BqYlAAIAAACMBq5NBq0jBqlTBqedAAB2BqglAABwBqkVBqjbAABOAACMAAD0BqzJBquVBqpbAABOBqrlAACSBqtdAACQAACMBqwbAABOBqydAACQAABkAAA8Bq4JBq3TAABYAABEAACKBrPVBq8bAABOBrOdBrHjBrATAAB2BrGJBrFLBrElAAE4AAE6AAAGAAA8BrNJBrMLBrLTAAAUAABEAAAGAACKAABCAABGBrwNBrvLBruVBrbRBrWbAABOBrYdAAGoBralAAGuAACMBrlTBrebAABOBrkdBrhjAAG0BrjJAAAUAACKAACcBrtjBrobAABOBrsJBrrdAACQAACcAAA8AABEAAAoAADuAABcBtBRBseXBr5hBr2bAADEBr4dAAB0AABKBsHjBsGlBr9TAABwBsFJBsANAACSBsELBsDVAAE4AABGAAAGAAA8AACkBsVNBsQJBsLTAABYBsPVBsOLAABmAAEgAACeBsULBsTVAABmAAB-AAEcBsdLBscJBsbTBsaVAAAUAABGAAEkAABuAAAGBtALBs_VBsohBsnNBskbAADEBsmdAAEAAABKAABcBs0TBsrJAAAUBszjBsyNBsvbAADCBsxdAAG0AABKAABcAAGsBs-jBs9JBs8NBs5bAAG2Bs7dAACQAABKAABcAAA8AAGSAAAoAADuBtPNBtOXBtJjBtIVBtHLAABmAAFiAAAWBtNVBtMLAABmAAFiAAAWAAA6AAEoBv0lBtTFAAC2BupXBucdBt_RBtYhAAByBtqDBtbVAAIEBtpLBteNAAAIBtkjBthTAABwBtjJAAFqAAA8BtmBAAIABtobAACcAAEmAAA-BtsbAACcBt2jBtzNBtwTAABwBtyJAACQAAA8Bt1BAAIAAAEmBt4BAAIABt-NBt9JBt8TAABYAACgAACAAAEmBuXNBuGjBuDTAABwBuFJAACQAAA8BuWbBuNDBuKLAAAIBuMVAAIEAAA-BuPBAAG-BuRhAACMBuVJBuUTAABYAABEAACKAAAyBubBBuabAAG-AAAyAAEoBuoNBujDBugLAAHSBuiVAAIEAAA-BunVBumLAABmAAEWAAF-AAAEBvzNBvydBvTLBuuDAAAIBu-bBu9VBuyhAACMBu4jBu1TAAGQBu3JAACQAAA8Bu6RAABoBu8BAAG-AAA6AAAoBvSBBvJJBvCjAACQBvEhAACIBvITBvHVAAAUAAAoAACgBvLhAACIBvRTBvQjBvPVAAGQAAAoAACAAAA8AADkBvpbBvgJBvXjAACQBvZBAAG-BvfDBveRBvdVAAGqAAA-AAA6AADuBvoDBvnVBvkBAAG-BvmRAAGqAAA6AAA-AADuBvxBBvwDBvvVBvuRAAAWAAAyAAA-AADuAADkAADSAABcBxaXBxZNBwSFBv9jBv6TAAGwBv8JAADGAAA8BwNRBwAhAAGWBwCBAAA6BwIDBwHJBwGTAABYAAFQAACWBwMLBwLVAABmAAHyAAH8BwRTBwQJAABYAACWAAFQBxUDBw7jBwedBwXLAAAIBwdVBwaJAACQBwcTAAB2AAA8AAA-BwsBBwlVBwiJAAGkBwkTAAGgAAA8BwrLBwoJAAGmBwqTAAGiAAA8AAA-Bw6bBwzVBwwJAAGkBwyTAAGgAAA8Bw5LBw2JAAGmBw4TAAGiAAA8AAA-AABKBxPRBxCBBw_LAAFABxBVAAAWAAA-BxGdBxFbAACcAAFYBxOhBxJVAAEKBxNJBxMTAABYAAFQAACWAACkBxTTBxSJAABYAACWAAFQBxYVBxXLAABmAAAiAAAwAAAmAAAsCFbPB8wfB0DNBxglAAAmBxidAAAEByibBybRByYFBx9VBxoLAADMBxqDAADWBx0TBxtJAAC4BxvBAAEmBxxjAADCBxzhAADEAAEcBx2BAAEmBx8JBx5jAACYBx7XAAH6AABwAADIByLTByAJAAC4ByCXAAH6ByEhAADEByKDByHLAAAGByJjAADCAAE4AAAuByNBAAEmByXDByQLAAAGByWJByTjAACYByVXAAH6AABwAAAUAAAuByaXAAH6AAA4ByfFByeBAAEmAAD6ByhhAADEAAE-BzQFBzLXByoBBynhAADaAACMBy6TByrJAABYByzVByuLAABmBywDAAAoByyjAAHmAAFuBy1jAAHmBy5LBy4DAAAGAAAuAAFmBzKjBzDDBy-VAAAoBzAJAACYBzCLAAAGAAAUBzJVBzGJAACYBzILAABmAADIAAAuAAFkBzPBBzOhAADaAACMAADYB0CRBzpjBzoXBznhBzWJAACYBzYTAABEBzgLBzbVAABmBzfBBzeDAAFAAAAuAABKBzmDBzlBBzkVAAAWAAAUAABKAADIAACMAAA4B0BTB0ABBz3VBzwLBzvXAABmAAA4BzyDAAAWBz2JBz1XAABYAAA4AAFGBz_XBz6JAABYBz-DBz9LAAFAAAF4AAAuAAA4AABKAAFMAABgB5bXB2-TB0nJB0IlAAA2B0KdAAAaB0QRB0NbAAC4B0PhAAC6AACMB0iFB0hBB0UbAAHiB0cLB0XjAACYB0ZDAAFIB0bVAAAUAAAuB0gVB0fDAAAoAAIWAABoAAD6B0mbB0lhAADEAAE-AABgB19jB1QRB0rbAADCB0_VB0uLAAHoB0whAABEB04FB0zDAAAoB01BAAA6B03dAAB2AAHMB06dAAB2B0-BB09DAAAWAAAGAABKB1JFB1ChAABEB1IDB1FlAABwB1HdAAB2AACMAAAuB1LhAABEB1NdAAB2B1PlAABwAACMB1mVB1TLAAHoB1dFB1cBB1XbAAHkB1ZDAAAoB1bdAAB2AAIWAAD6B1fdAAB2B1lbB1ihAADEB1klAABwAAE-AABgB1yFB1xBB1qbAAHkB1sdAAB2B1wLB1vDAAH2AAAuAABoAAD6B18DB17BB16LB13bAADyB15dAAB2AABgAABeAAD6AAAuB2VLB2UlB2BVAAHcB2TDB2EFAAAiB2KhB2HRAAByB2JBAAH8AAD6B2SRB2NbAAE0B2RBB2QdAAH-AABaAABuAAIIAAAuAACSB2lhB2klB2ZRAAByB2jBB2cFAACkB2ebAADEB2iDB2hVAAFKAABeAAAGAAD6AACSB2zFB2uBB2pRAAA6B2tVB2sDAAAoAAHeAADgB2yDB2xVAAAoAAIaAAEcB29RB28lB27BB26DB25VAAAWAABeAAAGAABuAACSAAIIB4iFB3vLB3WVB3DlAAHcB3LRB3GdAAAcB3IbAADMB3KhAADKAACMB3NdAAAcB3RbB3QBAAHqAAD6B3VjB3UJAACYAACsAACyB3uDB3ZlAAAiB3bdAAEWB3hbB3eBAADyB3gRAAH4AAD6B3pjB3kJAACYB3oBB3nRAAA6AACsAAHYB3tBB3sRAAA6AACyAAFkAAAuB4LBB3yRAAA6B3-hB31bAADEB33dAAD8B39JB38VB37DAAAoAAIWAABoAACsB4GVB4BDAAAoB4FJB4EjAACYAABEAADIB4KjB4JJAACYAAAUAABEB4hRB4YhB4PbAADEB4RdAAB0B4XJB4UlAAByB4WjAACYAAFkAAHYB4gjB4bJAACYB4fDB4eVAAAoAAAUAADIAAEuAAD6B5aJB4ljAACYB5ZlB48VB4pLAAHcB4zRB4sbAAE0B4uhAAByB4yBB4xDAAAWAAAGAAEuB47hB42bAADEB46BB45DAAFKAAAGAAD6AABEB5KRB4_hAAByB5BbAAE0B5JBB5IDB5HLB5GdAAH-AAGIAABeAAAuAAEuB5YBB5PbB5OhAADEAABEB5XdB5WDB5VLB5UhAAH8AABEAABeAAAuAABgAAD6AAFMAAGGB8vFB7SLB6TlB5gDAAAiB6ABB5jhAACkB5lbAAFYB5tjB5oJAACWB5sTB5rVAAHAAAAuAABYB55JB5yTB5xVAAAUAAAuB54RB53VB52dAAIUAABQAAAuAABEB5_RB5-dB59VAAIUAAAuAABaAAFaB6SVB6RRB6EhAADKB6KjB6HTAAHAB6JJAACWAABYB6MbAADMB6QJB6PTAAAUAAEuAAIQAAD6AAAuB7JRB6qVB6XbAADMB6dTB6aJAAAUB6cjAAHoAACSB6ldB6ghAADKB6kjB6jJAACYAABYAABwB6pjB6oJAACYAABYAABwB68jB6tJAACYB6xbB6wTAADCAABYB61dB60DAAEWAAAuB67BB66TB65hAABEAACMAABYAADYB7ITB7HJB7GDB7BBAAAMB7DbAAC4B7FdAAEWAADYAAAuAACSAABwB7RhB7QBB7NdAAD8B7PbAADEAACcAAD6AAByB8GJB7VjAACYB7xBB7ihB7ZbAADEB7hVB7gDB7dRAAAWB7fdAAD8AACcAADQAABmB7wVB7nRB7mDAAAWAADQB7vlB7qbAAFYB7uDB7tTAAAgAABEAADQAAByAABmB8FDB8ERB77TB76VB73bAAC4B75dAAGAAADYAABmB8DhB8CVB7_bAADEB8BdAAECAADYAABmAAEuAAD6AADQB8uDB8tVB8cBB8ThB8MlAACkB8OdAAD8B8STB8RjAACeAACSAABYB8VRAAAWB8bjB8aTB8ZlAAGeAAByAABYAAFaB8sRB8rTB8kjB8hbAADCB8jdAAG4AADYB8qhB8nbAADEB8pdAAECAADYAAIQAABYAAD6AABmAADQAAA4CEQXCAldB-sRB9jVB82LAAAcB9STB85jAAB2B87JAAAaB9HDB8-BAAAWB9AhAAB0B9CFAAAoB9GlB9FNAAAKAABuAACGB9RlB9KhAAByB9MNAAAKB9QBB9PFAAA6AAAGAAEcAAE2B9UhAAB0B9cBB9XDAAAWB9ZNAAAKB9bFAAA6AAAGB9ilB9fNAAAKB9hbAACcAABOAACGB-HTB9mjAAB2B9oJAAAaB9-lB9rhAAByB91BB9uNAAAKB9wFAAA6B90DB9zLAAH-AABeAAAuB93NAAAKB99DB98FB97LAAAkAAIaAABuAAAuB-GLB-DBB-CDAAH-AAAuB-FhAAB0AACGAAFsB-flB-KhAAByB-MNAAAKB-UBB-PFAAA6B-TDB-SLAAH-AABeAAAuB-ejB-XJAACYB-dDB-cFB-bLAAAkAAAUAAGGAAAuAAEuB-rjB-iNAAAKB-qDB-nBB-mLAAH-AAHGB-pbAACcAABOAAAuAAFQB_eVB_HTB-wjAAB2B-yJAAAaB_GBB-1NAAAKB_FlB--FB-5hAACkB-7LAAAcB-9DAAAoAAHeB_ALAAAcB_EDB_DbAADAAAAyAAAGAACSAAD6B_dBB_KNAAAKB_OFB_NbAABKAAAyB_YlB_RLAAAcB_XJB_WbB_VDAADAAAAGAAAyAAGGB_cjB_bJAACYAAGGAAFMAAD6CAIlB_hNAAAKB_1TB_kjAABwB_0BB_pFB_obAABKAAAyB_rJAAAaB_zDB_yLB_xbB_whAACMAAIIAAAyAABeAAAuAAD6CAHBB_8FB_5hAACkB_7bAABKAAAyCAGJCAFbCAEDCABjAACYCADhAACMAABEAAAuAAAyAAGGAAD6CAkDCALNAAAKCAjBCAcjCAVFCAQTAAB2CAULCATbAABKAAAyAAHGCAbLCAYJAACYCAaTAAB2AAGGAABeCAiLCAhTCAgJAAAaAACSAAFQAAHGAAD6AAAuCEPFCBwlCApNAADOCBXDCBCTCAtjAABwCA1RCAwhAAByCAyJAAICCA0BAAA6AAEMCA3LAAAkCBBBCA6VAAAoCBAbCA9JAAICCA_hAACkAADgAAAyAAD6CBMRCBFhAAByCBHBAAA6CBLjCBKJAACYAAHWAAEuCBWBCBVJCBQLAAAkCBShAACkCBUjAACYAABEAAHWAAD6CBrRCBiTCBbjAABwCBdBAAA6CBfJAAICCBhhAAByAAEMCBqJCBlBAAA6CBpVCBoLAAHgAAACAAAuAAHWCBvVCBuLAAHgAAACAAAuCDGBCCfNCB0RAAA6CCOjCB3hAADaCCDDCB6TAAHmCCCbCB9LAAAGCB_JAACYCCBVAAAoAAAUAAAyCCNVCCGTAAHmCCMbCCJJAACYCCLLAABmAADIAAAyAAAuCCeTCCXDCCSJAABYCCULAAAGCCWVAAAoAAFsCCdVCCaJAABYCCcLAABmAAE2AAAuAAFQCC3DCCsjCCjRAAA6CClVAAAoCCrLCCoJAACYCCqTAAH2AAHWAAHGCCuRAAA6CC2TCCxVAAAoCC1LCC0JAAFIAACSAAHGAAFQCDFLCDEVCC_jCC8JAACYCC-TAAHoAAHWCDDTCDCJAAAUAACSAAFQAAAuAAACCDwDCDfjCDWNCDLTAAHmCDVRCDUhCDPVAAAoCDRJAACYCDTLAAAGAAAUAACGAAD6CDeRCDdhCDaJAACYCDcTAABEAAHWAACGAAD6CDvTCDoJCDjVAAAoCDlLAAFICDnNAABYAAHGCDuNCDrVAAAoCDtLAAAGAAFsAACSAAFQCEOVCEBLCD6TCD1JAAAUCD5hCD4RAADKAAD6AACGCEAjCD_RCD-hAADKAACGAAD6AAFQCENNCEIjCEFJAACYCEHTAAHmAADICEMTCELJAABYAAE2AAFQAAACAAAuAAAACFaFCFZlCEUNAADOCFYdCE9BCEYhAACkCEuDCEjjCEgTCEdVAAGeCEfLAAAkAABmCEiJAACYAABYCErRCEmbAABKCEqJCEpTAAAQAACgAACuCEtbAABKAAAyCEwbAABKCE8RCE3TCE0JAAAQCE2jAAC0AACuCE7JCE6jAACYAACgAABYAAAyCFPDCFORCFLVCFChAAD0CFIjCFFTAAGeCFHJAACYAABYCFKbAABkAABOCFNLAAAkAABmAAD6CFXLCFWVCFVRCFUbAAG8AABOAAD6AAAuAADQAADSAAAsAAA4CL7FCIwBCHHXCFgRAAA6CGCDCFjVAAAoCGBLCFmNAAAGCFuhCFpdAAD8CFtfCFsbAADEAABCAAAECGAlCF1TCFyjAABwCF0JAAFIAACKCF7bCF6JCF5jAAFGAABEAAA8CF_JCF-jAAFGAABEAAA8AAE6AAA-CHGVCGfTCGQjCGJNCGILAABmAABUCGLdAAB2CGPfCGObAAHkAABCAAAECGeLCGTNAABmCGbhCGWdAAD8CGafCGZbAADEAABCAAAECGdJAAAUAACKAABUCHFJCGshCGjdAAD8CGnNCGmLAABmAABUCGrfCGqbAADEAABCAAAECGyNCGxjCGwLAABmAABUAABECG6bCG5lCG4LCG3jAAE4AABEAABUAAE6CHEdCHDfCHCLCHBjCHAlAAE4AAE6AABEAABUAAAyAABCAAA8AAAuCIvNCH-lCHfDCHMhAACkCHOLAAAGCHeVCHXTCHSjAAGeCHURAAAWCHWJAAB4AACKCHZRAAAWCHdJCHcjAACSAABEAAA8AAA-CH9VCHihAACkCH0JCHljAACSCHpRCHoLAAEEAABUCHvbCHuLCHtTAAAUAABEAABUCHzTCHyLAAAUAABUAABECH8TCH7LCH4RAAEECH6jAAGQAACKAABUAAA8AAAuCIufCIhhCIcVCIDdAAD8CIXTCIMRCIHjAABECIJDAAAWCILLAAEEAABUCISDCIPJAAB4CIRbAADEAACcCIWLCIVbAADEAACcAABUCIbJCIajAABuAABwAAA8CIgLCIfDAAAGAAAuAAA-CItRCIoVCIlDAAAWCInLAAEEAABUCIsLCIrDAAAGAAAuAAA-AAByAAAsAABcCK0DCKzRCJuXCJDhCI2VAAAoCI4dAAB0CI6lAAByCI-NCI9LAAAGAAA-CJCfCJBbAADEAACOAAAECJhjCJQTCJHlAABwCJPNCJKVAAAoCJMdAAB2CJOLAAAGAAA-AADsCJYNCJTVAAAoCJXJCJWLAAAGAAA-AAA8CJglCJfJCJcVAAAoCJeLAAFGAAA-AAA8AADsCJtJCJsTCJlNAABYCJrlCJoVAAAoCJqLAAFIAAA-AADsAAEuAADcCKyNCKLjCKIVCJ3dCJ0TAAG4CJ2JAACQAAA8CJ_JCJ6lAACSCJ-fCJ9bAAG6AADYAAAsCKHTCKClAAGeCKGfCKFbAADCAADYAAAsAAA8CKKLAAAGAAA-CKffCKWhCKTVCKQdAAECCKSbAADEAADYCKVLAAAGAAA-CKeTCKdJCKaVAAB4CKcLAAAGAAA-AADcAAEuCKxlCKohCKndCKkVAAD0CKmLAAAGAAA-AADSCKwTCKvJCKsVAAB4CKuLAAAGAAA-AADcAAEuAAAsAABcAAD6CL6LCL5VCLaNCLZRCK6XAABmCLIdCLBjCK-TAAG0CLAJAACQAAA8CLDhAAEACLHTCLGJAAAUAADcAAEuCLYfCLXbCLQjCLNJAAG2CLPTAADCAAA8CLShAADECLWTCLVJAAAUAADcAAEuAADYAADSAAD6CL4XCL3RCLkhCLfdAAB0CLjfCLibAADEAACOAAAECL2lCLrjCLoTAABwCLqJAAE4AAA8CLxbCLwJCLvTAAAUAAEuAADcCL1JCL0TAAAUAAEuAADcAADsAAD6AABcAAAuAABUCO_NCO-XCNLRCMijCMFdCMCTAAB2CMEJAACQAAA8CMhfCMOTCMJhAABECMLlAABwCMNbAADCAACMCMgJCMRhAAFaCMTlAACSCMfBCMaLCMXVAABmCMZDAAFAAAAuCMeDCMdVAAAWAAA-AABUAACkAAA8AAAACNGlCMlhAAByCNBBCM8DCMtbCMqLAAFACMsVAAAWAAA-CM1JCMwLAAFACMyTAABYCM0VAAAWAAA-CM3LAAFACM7TCM6VAAAWAAA-AAA8CNALCM_VAABmAAAuAABUCNFTCNEJAABYAADcAAEuCNKJCNJTAABYAAFMAACmCO9BCOKVCNnjCNaTCNRLAABmCNTdAAB2CNZDCNWhAACeCNYlAABwAAE-AABUCNmJCNddAACQCNflAACSCNlhCNiDAACoCNkLAABmAABUAAE-AAA8CN7JCNqTAABYCN6lCNzbCNwDCNvhAAFKAABECNyLAABmAABUCN5hCN2DAAFKCN4LAABmAABUAABEAAFMCOJlCOIhCODbCOADAAFKCOCLAABmAABUCOFDAAFKCOHLAABmAABUAACKAACmCO8DCOjjCOiLCOTdCOQJAACQCOSTAAB2AAA8COhbCOahCOXJAAEcCOZTAAFSAAA8COglCOdJAACSCOfTAABwAAA8AAE-AABgAAA-CO1JCOmTAABYCO0lCOtbCOsLCOrhAAEUAABEAAA-COzfCOyhCOxLAAEUAAA-AABEAAAyAAFMCO7lCO6hCO5LAAEUAAA-AACKAACmAAAuAAD6AAA4AABSCnIXCdTRCWSlCR5VCPGhAAByCQgfCP7PCPiHCPLDAAAqCPNNAAAmCPfFCPQbAAE0CPWJCPTTAAA2CPVjAACWAAGECPYLAAHcCPadAAAACPejCPdBAAA6AAHMAABaCPhLAAHcAAAGCPkbAAE0CPwTCPnJAAA2CPvBCPqFAAA6CPsNAAAmCPujAABwAADGAACICP6BCPzNAAAmCP1FAAA6CP5JCP4jAACWAAGEAAGGAACICQVHCP-DAAAqCQONCQBbAAE0CQDLAABmCQJjCQGTAABwCQIJAACSAAA8CQNJCQMTAABYAAGEAACYCQUdCQRFAAAACQTBAAB8AADaAAAKCQfBCQYFAAA6CQeNCQbLAABmCQdDAAAWAABUAABSAACICRUBCQjFAAA6CRBNCQmLAABmCQ0TCQpJAABYCQzbCQsdAACcCQyHCQvPAACCCQxDAAAWAAEWAAAAAADECQ2DAAAWCQ6dCQ5bAACcAADECRAJCQ_HCQ-jAACSAAGEAAAAAAF2CRFdCREbAACcAADECRTHCRSPCRNJCRKTAAASCRMjAACiAAGECRRTCRQjAABwAACQAAHWAAAEAAAACRYdCRXbAACcAADECR4FCRpNCRoHCRdPAABSCRjjCRgTAABwCRiJAACSAAA8CRnJCRmTAABYAAGEAACYAACICR3HCR2PCRxJCRuTAAHsCRwjAACmAAGECR1TCR0jAABwAACQAAHWAAAEAACIAAD8CUFTCR8jAABwCTOPCSbfCSANAAAmCSCJAAA2CSadCSRFCSGbAACcCSIHAAAACSQDCSLBAAA6CSNLAAAiCSPhAAByAACIAAAuCSZHCSUbAACcCSWBAAB8CSYhAAByAABuAADGAACQCS9HCSsBCSfNAACCCShFAAA6CSndCSkbAACcCSmhAAByAADECSrDCSqJAAASAACQAABICSydCSvbAACcCSxhAAByAADECS4FCS1NAABSCS3JAAHsAACQCS8DCS7hAAByAAD8AABICTFdCTAbAACcCTEBCTDhAAByAADEAABOCTNFCTIBAAA6CTMbCTLhAAByAACIAABOAAAACTydCTRbAACcCThBCTUFAAA6CTaHCTXfAAB8CTZhAAByAADECTgNCTfDCTeLAAFAAAA-AAAuAABSCTjhAAByCTxJCTwHCTvfCTuLCTpDAAEsCTrFAAAACTtNAABYAABGAAA-AADEAACIAACYCUENCT5FCT2BAAA6CT4JAABYAACYCUDDCT-BCT9LAAFAAAA-CUCHCUBJAABYAACYAAAOAABIAAAKCVJdCUIbAACcCUuPCUbHCUYfCUNNAAAECUPFAAAACURBAAB8CUVJCUUjAACWAAGECUXhAAByAAGCCUahAAByAADECUdhAAByCUtjCUsfCUhNAAAECUpFCUoDCUlLAAAiCUnBAAA6AACIAAAuCUrJAACWAAGGAADEAAGECVIjCVHJCUyhAAByCU-HCU9fCU8LCU3DAAE2CU5FAAAACU7NAACSAABGAAA-AADECVGBCVFDCVCFAAA6CVENAACSAABSAAAuAACIAAA8AAGECVzNCVcFCVXPCVOHAABSCVQBAAA6CVWjCVTfAAAmCVVhAAByAACIAAGECVbjCVaJAACSAAA8AAGECVyDCVxHCVmPCVhBAACCCVjfAAAmCVlhAAByAAD8CVwLCVpfAAEyCVrhAAByCVvjCVuBAAFAAAD8AAGEAAA-AAAOAABICWDFCWCJCWBjCWAPCV5HAACmCV7BAAA6CV_DCV-LAAFGAAHCAAAuAAAKAAGEAAIMCWRJCWQHCWPPCWOjCWJBAACiCWNDCWMLAABUAAHCAABIAAGEAAAKAAAOAAIMCaMNCYbFCWWBAAA6CXmHCWZPAABSCXhjCW8VCWdDAAAoCWxbCWgLAABmCWqJCWjTAABYCWldAACcCWnfAAH0CWphAAFaAAH8CWsfAAH0CWwTCWvhAABEAAH8AAA8CW3hCW0JAAFaCW2TAABEAAA8CW7fCW6dAAAAAACMAADECXgLCW_DAAAGCXRbCXKJCXDTAABYCXFdAACcCXHfAAH0CXJhAAFaAAHyCXMfAAH0CXQTCXPhAABEAAHyAAA8CXffCXYJCXVhAAFaCXXdAAAAAACMCXeTCXbdAAAACXdhAABEAACMAAA8AABqAAA-CXlTCXkJAABYAACYAAFUCYEjCYDhCXqJAAFaCX8VCX1bCXudAACcCXwDAAAoCXyLAABmCX0TAABEAADICX3DAAAoCX5LAABmCX7TAABEAADICX-TAABECYCDCYBLAAAGAAAUAAAuAACICYaTCYHJAABYCYVLCYUPCYPbCYMVAABmCYODAAAGAAAuCYTfCYSdAAAEAAG-AABOAACYCYZDCYYVAAAoAAFoAAFqAAFUCaLHCZuDCYlBCYgPAACCCYiLAAFACYkVAAAWAAA-CZTbCY4TCYpdAACcCY3hCYsJAABYCY0PCYvLAABUCYxVAAF6CYzjAABEAAFoCY2jAABEAACYAACkCZSjCZDVCY8fAAA0CZChCY_JAAFaCZBPAAF6AAA8AACkCZNPCZGdAACcCZMhCZJJAAFaCZLLAABUAAAUAACkCZRJCZQhAAFaAACkAAA8AAFUCZthCZijCZXJAAFaCZfPCZaLAABUCZcVAAF6CZeTAABEAAAUCZhTAABEAAA8CZsTCZlJAABYCZrPCZoLAABUCZqVAAF6AAFoAACYAAFUAACkCaKVCZxLAABmCaJPCZ0BAACCCZ6dCZ3bAACcCZ5fAAAEAAFYCaIhCaDTCZ-JAABYCaCbCaBjAABEAAFGAABKCaHjCaGJAAFaAAF8AAFUAACkAAAkAABsAAC2CcgFCcfPCbeTCa7HCaSJAAHsCakVCaVBAAA6CaXDAAAoCaZLAAHuCafbCaejCadhAABEAAEUAACSCajdCaifAAAAAAHOAAHMCa6LCaxbCaofAAH0CawjCarBAAA6CathAABECavDAABUAAHyAACSCa5jCa0hAABECa4fCa3dAAAAAACMAADEAACSAAHKCbZLCa-BAAA6CbObCbJJCbCfAAC4CbIhCbFDAAFICbHVAAAUAAAuAACGCbNhCbMjAABEAACSAACICbYhCbVJCbSDAAFICbUVAAAUAAAuCbXjAABEAACSAACICbdDCbcVAAAoAAHKAAHSCcejCcLLCbiBAAA6Cb0HCbzJCbmDAABUCbohAAHQCbubCbrfAAH0CbtVAAHuAAHyCbyfCbxdAAAAAACMAADEAAHICb-bCb9JCb8hCb5DAAHUCb7VAADgAAAuAACIAAHICcKdCcJfCcCDAAEWCcIJCcHVCcGhAADgAACIAAAuAAHIAABOAAG-CcdVCcODAAAoCccHCcRBAAA6CcXbCcWJCcVhAAHQAAEUAAHICcbdCcafAAAAAAHOAAHMAAHSAAHKAAFUAADOCdSHCdRPCdMVCc1BCcsTCcnJAAASCcpDAAAWCcrLAADoAAAGCc0jCcvDAAAWCczJCcyLAADoAAAGAAHIAAFUCdBTCdAhCc9JCc6DAAAYCc8LAAAUAAAGCc_jAABEAACSAACkCdLjCdKhCdJJCdGDAADeCdILAADgAAAGAAHIAACkAAFUCdQDCdPLAABUAAHKAABsAADOAAC2CnHhChoFCfPTCeABCdZjAAGSCdblAACkCdtNCdeJAABYCdsPCdhHAABSCdnLCdkDAAAGCdmVAABmAAAuCdrDCdqVAAAoAAFoAAFqAACYCd_PCd-JCd3LCdyDAAFICd0HAAHsCd2VAAAUAAAuCd5HAAHsCd9DCd8VAAAoAAHKAAHSAACSAADOCemVCeDDAAAoCeTLCeGNAABmCeKPCeJHAAHuAAD6CeSdCeRlCeOjAABwCeQJAAAUAACYAADOAAAKCelHCekPCeXNAABSCejdCeaJAAHsCegbCedjAABQCeflAACMAACSCeifAAAAAAAyAAIKAAFiAAD6CfOHCe9PCeqJAAHsCesNAABSCe4dCezlCewbAACMCeyfAAAAAAAyCe3LCe2DAABUAAAWAAHKCe8LCe7DAABUAAAWAAHCCfNLCfCNCfBDAAAGAAAWCfMdCfLlCfKDCfHJAAFICfJjAABwAACYAAAWAADOAAAKAAA-AAD6ChnjCgENCf1BCfUJAABuCf0PCflfCfYlAAAmCfaHAABSCfgDCfdLAAAGCffVAAAoAAAUCfkVCfjLAABmAADIAAAuCfnHAABSCftDCfqLAAAGCfsVAAAoAAAUCfzbCfyLCfxVAABmAAAuAADIAAAyAAA8CgDHCf4PAABSCf-LCf7DAAAGCf9VAABmAAAWCgCVCgBDAAAoAAFiAAA-AAD6Cg8dCgflCgIBAACkCgeHCgPPCgMfAAAACgObAACMAAAyCgXDCgSVAAAoCgWJCgVLAAFGAAA-AAA8CgdLCgabAACMCgcfAAAAAAAyAAFiAAD6Cg7PCgoHCgnJCgkfAAAACgmbAABWAAAyAAHICgyDCgxBCgwJCgtLAAEcCgvVAAAoAAHKAAHIAAD6Cg6LCg5BCg4JCg3VAAIYAAAuAAHIAAD6AAHSAADOChmPChlJChULChLBChClAACkChKbChFDAAEcChHHAADcChJVAAIYAAAuAABAChTHChOlAACmChQDAABUChSVAAHuAAAWAAD6ChgHChXlAACmChfVChebChbBAADcChdDAAAoAAIKAABAAAHCChkDChjVAAAoAAHCAAAIAAIMAAAKAAGEClEdCjdlCiSNCiPfChuPAAAECh8DCh1LChyHAAACCh0BAAEUAAD6Ch7VCh4BAAFKCh6HAAAqAAD6AAA-CiKTCh_jAABwCiFHCiCBAACGCiEJAABYAACYCiJLCiIVAABmAAAuAABUCiOJCiNjAACSAAGEAAA8CiRbAACMAAAyCjABCirDCiWVAAFKCicHCiZfAACGCibbAACMAAAyCiqPCifbAACMCipfCimJCijTAAA2CilLAAH8AABeCioLAAH8AABeAAAyAABSCixHCiufAACGCiwbAACMAAAyCi_VCi6JCi5LCi2TAAAUCi4jAAE4AAGEAAAGCi-TCi9jAABwAADGAAGGAAAuCjcPCjLTCjIfCjFJAAA2CjHjAABwAAGKCjKbAACMAAAyCjbJCjUVCjRfCjQjAACWAAGECjTbAACMAAAyCjaHCjZDCjYLAABUAAEEAAAWAAD6AACwAAEoCkfNCkIjCkHBCj6DCj5HCjsPCjlJAADcCjnLAABUCjpVAAF6CjrTAAISAAAUCjyLCjvJAAEcCjxTAAFSAAA8Cj4VCj1JAACoCj3TAACeAAA8AAA-AAC2CkGHCkBPCj-bAACOCkAfAAAEAAAyCkFVCkELAABmAAAkAABsAAC2AAFeCkeTCkLJAABYCkdPCkcHCkVDCkQfAAAECkSLAABUCkUVAAF6AAFoCkbVCkaBCkZLAABmAAFGAAFeAABsAAC2AACYAAFUClDPClCHCk7TCk2VCk1BCkqDCknJAAAYCkpjAACeAACSCkwJCktbAACUCkvLAAAUAAAGCk0jCkzLAADiAAAGAACSAAFeCk6LCk5DAABUAABsAAHKClBjClABCk_JAADcAAHIAAFeAAFUAAC2AADOCmoNCmnBCmmHCljlClKfAACGClcVClVjClOTAABwClQJAACSClSDAAFKClULAABmAAF2ClXPAADsClbTClaJAABYAACYAAGECliDClfPAADsClhLAAEUAAA-AABICmLVCl4TClnLAABmClxPClqJAABYClsDAAF6ClwbClvjAAISAAFGAABACl3DCl0JAABYCl2jAACeAACYAAAkCmKjCmDPCl8DAAF6CmCbCl_JAADcCmBLAABmAAF8AABACmFLAABmCmJDCmIJAACoAAA8AAAkAAFUCmlDCmcjCmVPCmQJAADcCmSLAABUCmUTAAISAAAUCmbLCmYJAAEcCmaTAAFSAAA8AAA-CmkTCmfJAABYCmjLCmiPAABUAACYAAFoAAFUAABIAAAOAAFcCnGHCnFBCnEPCm_VCm6TCmzjCmwDAACeCmyLAADiAAAGCm5JCm2DAAAYCm4LAAAUAAAGAACQCm-JCm9jAADcAAGEAAIMCnDDCnCLAABUAAHCAABIAAAKAAFcAAAOAAGMCv2lCv1dCsUFCpfNCnePCnPfAAAECnXbCnSBAABKCnUHAABSCnWhAACMAACICndhCnaBAACkCncHAABSAABOAADEComhCnhBAACkCn5DCnujCnrVCnmRAAD0CnoTAAGeCnqJAACSAAA8CntLAAAGAAA-CnwLAAAGCn4VCnzRAAD0Cn3TCn2JAAB4AACYAAGEAAA-CofRCoKjCn9bAACMCoFLCoAVAADwCoEHCoDfAAAAAABqAAAuCoJHCoIfAAAAAADyAABUCoWLCoNVAADwCoVHCoUJCoRbAACMCoTfAAAAAABqAACYAAAuCoeHCodTCoabAACMCocfAAAAAADyAAGEAABUColHCoibAACMCokfAAAAAAAyAAD6CpeRCpLjCo-LCorDAAAGCozBCouTAAC0CowVAAEECoyJAACSAAA8Co9HCo6bCo3TAACyCo5JAACSAAA8Co8fAAAAAADEAACICpITCpBbAACyCpDBAAC0CpHHCpGfAAAAAADEAACICpKJAACSAAA8CpTBCpObAABKCpSTCpRJAACwAACYAAGECpdHCpcTCpbJCpYfAAAACpabAACsAADEAACYAAGEAACIAAGMCsTPCq0jCqPfCpkHAAAACp6DCpnLAAAiCpxBCpwVCprTAAGeCptbAABKCpvJAACWAABYAABmCp5VCp0TAAGeCp4hCp3JAACWAABYAACIAABmCqGBCp9hAACkCqFRCqAbAABKCqELCqDVAAIUAAAuAADQAAGMCqORCqNLCqMVCqLhAADmAACIAAAuAADQAAD6CqdbCqShAACMCqUBAABKCqcHCqbRCqYJAACmCqaTAACyAABYAAGMAACICqzRCqiBCqhhAACkAADECqyHCqrDCqmJAACmCqqTCqphAABEAADEAABYCqxLCqwhCqvVAAD4AABqAADEAAD2AABOAAAyCrshCq3BAACkCrPDCrCfCq7LAAAiCrBVCrAJCq_TAAAgAAGEAAIOAABmCrEbAACMCrORCrHVAAD0CrNJCrMHCrLLAABUAABmAABOAAIOAAAyCrhHCrcRCrbJCrUbAACMCrWfAAAACraLCrZVAAD4AABqAAD2AAIOCrebAACMCrgfAAAAAAAyCrrLCrqVCrpRCroJCrnTAAAUAAGEAAIOAAD6AAAuAADQCsSJCsRTCr-fCr1DCryVAAAgCr0LAAAiAABmCr3HAAAACr9RCr8LCr7VAAAUAAAuAADQAAGMCsQRCsDHCsCbAACqAADECsPBCsKDCsHVAAAWCsJLAAAMAABmCsOLCsNVAAAUAAAuAADQAACIAAGMAAGEAAIOAABcCuMNCuLHCtSfCsZPAAAECsrLCscDAAACCskhCsjVCsgRAADwCsiBAACGAAA6AAAoCsqBCspRCsoVAAGoAAAoAAGMAAGUCs7hCs6DCs5VCs0jCsxRAADqCszBAACGAAA6Cs2RAADqCs4BAACGAAA6AAA-AADuCtHjCtGRCtFDCtEVCtBTAAGcCtDBAAAWAAGUAAA-AADuAAGMCtRTCtQRCtPBCtODCtNVAAAWAAA-AADuAAGUAAGMAAGECt2bCtVhAACMCt1BCtYPAACOCt0RCtpLCtiTCtdJAACsCtfVAABoCthDAAHMAAAoCtkDAAHMCtoJCtnVAABoAAAoAAA8CtvTCtuDCttVAAAWAAA-AADuCtzDCtyVAAAWAAA-AADuAAGMAAGUCuKBCuJhCt6PAADsCuCLCuBRCt-VAADwCuADAAEUAAAoAAAyCuIRCuHDCuGVAAAWAAA-AADuAAAyAADEAADkAAA4Cv0HCvzPCvOBCupJCuYjCuThAADcCuVbAACaCuXfAACWAADECuoTCubRAAASCunhCuiDCufLAABUCuhVAAAYAABmCumLCulVAAAUAAAoAAAGAAGMAAGECu9DCu2hCutfAACGCu1TCu0jCuxVAACeCuzLAABUAABmAAIOAABYCu8RCu5VAAAWCu7LAABUAABmAAGMCvNTCvGhCvFVCvELCvDjAADiAAIOAAAGAAAoCvMRCvLVCvKLAADoAAAGAAAoAAGMAABYCvyhCvxRCvoDCvdjCvafCvVVAADqCvXJAACWCvZTAABEAABYCvcbAACMAADkCvnTCvkVCvhfAADqCvjJAAAYAAIOCvmLAABUAABmAAGECvqbAACMCvwfCvvLCvuVAADmAAAoAAAGAADkAAA6AAGUAABcAAA4AAAeAAHa"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0308
